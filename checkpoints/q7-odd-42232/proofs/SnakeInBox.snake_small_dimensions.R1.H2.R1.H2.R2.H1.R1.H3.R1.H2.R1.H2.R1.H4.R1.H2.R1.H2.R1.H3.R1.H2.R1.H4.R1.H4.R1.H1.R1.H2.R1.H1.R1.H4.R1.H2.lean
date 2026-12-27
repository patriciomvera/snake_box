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
private def s2475458 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391763) (lf 286739) (lf 286739)) (node (lf 12282306727) (lf 109963242962996) (lf 12282306727) (lf 12282306727)) (lf 11806208975238779568176) (lf 9298154428528259072156)) (node (node (lf 1433735) (lf 3457353) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 136354072559706) (lf 3288719403) (lf 3288719403)) (lf 99135754527527676485861384) (lf 15570878630)) (node (node (lf 84628054252200188107210760) (lf 3359103) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524279136297) (lf 100949364644900102929465414) (lf 1135039063399170220)) (node (node (lf 10805829787) (lf 10200743953) (lf 10805829787) (lf 10805829787)) (lf 68723839311917) (lf 15101272277) (lf 1153060608667254972))) (node (node (node (lf 303109) (lf 3391779) (lf 303109) (lf 303109)) (node (lf 97318121824393) (lf 12214632502) (lf 97318121824393) (lf 97318121824393)) (lf 4765294659) (lf 17114603743)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 138554169589866) (lf 62126769446959) (lf 62126769446959)) (lf 58829979623499) (lf 16175145129)) (node (node (lf 32437539397651) (lf 14228168788) (lf 32437539397651) (lf 32437539397651)) (lf 136901614297269) (lf 101553901283135817486237712) (lf 13577312605488510795824)) (node (node (lf 53328528777241) (lf 14630469649) (lf 53328528777241) (lf 53328528777241)) (lf 139101174472877) (lf 136903761928345) (lf 141304358969585))) (node (node (node (lf 79790579942186610048679940) (lf 3211569) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736874783114616866) (lf 139650460008506) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530505183301) (lf 53332287299617)) (node (node (lf 46732801155093) (lf 3506533) (lf 46732801155093) (lf 46732801155093)) (lf 8855234388183685070992) (lf 981897982156300482) (lf 1630363545428901930)) (node (node (lf 120409073868947) (lf 1187975) (lf 120409073868947) (lf 120409073868947)) (lf 7084382990303170461848) (lf 1531274456747122756) (lf 2040021)) (node (node (lf 2885984291) (lf 92369177608216) (lf 2885984291) (lf 2885984291)) (lf 69823350956063) (lf 120960977551514) (lf 9482770506746634698944))) (node (node (node (lf 1417349) (lf 3277119) (lf 1417349) (lf 1417349)) (node (lf 3288703013) (lf 131954818023496) (lf 3288703013) (lf 3288703013)) (lf 13893181639) (lf 8302034753247350751392)) (node (node (lf 30238650327059) (lf 3375481) (lf 30238650327059) (lf 30238650327059)) (lf 105015777091735) (lf 15906480331) (lf 62129722662957)) (node (node (lf 12684861595) (lf 14630469639) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 14899937478) (lf 16712016057)) (node (node (lf 95119098552483) (lf 100066832859176) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117023) (lf 123709890978005) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 1335429) (lf 1335429)) (node (lf 6715398561535624495238) (lf 12080414772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11806208974138999439392) (lf 69825498701915)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 128657893703776) (lf 4228243499) (lf 4228243499)) (lf 128107668906183) (lf 66528037642341)) (node (node (lf 119309428007063) (lf 1187845) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023605) (lf 13893198023) (lf 69826572574799)) (node (node (lf 10671579287) (lf 12080021521) (lf 10671579287) (lf 10671579287)) (lf 95509714816837451367415836) (lf 15101272265) (lf 8523604031))) (node (node (node (lf 1351813) (lf 3227943) (lf 1351813) (lf 1351813)) (node (lf 128105521225897) (lf 138550679928886) (lf 128105521225897) (lf 128105521225897)) (lf 13356277955) (lf 14967070927)) (node (node (lf 10134659219) (lf 3277151) (lf 10134659219) (lf 10134659219)) (node (lf 91880723694654925561987088) (lf 139654083887216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12175328513094859710530) (lf 136905372803273)) (node (node (lf 50031738707987) (lf 819205) (lf 50031738707987) (lf 50031738707987)) (lf 101717107875993) (lf 132505178595529) (lf 141303419347153)) (node (node (lf 87046200935750735069642768) (lf 819217) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9298023808194401632412) (lf 1558297154291458122) (lf 141304358904001))) (node (node (node (lf 6198790635083801870468) (lf 3424565) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204227498147) (lf 123158187999296) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 12986944728738332016672)) (node (node (lf 86321931657363) (lf 3441003) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674337476644) (lf 5436448843) (lf 129758144315562)) (node (node (lf 1286173) (lf 11275395112) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 12544200349672429617172) (lf 1745077)) (node (node (lf 11476983971) (lf 105563317338136) (lf 11476983971) (lf 11476983971)) (lf 69823216705583) (lf 68725987057755) (lf 3195139))) (node (node (node (lf 1679533) (lf 3440961) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 13893165251) (lf 9445746396616225063072)) (node (node (lf 100615985504407) (lf 3473785) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168982) (lf 14832738501) (lf 68726792429613)) (node (node (lf 14832378013) (lf 819207) (lf 14832378013) (lf 14832378013)) (lf 35738222026805) (lf 14899789974) (lf 2072701)) (node (node (lf 810740302977712260) (lf 116559507521576) (lf 810740302977712260) (lf 810740302977712260)) (lf 140200551866543) (lf 121510733455565) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3490073) (lf 1597575) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 138550545711156) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115557105825) (lf 69825364451407)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 139653010145376) (lf 11879702695) (lf 11879702695)) (lf 128107132035209) (lf 66527500738601)) (node (node (lf 6789122479188201341064) (lf 11274616837) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35737953443865) (lf 1712209) (lf 13503521126143666798638)) (node (node (lf 14966579351) (lf 12482723857) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 14564270233) (lf 17181958334))) (node (node (node (lf 319495) (lf 3457321) (lf 319495) (lf 319495)) (node (lf 8560118005452542083208) (lf 116560715481146) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1613893) (lf 140202699612319)) (node (node (lf 1220629) (lf 3440993) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 129206509478091) (lf 1117024664621220008)) (node (node (lf 102815008792731) (lf 16107044869) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184565) (lf 132506252353737) (lf 132506789224625)) (node (node (lf 106113677893785) (lf 16107044881) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244535) (lf 1558297154224209946) (lf 141304224686273))) (node (node (node (lf 368657) (lf 3424567) (lf 368657) (lf 368657)) (node (lf 129205167055019) (lf 136352327729216) (lf 129205167055019) (lf 129205167055019)) (lf 918844288368394372) (lf 123710025212065)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 11363464596172608667668) (lf 7315529805) (lf 68727060930667)) (node (node (lf 4093911069) (lf 12214919222) (lf 4093911069) (lf 4093911069)) (lf 1414164371881812010) (lf 14832804037) (lf 1040439)) (node (node (lf 55528088969251) (lf 123155503644696) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405495) (lf 53332555767885) (lf 3293443))) (node (node (node (lf 647185) (lf 3424579) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 131955623329876) (lf 11879686309) (lf 11879686309)) (lf 57729796874311) (lf 1603340847951945796)) (node (node (lf 10671546515) (lf 3219847) (lf 10671546515) (lf 10671546515)) (lf 1515577) (lf 5436465227) (lf 132507057873069)) (node (node (lf 1302559) (lf 16107044871) (lf 1302559) (lf 1302559)) (lf 33539064504365) (lf 53332287332377) (lf 208915598639164)) (node (node (lf 30239321546787) (lf 128654135607336) (lf 30239321546787) (lf 30239321546787)) (lf 7084410014100092207262) (lf 139103053766813) (lf 3293453)))) (node (node (node (node (lf 873787397950718084) (lf 3490077) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678582280) (lf 109963377180726) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9445602264933595480224) (lf 123710025195727)) (node (node (lf 1319057) (lf 3424597) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 16912449636) (lf 12819226791) (lf 12819226791)) (lf 8560262138234951729288) (lf 62129453998121)) (node (node (lf 7969822190145161576584) (lf 12214902838) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94300641436780481776779288) (lf 62127843418185) (lf 62129856913489)) (node (node (lf 35736342749209) (lf 13422362641) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021037) (lf 119311307448473) (lf 141304359002361))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 128655343566906) (lf 58827831877675) (lf 58827831877675)) (lf 46734412128323) (lf 53332690051153)) (node (node (lf 46731190509587) (lf 3375461) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 120410416439491) (lf 61030076604459)) (node (node (lf 120409073885339) (lf 16912523388) (lf 120409073885339) (lf 120409073885339)) (lf 106115288604825) (lf 8855446076609906933904) (lf 1153054011597390000)) (node (node (lf 8264866511433774596240) (lf 16912449553) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356211759) (lf 122610245001371) (lf 141303956119745))) (node (node (node (lf 1286289) (lf 3440955) (lf 1286289) (lf 1286289)) (node (lf 1053944579064430763) (lf 119860189937736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1630279) (lf 141302345474265)) (node (node (lf 7822230218758660702340) (lf 3441009) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1499191) (lf 100344827939109294114947140) (lf 68726792478797)) (node (node (lf 6241624093) (lf 13422362631) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 14967054535) (lf 17249018089)) (node (node (lf 55528894308389) (lf 136349643374616) (lf 55528894308389) (lf 55528894308389)) (lf 106115691372719) (lf 68725987057693) (lf 3449251))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 123159932829786) (lf 15906218149) (lf 15906218149)) (lf 99135754527527676485877828) (lf 13134568226422339960868)) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (lf 66524279136309) (lf 7449731147) (lf 139104396091565)) (node (node (lf 4228112411) (lf 16912449543) (lf 4228112411) (lf 4228112411)) (lf 68723570860061) (lf 66526963769417) (lf 17249050861)) (node (node (lf 100616656707747) (lf 139649252048936) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 139103322218701) (lf 3244303))))) (node (node (node (node (node (lf 548899) (lf 3424531) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 116560312827956) (lf 11745419427) (lf 11745419427)) (lf 11806208975238779568160) (lf 9298167940976408625308)) (node (node (lf 1695879) (lf 3490121) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 138553095848026) (lf 3288719399) (lf 3288719399)) (lf 128106595147973) (lf 15570878630)) (node (node (lf 84628054252200188107194376) (lf 3383707) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524279136281) (lf 14027448523) (lf 69826572574827)) (node (node (lf 10805829783) (lf 10201735192) (lf 10805829783) (lf 10805829783)) (lf 68723839311901) (lf 14564368585) (lf 2089087))) (node (node (node (lf 565253) (lf 3227941) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 128655075131446) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 15101321375)) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605737) (lf 139653681234026) (lf 35737416605737) (lf 35737416605737)) (lf 58829979639883) (lf 16712016073)) (node (node (lf 50029725442067) (lf 14630469637) (lf 50029725442067) (lf 50029725442067)) (lf 106115288719529) (lf 101553901350691461298487312) (lf 13577312605488242360368)) (node (node (lf 53330676293661) (lf 14630920282) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472861) (lf 9150593986187708924056) (lf 141304358969569))) (node (node (node (lf 79791760533807327459983364) (lf 3309873) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 109964048269376) (lf 102816082665643) (lf 102816082665643)) (lf 55531042054213) (lf 12986944728738600517712)) (node (node (lf 46732801187861) (lf 3539301) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497320592) (lf 1053955576194228418) (lf 15839617226)) (node (node (lf 837756402579759250) (lf 10200743943) (lf 837756402579759250) (lf 837756402579759250)) (lf 9150449853405433594024) (lf 1531274456747122708) (lf 2039989)) (node (node (lf 1306066984232058915) (lf 98966247473176) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 34638576148527) (lf 122060489179290) (lf 9482761497348356702400))) (node (node (node (lf 1679493) (lf 3309887) (lf 1679493) (lf 1679493)) (node (lf 4094009381) (lf 136352864600136) (lf 4094009381) (lf 4094009381)) (lf 13893181639) (lf 9445746397716005191840)) (node (node (lf 10256632915856606773254) (lf 3408249) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 101717107859607) (lf 14027432133) (lf 68727060930637)) (node (node (lf 14832345243) (lf 14630838362) (lf 14832345243) (lf 14832345243)) (lf 103366643761306) (lf 14899937430) (lf 16711884985)) (node (node (lf 99517145063587) (lf 102265856147496) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309487) (lf 123709890977997) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 128654940913716) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 53332690034719)) (node (node (lf 927837191354318982) (lf 3457357) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 131956428636256) (lf 7449468971) (lf 7449468971)) (lf 128107132035269) (lf 62129454227529)) (node (node (lf 88520954912905) (lf 1089553) (lf 88520954912905) (lf 88520954912905)) (lf 31339638497305) (lf 14966972619) (lf 69826572574767)) (node (node (lf 12819095707) (lf 12080783412) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 16711950553) (lf 1720444884026638398))) (node (node (node (lf 1613957) (lf 3309863) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 139650191573046) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13624713411) (lf 17114587355)) (node (node (lf 10403094675) (lf 3318163) (lf 10403094675) (lf 10403094675)) (node (lf 91882494582086001678942224) (lf 138555109113976) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 12175328519691929477186) (lf 136905372803241)) (node (node (lf 10404224882845128286226) (lf 1089636) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297257) (lf 132506252353743) (lf 132507057660081)) (node (node (lf 106113677910169) (lf 1187940) (lf 106113677910169) (lf 106113677910169)) (lf 9298010295745849426076) (lf 1558297154291458074) (lf 141304358772929))) (node (node (node (lf 7379382255801213173892) (lf 3473717) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 12885721152) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 12986944727638820388896)) (node (node (lf 99516071190675) (lf 3457387) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674337476628) (lf 6241755211) (lf 15772237994)) (node (node (lf 2214830107) (lf 12080021511) (lf 2214830107) (lf 2214830107)) (lf 34638710399019) (lf 121510599237829) (lf 138555109834932)) (node (node (lf 93469629776035) (lf 109961363914776) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705567) (lf 53332555816989) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 3473729) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 123159530176596) (lf 11611234469) (lf 11611234469)) (lf 1630403) (lf 59930430971973)) (node (node (lf 10671562903) (lf 3506553) (lf 10671562903) (lf 10671562903)) (lf 101167352037526) (lf 15906611405) (lf 110016382146554406048989228)) (node (node (lf 12684861589) (lf 1106020) (lf 12684861589) (lf 12684861589)) (lf 35738222026797) (lf 1777753) (lf 68726792364093)) (node (node (lf 810742502000967812) (lf 119858042454056) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551866527) (lf 139103053766869) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3522841) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 139650057355316) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7121298999747529801888) (lf 69825364451359)) (node (node (lf 401425) (lf 3342673) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 15704342628) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 57731139051561)) (node (node (lf 7969714099905612644488) (lf 11275378728) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524816023593) (lf 53331750412361) (lf 13503584176538449985582)) (node (node (lf 14966841503) (lf 12483436602) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 16711884953) (lf 140754602934462))) (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 8560118009301034123400) (lf 119859250413626) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 42336097181763) (lf 17114587343)) (node (node (lf 29138736029715) (lf 3473761) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 120410282221763) (lf 1925227)) (node (node (lf 120407194837147) (lf 16107217008) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 8265082710607389065360) (lf 1153054011597586640)) (node (node (lf 123708011454621) (lf 16107315312) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 122610379350219) (lf 141304224555201))) (node (node (node (lf 630801) (lf 3277113) (lf 630801) (lf 630801)) (node (lf 129205167022243) (lf 138551351017536) (lf 129205167022243) (lf 129205167022243)) (lf 954873085387358340) (lf 141302345490641)) (node (node (lf 117110136316053) (lf 3342703) (lf 117110136316053) (lf 117110136316053)) (lf 12416622757) (lf 6241755205) (lf 68726792478821)) (node (node (lf 6241394717) (lf 12483354682) (lf 6241394717) (lf 6241394717)) (lf 1414164371881811994) (lf 121510330671253) (lf 2039929)) (node (node (lf 55528894275619) (lf 10201366552) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 68725987057749) (lf 3326211))) (node (node (node (lf 385055) (lf 3490115) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 136353669906516) (lf 12685025453) (lf 12685025453)) (lf 57730333745223) (lf 1603340847951945764)) (node (node (lf 12282159251) (lf 3375485) (lf 12282159251) (lf 12282159251)) (lf 35737953558581) (lf 5436465223) (lf 139104127639757)) (node (node (lf 2214846491) (lf 16107233392) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 66526426865737) (lf 1711436585126035516)) (node (node (lf 10846892702916925472774) (lf 131952670539816) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9371810785588751548590) (lf 123709890928845) (lf 3326221)))) (node (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678565896) (lf 116560447045686) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9445602264933327044768) (lf 140202833862875)) (node (node (lf 1450129) (lf 3473749) (lf 1450129) (lf 1450129)) (node (lf 855780697969082534) (lf 17046683748) (lf 855780697969082534) (lf 855780697969082534)) (lf 8560262142083443769480) (lf 66527500509225)) (node (node (lf 7969822190145161560200) (lf 12483338298) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719541) (lf 62128917192781) (lf 62129856716849)) (node (node (lf 53328528793625) (lf 13422960712) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021021) (lf 136904298930377) (lf 141304359002353))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 131953878499386) (lf 58827831894059) (lf 58827831894059)) (lf 55530505150531) (lf 53332689952801)) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 129206509461699) (lf 1630363545496281162)) (node (node (lf 102815008776339) (lf 17046683653) (lf 102815008776339) (lf 102815008776339)) (lf 136902151184553) (lf 1744981) (lf 1153054011328954544)) (node (node (lf 8265006124671624773776) (lf 16912621692) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211743) (lf 122060556427466) (lf 141303419248833))) (node (node (node (lf 1417361) (lf 3522875) (lf 1417361) (lf 1417361)) (node (lf 3288703019) (lf 123158724870216) (lf 3288703019) (lf 3288703019)) (lf 1468213065706651654) (lf 123709890896033)) (node (node (lf 7822230220957683957892) (lf 3457393) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4228325431) (lf 14027432139) (lf 68726792478765)) (node (node (lf 85837127663781805736280084) (lf 13422878792) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015911211163) (lf 14967054487) (lf 17249018073)) (node (node (lf 55528894341157) (lf 138548666662936) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372703) (lf 68725718556749) (lf 3482023))) (node (node (node (lf 1433745) (lf 3375433) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 14630551642) (lf 15906349229) (lf 15906349229)) (lf 99135754491495030974873608) (lf 15637995687)) (node (node (lf 18143619768341) (lf 3473789) (lf 18143619768341) (lf 18143619768341)) (lf 35737953558569) (lf 6375989319) (lf 1135039063399416012)) (node (node (lf 6375596059) (lf 16912539772) (lf 6375596059) (lf 6375596059)) (lf 35738221977645) (lf 53332287234073) (lf 17249050845)) (node (node (lf 11342766243) (lf 100067638165556) (lf 11342766243) (lf 11342766243)) (lf 9371806279240076607646) (lf 139103322218653) (lf 3260687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522835) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12282290339) (lf 119858847760436) (lf 12282290339) (lf 12282290339)) (lf 11806208975238779502624) (lf 1826911)) (node (node (lf 1433759) (lf 3162443) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (lf 110514274869385) (lf 1622182)) (node (node (lf 119307280507029) (lf 3441023) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542185) (lf 14027448519) (lf 62129856929871)) (node (node (lf 12819112095) (lf 11274616849) (lf 12819112095) (lf 12819112095)) (lf 68723570810925) (lf 16711885013) (lf 8523735135))) (node (node (node (lf 1122437) (lf 3162407) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 131953610063926) (lf 101716705222821) (lf 101716705222821)) (lf 5033746499) (lf 140202833862863)) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 136355548954736) (lf 62126769446957) (lf 62126769446957)) (lf 58829979607107) (lf 16712016041)) (node (node (lf 50031738724379) (lf 14630821978) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719513) (lf 101553901350691461164236816) (lf 13577312604388730732592)) (node (node (lf 53330676293657) (lf 15033171985) (lf 53330676293657) (lf 53330676293657)) (lf 139100905971885) (lf 1794139) (lf 141304358969537))) (node (node (node (lf 79791760605864921497911300) (lf 3375413) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 116561118134336) (lf 129204361732267) (lf 129204361732267)) (lf 55531042086981) (lf 12986944728738600517664)) (node (node (lf 83418980732527781374738436) (lf 3359083) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 1053962173263995074) (lf 15839617194)) (node (node (lf 981871590655615122) (lf 10201653272) (lf 981871590655615122) (lf 981871590655615122)) (lf 9150418326558640242840) (lf 1531272257522401300) (lf 2072789)) (node (node (lf 11208532131) (lf 100065759117336) (lf 11208532131) (lf 11208532131)) (lf 34638576148511) (lf 1810525) (lf 3162371))) (node (node (node (lf 1417373) (lf 3350935) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 138551887888456) (lf 7315234853) (lf 7315234853)) (lf 1646791) (lf 9445746397716005126304)) (node (node (lf 100615582834835) (lf 3424633) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 14832771277) (lf 68727060930605)) (node (node (lf 10805813397) (lf 15033171975) (lf 10805813397) (lf 10805813397)) (lf 104466155389082) (lf 14497136790) (lf 141303956185305)) (node (node (lf 6641602578041397330052) (lf 105564391079976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309471) (lf 139103322218715) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 131953475846196) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744825) (lf 69825498701903)) (node (node (lf 1187857) (lf 3490125) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 136354475212896) (lf 4228243495) (lf 4228243495)) (lf 114912455598217) (lf 62129454227497)) (node (node (lf 119309428007061) (lf 1187973) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119913) (lf 14966972615) (lf 69826438324303)) (node (node (lf 14966579355) (lf 12214255633) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 15101272217) (lf 141304358756543))) (node (node (node (lf 73735) (lf 3408169) (lf 73735) (lf 73735)) (node (lf 8560118009301034123428) (lf 105565599039546) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624729795) (lf 14967070879)) (node (node (lf 10403111059) (lf 3375457) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645491191824) (lf 139654620758136) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 113813212455107) (lf 132506789159081)) (node (node (lf 10404368998033204142098) (lf 15704342533) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297241) (lf 132505178579145) (lf 141303419314385)) (node (node (lf 123705863954585) (lf 15704342545) (lf 123705863954585) (lf 123705863954585)) (lf 9298023808193998979228) (lf 12765570287955624935450) (lf 141304224751841))) (node (node (node (lf 7379454313395251101828) (lf 3506485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649251) (lf 128655746220096) (lf 102816082649251) (lf 102816082649251)) (lf 117111747289283) (lf 123710025212113)) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (lf 1387139475112755220) (lf 5436448837) (lf 1941613)) (node (node (lf 4093878299) (lf 12080701492) (lf 4093878299) (lf 4093878299)) (lf 34638710399003) (lf 14832836821) (lf 1040505)) (node (node (lf 1351717) (lf 116558433779736) (lf 1351717) (lf 1351717)) (lf 96114251527134608588390430) (lf 68725718605909) (lf 3227907))) (node (node (node (lf 253969) (lf 3522881) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 14227898452) (lf 12684992683) (lf 12684992683)) (lf 1695943) (lf 57731139018789)) (node (node (lf 12282175639) (lf 3539321) (lf 12282175639) (lf 12282175639)) (lf 855785096552431766) (lf 8707854109071898132676) (lf 139104396091627)) (node (node (lf 14832345237) (lf 15704342535) (lf 14832345237) (lf 14832345237)) (lf 35738222026781) (lf 53332287332425) (lf 208915598770268)) (node (node (lf 810742502202318980) (lf 123156577386536) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200551833775) (lf 121510733455517) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (node (lf 89464347790445215167578120) (lf 102266795671606) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9445602264933595545776) (lf 12913288357932668928030)) (node (node (lf 663569) (lf 3375445) (lf 663569) (lf 663569)) (node (lf 11745452199) (lf 16107044964) (lf 11745452199) (lf 11745452199)) (lf 7969930299079227113608) (lf 66528037642313)) (node (node (lf 7969822190145161576596) (lf 12080685108) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023577) (lf 62128917192783) (lf 1974385)) (node (node (lf 8191210140627843104918) (lf 12885426193) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 123709622493385) (lf 140754602934462))) (node (node (node (lf 1122439) (lf 3162411) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034107016) (lf 123157785346106) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734143692867) (lf 17114587295)) (node (node (lf 46730922074131) (lf 3490145) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 102814874558611) (lf 16643981317) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 8855378520966094717072) (lf 1153054011597586608)) (node (node (lf 123708011454617) (lf 16643981329) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244511) (lf 122610379350171) (lf 141303956250849))) (node (node (node (lf 630813) (lf 3359035) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 139650862661696) (lf 837765199746654370) (lf 837765199746654370)) (lf 954875284410613892) (lf 123710025113761)) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058213) (lf 7315497029) (lf 59930565189709)) (node (node (lf 4093878293) (lf 12885426183) (lf 4093878293) (lf 4093878293)) (lf 1414163272302936090) (lf 14295802005) (lf 8120901689)) (node (node (lf 29140078370853) (lf 128653061865496) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 53332555767837) (lf 3350935))) (node (node (node (lf 647199) (lf 3227973) (lf 647199) (lf 647199)) (node (lf 15906250925) (lf 138552693194836) (lf 15906250925) (lf 15906250925)) (lf 44535120437257) (lf 1603338648727093284)) (node (node (lf 12282224791) (lf 3391869) (lf 12282224791) (lf 12282224791)) (lf 31339772813353) (lf 6376005711) (lf 139104127639725)) (node (node (lf 2214846487) (lf 16643981319) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 48933972287513) (lf 1711436585126035516)) (node (node (lf 10846928735012546469894) (lf 136350717116456) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 9371810785588751548574) (lf 139103322218709) (lf 3162383)))) (node (node (node (node (lf 73733) (lf 3211553) (lf 73733) (lf 73733)) (node (lf 97318121824421) (lf 119858981978166) (lf 97318121824421) (lf 97318121824421)) (lf 9445602263833815416992) (lf 123710025195679)) (node (node (lf 1712273) (lf 3490133) (lf 1712273) (lf 1712273)) (node (lf 1450033) (lf 131957099724906) (lf 1450033) (lf 1450033)) (lf 8560262142083443753096) (lf 16712081641)) (node (node (lf 1269787) (lf 12885991488) (lf 1269787) (lf 1269787)) (lf 101717107974313) (lf 62128917192777) (lf 13577312605488510992464)) (node (node (lf 53330676293663) (lf 14227767313) (lf 53330676293663) (lf 53330676293663)) (lf 106115557138605) (lf 123709622395033) (lf 141304359002337))) (node (node (node (lf 1122313) (lf 3457325) (lf 1122313) (lf 1122313)) (node (lf 58827831861283) (lf 136351925076026) (lf 58827831861283) (lf 58827831861283)) (lf 55531042021443) (lf 53332555800657)) (node (node (lf 29139004497941) (lf 3424613) (lf 29139004497941) (lf 29139004497941)) (lf 132504104607913) (lf 129207314800843) (lf 1630363545496281130)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184537) (lf 48933972254741) (lf 9445818463007429755056)) (node (node (lf 1335331) (lf 17046683665) (lf 1335331) (lf 1335331)) (lf 69823350956087) (lf 122060556427418) (lf 9482770506747171700960))) (node (node (node (lf 1679505) (lf 3277117) (lf 1679505) (lf 1679505)) (node (lf 3020251173) (lf 13422592072) (lf 3020251173) (lf 3020251173)) (lf 1468216364241534982) (lf 123709622460577)) (node (node (lf 7822230220957885309060) (lf 3482023) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437260579666835849238) (lf 13758980293) (lf 68727060930661)) (node (node (lf 10805813403) (lf 14227767303) (lf 10805813403) (lf 10805813403)) (lf 104466222637226) (lf 14564253847) (lf 17249018041)) (node (node (lf 88253503491431971867082756) (lf 139648178307096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117047) (lf 68725718556701) (lf 3514795))) (node (node (node (lf 1695889) (lf 3408201) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754527523827993837576) (lf 1900742)) (node (node (lf 84628054252200188107210772) (lf 3506557) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35737953558553) (lf 7449731143) (lf 1135039063399415980)) (node (node (lf 6375596055) (lf 17046683655) (lf 6375596055) (lf 6375596055)) (lf 35738221977629) (lf 66526963769369) (lf 17249050813)) (node (node (lf 100617059377319) (lf 102266661453876) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 8265136760400524181660) (lf 3293455))))) (node (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 123157382692916) (lf 12282355879) (lf 12282355879)) (lf 11806208975238511067168) (lf 53332690034767)) (node (node (lf 1695903) (lf 3195211) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 15033204832) (lf 7449485359) (lf 7449485359)) (lf 114912455614601) (lf 1908841)) (node (node (lf 119307817394327) (lf 1106053) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542169) (lf 14966989007) (lf 62129856929839)) (node (node (lf 14966595743) (lf 11275477032) (lf 14966595743) (lf 14966595743)) (lf 68723570810909) (lf 14564368537) (lf 8523735103))) (node (node (node (lf 1220741) (lf 3211559) (lf 1220741) (lf 1220741)) (node (lf 128105521160357) (lf 136351656640566) (lf 128105521160357) (lf 128105521160357)) (lf 1450199766641705027) (lf 140202833862815)) (node (node (lf 1234000593027235859) (lf 3277149) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 62126769446953) (lf 138554572243056) (lf 62126769446953) (lf 62126769446953)) (lf 12175256455500821782594) (lf 15638012073)) (node (node (lf 50031738740763) (lf 15033475168) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184567) (lf 123709085573321) (lf 141303419347177)) (node (node (lf 87045020344130017658339344) (lf 15033573472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139100905971869) (lf 52233044189259) (lf 141304358904033))) (node (node (node (lf 110512261243017) (lf 3391797) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 119859653066816) (lf 102815948431523) (lf 102815948431523)) (lf 97926681115943859833552900) (lf 12986944728738600452128)) (node (node (lf 83418980840616371454885892) (lf 3391851) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538930286629) (lf 1679437) (lf 129758144315562)) (node (node (lf 981886983952629915) (lf 11274616839) (lf 981886983952629915) (lf 981886983952629915)) (lf 9150449853405299277976) (lf 1531274456545656852) (lf 2072757)) (node (node (lf 11476967587) (lf 102264782405656) (lf 11476967587) (lf 11476967587)) (lf 69823216705591) (lf 53332555817045) (lf 3187075))) (node (node (node (lf 1679517) (lf 3408193) (lf 1679517) (lf 1679517)) (node (lf 90673421238059478307651620) (lf 139651399532616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13893165251) (lf 9445746397715736690848)) (node (node (lf 10268893331) (lf 3449251) (lf 10268893331) (lf 10268893331)) (lf 104465954168998) (lf 15906513101) (lf 68726792429645)) (node (node (lf 12684894365) (lf 15033491552) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 122060287819926) (lf 1153058409375531192)) (node (node (lf 774711505958748292) (lf 109962437656616) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551866551) (lf 123709890977949) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (lf 141300197728441) (lf 69825498701855)) (node (node (lf 139273) (lf 3539279) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 138553498501216) (lf 11879702699) (lf 11879702699)) (lf 128107668906181) (lf 66527500738633)) (node (node (lf 119309428072601) (lf 10201636888) (lf 119309428072601) (lf 119309428072601)) (lf 66524279119897) (lf 999913480378728646) (lf 69826438324271)) (node (node (lf 12819095703) (lf 12215001142) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 16711885001) (lf 17181958366))) (node (node (node (lf 188423) (lf 3424553) (lf 188423) (lf 188423)) (node (lf 8560081976655523119240) (lf 109963645616186) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 111063963566275) (lf 140202699612367)) (node (node (lf 84672462880915) (lf 3408225) (lf 84672462880915) (lf 84672462880915)) (node (lf 106114751783085) (lf 139654889193596) (lf 106114751783085) (lf 106114751783085)) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 87421711769747) (lf 15704563818) (lf 87421711769747) (lf 87421711769747)) (lf 106115288703129) (lf 132506252353741) (lf 141303419314353)) (node (node (lf 123708011454623) (lf 15704662122) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 1558296054712582170) (lf 141304224686305))) (node (node (node (lf 237585) (lf 3522869) (lf 237585) (lf 237585)) (node (lf 129204361715875) (lf 131954281152576) (lf 129204361715875) (lf 129204361715875)) (lf 117111747322053) (lf 141302345490653)) (node (node (lf 117110136283283) (lf 3162479) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136010772) (lf 6241787981) (lf 62129722712165)) (node (node (lf 2214830101) (lf 12214255623) (lf 2214830101) (lf 2214830101)) (lf 11584834534455803985946) (lf 14564368581) (lf 991287)) (node (node (lf 29139809902627) (lf 119856968712216) (lf 29139809902627) (lf 29139809902627)) (lf 96114251522628260181950494) (lf 51133398294557) (lf 3260675))) (node (node (node (lf 385041) (lf 3547567) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 128657088397396) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 59930162274341)) (node (node (lf 100615985488019) (lf 3187075) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 1695823) (lf 132507057873101)) (node (node (lf 14832607389) (lf 15704580202) (lf 14832607389) (lf 14832607389)) (lf 68723839311931) (lf 66526963769429) (lf 208915598770236)) (node (node (lf 1368103) (lf 11275108392) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 139103053766861) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (node (lf 89464347826474012186542088) (lf 105565330604086) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9445602264933595545760) (lf 15101321435)) (node (node (lf 1187977) (lf 3391829) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 16643981412) (lf 12819226795) (lf 12819226795)) (lf 8560226109437932765320) (lf 66528037642281)) (node (node (lf 7969822186296669536392) (lf 12214255621) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279021593) (lf 53331750395977) (lf 62129856946257)) (node (node (lf 1318945) (lf 12886089792) (lf 1318945) (lf 1318945)) (lf 139100906021045) (lf 123709622493337) (lf 17114579134))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 12483067962) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 1843297)) (node (node (lf 29139004465171) (lf 3514795) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607919) (lf 129207314784459) (lf 61030211084331)) (node (node (lf 120407060603027) (lf 16644087928) (lf 120407060603027) (lf 120407060603027)) (lf 136901614280857) (lf 8855446076609906966672) (lf 1085497268139327664)) (node (node (lf 7084274890716363292816) (lf 16644186232) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823350956091) (lf 121510733373595) (lf 141303956250817))) (node (node (node (lf 9887797121271134814212) (lf 3391803) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 116561655005256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 954875284611965060) (lf 123709890961617)) (node (node (lf 7822122132367603810436) (lf 3408241) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 846777897163456660) (lf 7315628109) (lf 59930565189677)) (node (node (lf 6241361941) (lf 12886007872) (lf 6241361941) (lf 6241361941)) (lf 1414164371814563866) (lf 990910679573102740) (lf 1693419987324829752)) (node (node (lf 55528357437477) (lf 131951596797976) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117051) (lf 68725987057741) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 3211591) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 139652204838996) (lf 12684992677) (lf 12684992677)) (lf 57729796874249) (lf 1603340847750348836)) (node (node (lf 6715326495144419672198) (lf 3416479) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813337) (lf 7449747535) (lf 139104396091597)) (node (node (lf 2080595991) (lf 16644104312) (lf 2080595991) (lf 2080595991)) (lf 68723570860077) (lf 66526426865689) (lf 1711436585126035516)) (node (node (lf 10846928735012479320070) (lf 138549740404776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9371810785588751483038) (lf 123709890928797) (lf 3211535)))) (node (node (node (node (lf 172037) (lf 3277089) (lf 172037) (lf 172037)) (node (lf 101716705222823) (lf 123157516910646) (lf 101716705222823) (lf 101716705222823)) (lf 1597507) (lf 15101321423)) (node (node (lf 1204243) (lf 3539285) (lf 1204243) (lf 1204243)) (node (lf 62125695688745) (lf 136355146301546) (lf 62125695688745) (lf 62125695688745)) (lf 1663051) (lf 16175145161)) (node (node (lf 50029859676187) (lf 13422862408) (lf 50029859676187) (lf 50029859676187)) (lf 101717107974297) (lf 101553310987325458780586000) (lf 13577312605488510992432)) (node (node (lf 35736342732825) (lf 14228267092) (lf 35736342732825) (lf 35736342732825)) (lf 106115557138589) (lf 136904298930329) (lf 141304359002305))) (node (node (node (lf 40134926082057) (lf 3178801) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994520702001000833058) (lf 138550948364346) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412161093) (lf 53332555735073)) (node (node (lf 46731190542357) (lf 3457381) (lf 46731190542357) (lf 46731190542357)) (lf 7084346957107568115856) (lf 129207314768067) (lf 1630362445917274154)) (node (node (lf 120409073901723) (lf 1187847) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 51132995510293) (lf 2072825)) (node (node (lf 2617548835) (lf 17046839422) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 999920078253801626) (lf 9482770506747171569856))) (node (node (node (lf 1286277) (lf 3244351) (lf 1286277) (lf 1286277)) (node (lf 7315234859) (lf 128656283091016) (lf 7315234859) (lf 7315234859)) (lf 13490512067) (lf 9445746397716005191888)) (node (node (lf 1237015) (lf 3252619) (lf 1237015) (lf 1237015)) (lf 105015777091751) (lf 14832738507) (lf 62129722662989)) (node (node (lf 10537361557) (lf 14228185172) (lf 10537361557) (lf 10537361557)) (lf 104466222637210) (lf 14966907031) (lf 16712016089)) (node (node (lf 88255274378863047984037892) (lf 98967321215016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117039) (lf 105180088500219139439820828) (lf 3547567))) (node (node (node (lf 1302663) (lf 3424585) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (lf 99135754527527676485877768) (lf 1900710)) (node (node (lf 84628054252196339615170568) (lf 3539325) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 66524816023607) (lf 7449862223) (lf 1135037413930401964)) (node (node (lf 6375858207) (lf 17046757502) (lf 6375858207) (lf 6375858207)) (lf 68723839311925) (lf 66526426767385) (lf 141304224653533)) (node (node (lf 11745435815) (lf 105565196386356) (lf 11745435815) (lf 11745435815)) (lf 96716463925156082222497824) (lf 9298167940976811278492) (lf 3326223))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ac617c82ff13fd 0x285c559c31313c1 0x2ade1848a16956b 0x23e255cc0ed0ac9) (w 0x2af63b68abb8fb2 0x2afe08e80b1015d 0x1fda560c7f700ed 0x1403b87c911e2)) (q (w 0x2b1625c842e9587 0x1582563c44314b5 0xdfc3b74ac988ca 0xd7a566c6dd1597) (w 0x18bc2dd4acf8716 0x1aa569c4bd15a3 0x1fa2379c6f50de6 0x1bd602b87c511de))) (q (q (w 0x12fc3644ad5800a 0x1f163e2800495af 0x15c3e5c7cb0fd5 0x72a3fbc7f70fd7) (w 0x13840354ad98532 0x2b6e36286cb04f6 0x1aa56ec39b0de5 0x76c37a4adf8bde)) (q (w 0x225c2a146f5800a 0x15ac2b04ae18fae 0x2b963ed88be95c7 0x1e5a573c1410b79) (w 0x2bae1f58ae98c6a 0x2bb64e880c1140d 0x2bbe45d88f711c5 0x1702578c79b0f1d)))) (q (q (q (w 0x1e843c74af389c2 0x2bde48188c495eb 0x1b4c35d4af991e6 0x2bf636786bc95f7) (w 0x8fa57fc2530d95 0x16142b14b018502 0x2c1622186749607 0x20e2583c3750591)) (q (w 0x159240bc81711a2 0x237c43c48398b06 0x119434048798ff2 0x2c2e47487569613) (w 0x11f4441c7dd1105 0x119441c4b0d91d6 0x21563f088549073 0x1dc2414c8df1051))) (q (q (w 0x18ac2b44b0f8b92 0x239447388d89623 0x240648189009627 0x225a58acae51095) (w 0x2c6643e8b1791ee 0x227458dc8b71099 0x237444d4b1d859a 0x2c7e2a288bf917e)) (q (w 0xbaa3eec7dd1139 0x211c1664b21863a 0xe840354b2391ee 0xcec15e82328743) (w 0x213e3ef884e964b 0x158a593c5e10b79 0xc6c1744b298b02 0x2cb61eb8ace9657))))) (q (q (q (q (w 0x238c597c8f711e9 0x2cce23585689663 0x2cd631484bd0b85 0x1dc23edc7db1061) (w 0xe441af483186de 0x2ce631585bc966f 0x2cee47288e710d1 0x204259ec7d911c9)) (q (w 0x2cfe4758811916e 0x22ea5a0c6f900d5 0x2d1643e8b4391ee 0x211a5a3c6170ac5) (w 0x2d2e4338b4991ee 0x22a5a6c7d91161 0x8045904b4f8532 0x2d46232867c9643))) (q (q (w 0x20b25a9c6330f1d 0xd7a5aac6751686 0x80433f4b5787ce 0x2d6e1e882e896b3) (w 0x21225aecabb1131 0xf745954b5f9576 0x2d0637b8b4096c3 0x20ba5b1cb5f0ee1)) (q (w 0x1f7c419482f91ce 0x2d9647682171067 0x15925b3c14106c9 0x23dc4574b6988ca) (w 0x1f543ff4b6b912e 0x225c2a247d580ee 0x234443047ff8fae 0x80417548618ff6)))) (q (q (q (w 0x2dbe58b88e296db 0xbaa5b8c4590d09 0x7bc3424b73840a 0x220646e888096eb) (w 0x10525bbc8af0c89 0x1a8439e4b79857a 0x2df634f867e96f7 0x15925bfc61f0cbd)) (q (w 0x118c33e4b818b0e 0x2e161ee87929707 0x1e525c3c5290e75 0x17c456f4b8987be) (w 0x2b42f8814295bf 0x2e2e2e185bb0ad2 0x2e36530869313e5 0x2e3e185803f0205))) (q (q (w 0x2a6a5c6cb8d1529 0x1cf25c8ca670d26 0x16c02e809d0dfe 0x269c2c586669727) (w 0x27ba5cac099013a 0x29725cbc6990d16 0x2e345cb89e70d1a 0x2e5e2748454971b)) (q (w 0x19f25ccc46b0cf9 0xc8c1734b9b88da 0x2e7e101867e973b 0x8ca1d0c3a30741) (w 0x2e8619183a38402 0x2e8e21584dd08a9 0xb325d2c8ef1109 0x2e9e06081d90616)))))) (q (q (q (q (q (w 0x19ca5d4c3b70f15 0x7645d38bab962a 0x12942508ad4975b 0x16ac2d481250252) (w 0x15025d7c239047a 0x110c5d8c671117e 0x1b4c4d9899b0d16 0x26ec4d58b930b36)) (q (w 0x1cfc3af875b0c06 0x15ac4d7809b0b8a 0x22f25d9c54d133e 0x2ede3388bb5957a) (w 0xb2a5dcc6d30886 0x2ee44d54bbb8182 0x1dc25dec9af1773 0xf7420d4bbf86fe))) (q (q (w 0x17402c8bb29783 0x2ef434789aa9767 0x2e4c34489b2977b 0x2f0e343809b1356) (w 0x266a5e0cbc1131d 0x2ecc4db8bbd0b12 0x17142a6899f0c06 0x2ece4dd805d00b2)) (q (w 0x266a5dec6d30ed9 0x268a5dcc5891772 0x26ec5dc85cd0c2e 0x27404c8665135e) (w 0x1f1c3e24bb39766 0x2ecc2c0899e8f8b 0x2c7c3384bb39786 0x2f0e34580c11773)))) (q (q (q (w 0x260c4d986d30886 0x262c5c989ab1336 0x1d7c2cd859f133e 0x2ecc4db87410e86) (w 0x26ec2b589af0136 0x26fc3d589969727 0x238c3ab874d062a 0x110c33888bb0fae)) (q (w 0x267c4d586d30d1e 0x16342c0899b1306 0x2e4c3ad89b70b12 0x2e4e4dd856b135e) (w 0x1a3c5d9c4430ce1 0x1a9c18b8986978b 0x11942c884971306 0x25c3ab86710862))) (q (q (w 0x2f1e4d5856b013a 0x26ca5e4c74d137d 0x2f1c34386890e6e 0x238c45e8bc51336) (w 0x23d447c87d70fb2 0x174c04e809b0eda 0x16c37f8b93134e 0x26bc4d586d300ba)) (q (w 0x3042a14bc79376 0x15ac2d089831797 0x266c3458bb2979b 0x1f6444c88bd179a) (w 0x1cf44d9876d11f2 0x1d0c3af875b1316 0x1bfc3698bc7136e 0x26c02e805b1356))))) (q (q (q (q (w 0x26ec2e989af013a 0x2e725e3cb93134e 0x2f3e1ee8bcd8402 0x265c4c78987137e) (w 0xc2417c830d0e9a 0x8044c74bd18eae 0xf5c20c4bd38466 0x2af655e88e497ab)) (q (w 0x2f4434785831335 0x26ac3a089b70ad6 0x2f225ebc7491316 0x8bc4c34bd987ae) (w 0x108c33886870d22 0x7240e384f9094e 0x8dc12b86bf0d7a 0x1f1c4428bd906ba))) (q (q (w 0x15c4cb89930fd2 0xd9c1c2837f06ea 0x1dbc2e485d70bb2 0x231445d88f50eda) (w 0x238447187e10fae 0x26ac4c586d317ae 0x267c3a08749136e 0x26ec5c989a7178e)) (q (w 0x25c046807b00b6 0x1f1e4d789090136 0x26420c879f1791 0x1f8639f89b70136) (w 0xf74442c74f131d 0x26dc3a689bf118b 0x261c5d0888491c3 0x25c5e886870d22)))) (q (q (q (w 0x1cfc4704b938136 0x76458247e18fc2 0x1a844cd898711c3 0x1f1a5e3c6870d3e) (w 0xce44c347e18fc2 0xb2406081d91306 0x231420d82f10596 0x1f5c04d8099108e)) (q (w 0x1e42423cb9311c6 0x1fa402b4b93918a 0x1df44238bc88fd3 0x26dc2b587e106ce) (w 0x26ac3a3898b0e7e 0x1f863e38745133e 0xbba423c3090ead 0x1a9c33e4bd98402))) (q (q (w 0x2f145778bd097b7 0x1a9c4d9899b0d9e 0x261c100822f0d42 0x26c04b81cd03b2) (w 0x1cfc42389b695df 0x1cf2423c7471316 0x1b3c4d98bc70f36 0x1f5c45d86730d9a)) (q (w 0x263c577884711c6 0x26c3a6874f137e 0x262c39f89b7013a 0x26ac3a2899f0e8e) (w 0x1e6c39d4847935e 0x2f2445dc09d0136 0x211c34386891366 0x211e39f89b71356))))))) (q (q (q (q (q (q (w 0x2bbe18483690591 0x1f1c3f08847132d 0xda420147c78ad6 0x2f1e06085448fc3) (w 0x265a5eec0bd0595 0x26418482f91782 0x9842044bc18136 0x1fdc03b4bdf84c6)) (q (w 0x1f225f0c1a30fef 0x2f407e47c991e2 0x1a243384be3833e 0x1d444df4be58d9e) (w 0x2fa6369876e97cf 0x2fae36a84450ce1 0x22125f6c5d30ed9 0x11043384bef863e))) (q (q (w 0x2fce106840097e3 0x26c04b82010455 0x25c195823497eb 0x14743924bf78136) (w 0x2fee28e871c97f3 0x22f25fec6a5130d 0x1f7c4364abb9576 0x21b626185c28fbf)) (q (w 0x16ea5ffc74d136d 0x1a3c4cd4c018986 0x1a0610286809807 0x2f4a602c2050d09) (w 0x26c04b82f10606 0x301e0cd864897a7 0x1f663ec88990a85 0x26c04b832b0745)))) (q (q (q (w 0x302e22185409813 0xa9c38f4c0d933e 0x26c3768738981f 0x6943224c11813a) (w 0x30560ec86749827 0x26ac1bf81d905a1 0x1dc260bc73f1376 0x2d344724c1986ce)) (q (w 0x43408480ae969b 0x180c30b86008213 0x46260dc05d00b2 0xbc4187898301da) (w 0x46260ec099012e 0x19d260fc0ed064a 0x2c1229ec2cd0a7a 0x30860ec82c9162a))) (q (q (w 0x26da428c8e710a1 0x306c5e48c238e7e 0x15b428e86429837 0x309e06082cc984b) (w 0x126a609c5711825 0x25c23286a30b1e 0x21e403b4c29813a 0x30ae34e873a90f3)) (q (w 0x306c310862b0bf9 0x19ca60dc05d00b2 0x3b45c04c2d83b2 0x3b42c38118985f) (w 0xbfc18a898f1306 0x30c604c809705e2 0x30ce28e85790c85 0x188431587450bfd))))) (q (q (q (q (w 0x30d660d805d00b2 0x25c076832d0231 0x2cbc4574c378132 0x30ee419821a9873) (w 0x1d3461ec741136d 0x30d44df8c1b187f 0x30d6614899a9837 0x310647f884f0591)) (q (w 0x1db2621c77103b2 0x1dc23ebc7d711ea 0xc9c20d4c4586ea 0x1e9404d809907ba) (w 0x31263a789b6988f 0x19ca625caf90d79 0x21241654c4d8d9e 0x540a0886c989f))) (q (q (w 0x314e368876c98a3 0x2e1245ac8b71169 0x2f4c4c34b858f3e 0x2d343ab4bd3862e) (w 0x22125a6c1a50c8a 0x15342fe4b85970a 0x265a62ac05900ba 0x1da62bc983062a)) (q (w 0x1e3c4df47f98ff2 0x2c6c1654c598e9a 0x238c3ab489d913a 0x2e5462c89b69637) (w 0x306c62a86370cb2 0x316e3ce866698ab 0x11e25b7cb6f0a81 0x1eb43334c5d8a3a)))) (q (q (q (w 0x236e46e88da98bf 0x25c34384650935 0x15fc3ab4c61813a 0x2cc6598875698c7) (w 0x2cc2632c1fb0cfd 0x260c4cd8acd0afe 0x3b423289b3132e 0x26fc4c787a70f56)) (q (w 0x26dc4c5874d0e9e 0x1d043a485610ac6 0x17fc33389bb1356 0x315404c805900ba) (w 0x1cda633cc1b013a 0x31a604e809b0d9a 0x1ed44d9868b1869 0x1e9c4df4c6b9356))) (q (q (w 0x26dc34489b30e9a 0x199c4d58c6718d6 0x26402c805d0bfe 0x319e60d809d18aa) (w 0x30c44cb87ab1791 0x1742ff866718ce 0x27462a809900b2 0x319e3a28c3d1836)) (q (w 0x21aa5d7cbaf0d79 0x2ffc4df4c6b91b6 0x17f43008c5b18be 0x16402e8c5518ce) (w 0x17f660d809d0132 0x180634a8c611335 0x263c5c280ed18ad 0x1d343a78563137e)))))) (q (q (q (q (q (w 0x192a62ac56f0eae 0x265c4c1851d034a 0x11945c280ed1336 0x158c2b089bf131e) (w 0x239c458874d0e9e 0x267c2b78c5511ca 0x17142f285eb134e 0x239630085fd1836)) (q (w 0x15225c2c3390825 0x78c5fa4c558886 0x307418b898b130e 0x30344d54bf585e2) (w 0x1c043624c0d8e92 0x262c622899304a6 0x23d462989af181a 0x1d5c47188f7112e))) (q (q (w 0x266c00c857f17ea 0x1742e2846508d6 0x1c5402d890d1282 0x158447289bb0c02) (w 0x158c076898301e6 0x3162300c8851836 0x16402e86030cb2 0x3162300c6011836)) (q (w 0x1806300877b1836 0x1e3c3cb88c50f85 0x178438a87531836 0x2f242fe86010bd6) (w 0x2396076898e8c03 0x15ac2bc8ac91335 0xf744cb8c310eae 0x2fd63a7898f0f2e)))) (q (q (q (w 0x19f42328c031355 0xf9c4424c038d0e 0x1ea44cb88311326 0x23d42e287970f1e) (w 0x300c5fa88e311ee 0x269c02c805d0c06 0x306c30089b31376 0x54056886c97eb)) (q (w 0x30363d3878e9807 0x2fd430089b31836 0x18044d98c1b15e2 0x2fd62c18ac88c03) (w 0x21fa300c6011791 0x1d04301487f91ce 0x18044db805900ba 0x23e44738c4e983b))) (q (q (w 0x3041838bbf1863 0x2fdc4c34c4f86fe 0x21241688c17039a 0xc1c5df88f911ce) (w 0x1d0c4c5837f0182 0x1ee44c189970eb2 0x162c5ca899f186e 0x171460e86370bc2)) (q (w 0x18044db85fd1836 0x1e8c5f345fd9376 0x16402e86030cce 0x17f44c7809d0132) (w 0x17f660d8601136e 0x17f62fe86011879 0x180a5cac3f10f2d 0x16402e85850b16))))) (q (q (q (q (w 0x17f62fe8601136e 0x19c2407c8e7101d 0x1cfc2fe4be7968a 0x22f22fec601136e) (w 0x2aec339460191ce 0x2fde345876d117b 0x1e3a60bc741133d 0x1f5c46b4c1d8f32)) (q (w 0x1e8c3c747d78e3a 0x22664738898987b 0x1db462bcb5d0a81 0x316e36e844318b3) (w 0x150262fc2a70e49 0xf9c1774c619632 0x150445f867498cf 0x233e47788ce98db))) (q (q (w 0x1e5c3c783d70f85 0x31c621584c298df 0x7643388b150591 0x1fd647787f498e7) (w 0x31b263ac9770115 0x31e60ec8c778886 0x31da63dc56d1815 0x1e4263bc1d90ada)) (q (w 0xe45a74c7d87d2 0x19c45a2847c969f 0x150458c847c98ff 0x225c2a04b19807e) (w 0x15b45d8489791ee 0x320627385329763 0x320e51c836f1499 0x32161ed80e905d1)))) (q (q (q (w 0x1aa643c19307ed 0x1912644c5f90bf6 0x22c42ec877102a2 0x2141f94c8b91f2) (w 0x81417743f387ea 0x32363468c0e87eb 0x1bf2647c20105cd 0x2b6a37dc6fb00d2)) (q (w 0x1bf61b2835d02c2 0x1dbc648cb2f11ad 0x1cea64ac71f1927 0x1d9a64bc7bb0a62) (w 0x1b7464a4c998d5e 0x6040ae81b89937 0x327631587968303 0x29ca64fc25306b9))) (q (q (w 0x1d4453b4ca18e9e 0x23dc47a876e9947 0x32962e4876c91eb 0x36a653c1c906b9) (w 0x1d9a654c0ab02be 0xd72655c6af0b42 0x237c43a4cad84a2 0x15c3e5884090eb)) (q (w 0x12657c2a90f97 0x218403b47c98f92 0x32c60d9841890c3 0x2f3450d87a51945) (w 0x324e649871c9967 0x286c6518cb30f21 0x139c39d4cb3979a 0x197439e44e78e6a)))))))) (q (q (q (q (q (q (q (w 0x32d62e48a688cbb 0x1fc265bc6d10edd 0xb2a3f8c0571156 0x1dc265cc0bd070e) (w 0x111a65dc5d9070e 0x111e23f84810842 0x2f3450d8cb31941 0x32ce31087929943)) (q (w 0x143a3fac7f500ed 0x1bc40354cbd88da 0x14bc3324cbf8dde 0x330e0c6835e9983) (w 0x105a47ac8f511c5 0x23dc4634cc582ba 0x21264738848918f 0x232a663c0470235))) (q (q (w 0x12f436148cb91ba 0x332e23686849993 0xf4450d83d71945 0x12f42dd4ca19942) (w 0x180c03483ac9947 0xc1c2014ccd82de 0xac5d14ccf834a 0x31c626e8c709747)) (q (w 0x602654c0271951 0xa40f241818132 0x7a601481e883cb 0x7aa0f3c02903cd) (w 0xac22b41eb8052 0x1146015845088af 0x6ea22ac02b08a9 0xa40f641bb8132)))) (q (q (q (w 0xb0e04d82c283db 0x82206ec02701b9 0xdc07b42098072 0x6e604c81b881ef) (w 0x12a580c25b1601 0xd4024404b806a 0x6de04c81b68093 0xb0215fc09b057d)) (q (w 0x9c06d42c18136 0x35e01380d681b7 0x35206cc02701b1 0x27429a40d5804e) (w 0x14de04e85368a6b 0x132299c09d0a65 0xac2294035806a 0x114e04e8538809b))) (q (q (w 0x302229cc02b172d 0x1e6c6084b978d4a 0x30462c98c369813 0x11261bc09d1901) (w 0x2542924045803a 0x148604a85208a4b 0x102291c0950a45 0x740214041803a)) (q (w 0x147e04a851e8087 0x117222dc03308b5 0xc40fb445d8066 0x7d601881f483ef) (w 0x38a0f9c03103e5 0x840ef40e3805e 0x77601081dc83bf 0x31a154c0930551))))) (q (q (q (q (w 0x7c06240c7803e 0x6a604881a8818b 0xaaa0d3c091034d 0x24c15642ab8126) (w 0x2f061788bc0855b 0x32125c4c7a91711 0xcfc6554c81864a 0x2f8e1838be2990b)) (q (w 0x30825fbc6dd17ed 0x1f340024c218d26 0x1f3e3e780048f9b 0x123e8c7d10009) (w 0x1fbc02b40058fa6 0x1fb63f680568fa7 0x1da02bc7f300ad 0x1ff403b47ef8ff6))) (q (q (w 0x1fce40280a680ef 0x29a3fdc803014d 0x20640ad40a79002 0x70e41081c282b7) (w 0x109a133c83d04cd 0x21c421347fd90e6 0x200644684d8884f 0x140226cc88b09b1)) (q (w 0x23741334501911e 0x136646e84d884cf 0x1ff20adc8b702b5 0x22dc40047fd916e) (w 0x200e43788129003 0x1fca402c86f10b5 0x240c45047f390de 0x206647b88569027)))) (q (q (q (w 0x29a410c8f71145 0x23dc0e140a791ee 0x1fee47387fa8387 0x2022213c8e7084d) (w 0x23bc412480991de 0x20d64778834904b 0x221a41bc8f1106d 0x237c3f3483d91e2)) (q (w 0x208e46f88228fcf 0x1f3a3e6c8df0f99 0x23443e947cf91a2 0x1fbe46887ee8fa7) (w 0x1da3e8c8ab0fa1 0x219400240779156 0x15e4328056800b 0x6201bc0370031))) (q (q (w 0xe400c40838106 0xee01d80188073 0x6203fc07f0031 0x250400c40818102) (w 0x216e4b1801890af 0x62432c9530031 0x25ac00c486f9292 0x21ce4a2801890e3)) (q (w 0x62443c94d0031 0x25bc00c488b92b6 0x223e4bf8018911b 0x62450c9770031) (w 0x25ec00c48a392ce 0x22de4a880189157 0x62468c9570031 0x25cc00c48dd92be)))))) (q (q (q (q (q (w 0x36006808a8033 0x22a007c00f0115 0x241c04540118022 0x11601680448117) (w 0x10a020c02d0081 0x23c0224043805a 0x1060478040808b 0x12a021c08f0085)) (q (w 0x94024404b804a 0xd601280348093 0x22a42bc90d10ad 0xf4459b408b921a) (w 0x216e492885a91bf 0x21ba432c91b10c9 0x24ac438486f9226 0x21ce487887290e3))) (q (q (w 0x222a443c915110d 0x24bc446488b923e 0x223e49e888e911b 0x228a450c9371141) (w 0x24e445548a3924e 0x22de48c88b69157 0x2372468c91d11a1 0x24cc00c48dd9242)) (q (w 0x239e0eb86728033 0x10220f2c26b03c9 0x1b2a477c1a50622 0x1002478c6c304de) (w 0xb2247bc3b105f6 0x2c1a481c30503b2 0xcb44fd490783b2 0x71c0f2490d9386)))) (q (q (q (w 0x1b0c478870083cb 0xec01c8684924b 0x250603381429273 0x241c4a2cb5f0edd) (w 0x1ac24a4c3750dba 0x122633f86850912 0x253642d85c91145 0x9d44a8c2690d89)) (q (w 0x3cc17449538582 0x1b4436e8a9292af 0xc4417d89c492b7 0x278417e89c092bf) (w 0x25c01a495f92be 0x1a3434b8a96806b 0x259e225849492c7 0x2a344ec857b14c5))) (q (q (w 0x296c2be89ca92d7 0x15e42bf89d092df 0x1b0a4b5c96b12de 0x1b4c54a496f8e4e) (w 0x28524adc95b153a 0x19c454d49738ea2 0x25ee0c6814292ef 0x25fe55186d31535)) (q (w 0xf1c50b497792ee 0x172453e4b37876e 0xdc2b24cab9512 0x142c2174cd18076) (w 0x1a7c33e4cd38a1a 0x335e65f86c299ab 0x33661298cbf0d89 0x27e266dc2030d09))))) (q (q (q (q (w 0x2a1266eca9b0d22 0x86a66fca910b92 0x512670c317007e 0x1d3c5154ce3831a) (w 0x288c3698a2099cb 0xc0c18089c099cf 0x278418b89c499d3 0x1d3c45b4ce999d2)) (q (w 0x14543fb4ceb9142 0x94c37e4ced8a36 0xec41b7840099df 0x141c286849a99e3) (w 0x18cc31a801099e7 0x2a342e48a8099eb 0x33e61b4890299ef 0x33ee4ef82f913c1))) (q (q (w 0x33ec180830d13f5 0x279418689fe99f7 0xc4c18489de99fb 0x22644524cfd99fa) (w 0x1744222854099ff 0x99e36b82669a03 0x2ebe4098af7175d 0x44006800f10b5)) (q (w 0x147423f49a39346 0x34160948ad49a07 0xdac151823904cd 0x1f3c403426783ae) (w 0xf243fb47cf818a 0xa7c3914d078796 0x342628285328e47 0x342e15383050801)))) (q (q (q (w 0xb22686cb6b0a81 0xdc61b88d0f83aa 0xc94688c0ed05d1 0x345615384009a27) (w 0x2bba28bc5170c85 0xda41654d17839a 0x3b42b14d198162 0x20e268ec5871a37)) (q (w 0x3044e04d1f81da 0x348e2b88bca9a43 0x349628e857b0c85 0x2c12693cc2513ad) (w 0x174428b4d298d26 0x30458e8d229a57 0x110c44c85409a5b 0x34c62218a969a5f))) (q (q (w 0x17462ea85d10fd5 0x19e2699c1d9152d 0x146c38e4d3583b2 0xfc2404d378dbe) (w 0x4400680389a73 0x34f606182ca9a77 0x6742014d3f86e6 0x9243624d4186d2)) (q (w 0x35165a582ca9a87 0x292a6a3c0c1199e 0x1c0c5274d49876e 0x1c0c5494d4b949a) (w 0x205c1204d4d952a 0x110c33c412d825a 0x263c6088982902f 0x10e621c85409823))))))) (q (q (q (q (q (q (w 0x1fa42e884450a91 0x16f26a7c7f51582 0x11b469d4d51823a 0x16445b44d53840a) (w 0x15a43148d3a96d3 0x2da26aacd53040a 0x22742a14b6981da 0x35660ec8a9a9aaf)) (q (w 0x356e52a83b11455 0x351a6aeccf91535 0x72412a4d4786d2 0x1fa42e884389abf) (w 0x1fd456087f90f9a 0x2e3c31f84808873 0x15c401f84431816 0x1f7442588810182))) (q (q (w 0x38a31fc84d1022 0x1a7c5a840a5814a 0x358605f8102971f 0x358e50587031419) (w 0xb3a6b2c0bb0a85 0x3b408b4d678186 0x35ae15d873c9ad3 0x145a6b6cabb0edd)) (q (w 0x3c45045178bae 0x177c3e988a69adf 0x229e2e98cb48bbf 0x34008800f110d) (w 0x6942014cb59316 0x136c2994d7186de 0x35d639986c31ae7 0xd42391c70b0e45)))) (q (q (q (w 0x97e1bb876f04be 0xb325eec37317b9 0x340c4ac4d77839e 0x219a019c033005a) (w 0x2ac06a4d039032 0x127c36140d582be 0x85c0ec89689af3 0x1a126bdc02d0062)) (q (w 0x133c3224d7d840e 0x1fbc40f4d7f8c92 0x6342e0481f834e 0x360e34489ee9b03) (w 0x16aa6c2c03f08f9 0xda46674d87824a 0x361a6c5c3b71b13 0x36042dd4d878b96))) (q (q (w 0x10a424184509b03 0x363e28285369b1b 0xedc685c3691a15 0x22b640988ac9b23) (w 0x2d426c9c58f1591 0xc1c6a34d958d46 0x33b604a8cec9b2f 0x36666228c390c85)) (q (w 0x31126cdc30b1775 0x21d42234d9d96be 0x55c32244478fda 0x135438e48758346) (w 0x1f9c3f64d9f8a36 0x368661c86468fcf 0x368e21584dd08a1 0x369618881a5080d))))) (q (q (q (q (w 0xdde1bb86e50edd 0x22c464585170fd1 0x1b962c48ac88a2f 0x2b26186830514a1) (w 0x19c2645c6b10cf9 0xdcc6b34da78d9e 0x36a602b88929acf 0xa0c1564dab8a3e)) (q (w 0x199a6d6c21b042e 0x307a6d7c099013a 0x19a260fc1b50b1a 0x36bc04c809d1836) (w 0x36be30086729837 0x26404e85fd0cc9 0x188c30f8d3a9b63 0x36d61858c269b67))) (q (q (w 0x1a34626c1d91899 0x2eee1838bba9b6f 0x23fa6dcc2a10801 0x204c2d44805900a) (w 0x1b7454b4dbb91e6 0x36fe36e871c9b7b 0x19a26e0c74114d9 0x110c54c4dc38a5e)) (q (w 0x2dfe2958b7e9b8b 0xda6e3c1b50235 0x2b526e4c00f0022 0x21241644dcb886e) (w 0xb2a6e6c37f060e 0xcac1184dcf8166 0x62407b4dd18402 0x37563d58cb29ba7)))) (q (q (q (w 0x355a6ebc6330f2d 0x1dba6ecc3750b9a 0x1bd26edc3850dd2 0x137c03546f583a6) (w 0x37762de85c302de 0x269c007800d1145 0x37861f3835c9bbf 0xe0c1c084cf1b55)) (q (w 0x1022267c76f0eda 0x235a6d5c383033e 0x37966468de39686 0x379e34687030ce2) (w 0xd926f4c1d91b5d 0x15126f5c35f04da 0x171c691489d913a 0xe941d3806a9bdb))) (q (q (w 0x37be0ed8672874f 0x4446f8c1870375 0x37d60c583f09be7 0x2b526fbc50b0b81) (w 0x247a6fcc445087a 0x1aac354886f1842 0x37ee0058009000e 0xdfc3258c390eed)) (q (w 0x2dac3224dfd834a 0x2f2e0d28bcb1bff 0x18c24c8d8f0939 0x24f26c7c02b004a) (w 0x110c5dc4e018ea2 0x23de15388f69773 0x1dba6fdcdfb1255 0x25141654e0391f2)))))) (q (q (q (q (q (w 0x38161bf8c20928b 0x185c2de8dd3168d 0x163c23284989c0f 0x9c0128d689c13) (w 0x38366f4886e9c17 0x1b7456588f90d4a 0x1ee43da891d0032 0x1a1c0058009000e)) (q (w 0x3846351888a9c1f 0x8c411a82910585 0x384e03080250052 0x18fe0ec863f0599) (w 0x6ea70ac7511231 0x9408d811701d6 0xafa70bc05f004e 0x246270cc67f0522))) (q (q (w 0x1d344504e1b8e9e 0x387e1ee87909c3b 0x1b12710c74d1279 0x12f40454e2384a2) (w 0x389e3a788a09c4b 0x1002714c79d0f1d 0x35020a8c40702a2 0x18143cb4d41876a)) (q (w 0x16ec4a64e2b9866 0x2c00480070b8a 0x38be1c5835c9c5b 0x3762718c39106b9) (w 0x1e947134dd98182 0x24003800b0f1e 0x1e943c84e339232 0x38de128808a9c6b)))) (q (q (q (w 0x2c48c8e351c4d 0x22a71cc0070012 0x38e41ef83e10c66 0x167c6e34e339c66) (w 0x9c0128dc69c73 0x38ee2ed876c9b8f 0x2de26e3c33d1b8d 0x1f4c42e4b798f62)) (q (w 0x14c42c4849c90bb 0x95a71ec02b004a 0x4aa71fc35d052a 0x1424342412b8146) (w 0x390e38687f49c83 0x2bf2722c2090d09 0x7646944e478e06 0x1edc35487669c93))) (q (q (w 0x371e2cf8dc69c97 0x18fa726c1d917ed 0x38cc700463f8182 0x15d462a4e339232) (w 0x1dde36e877698ab 0x1ddc49986a91c79 0x240038c551116 0x1f7447c892b0016)) (q (w 0x304165884d1092 0x22ac1bf891905e6 0x1c004800b0e7e 0x216a3bbce33123a) (w 0x1cfc45585cd1c0e 0x1d0449087770b8a 0x2c00480070b16 0x15c46ab477781f2))))) (q (q (q (q (w 0xdfc703c0c10ba6 0x39463a088dc9c9f 0x249c39f88ab1c9e 0x2c00480070eee) (w 0x2464719891d05e6 0x394e0df8ad48eef 0x155a72ac2311225 0x395e01580270b02)) (q (w 0x2400387771c4d 0x155a3bbc9190016 0x1f8272cc02b004e 0x34f23f0c2f30762) (w 0x95c1b14d3d86fa 0x39761bf84009cb7 0x397e12883e906c9 0x39864338b2f177d))) (q (q (w 0x24da731c3af0f2d 0x188448c874f187a 0xb7270ace15127a 0x21443ef82c917e6) (w 0xbcc47c88ff1092 0x248443785d3177e 0x240038741067e 0x1ddc48789190016)) (q (w 0x24741bf8e15124e 0x44c06f8e271c66 0x2c00480071c2e 0x243c48c8027004a) (w 0x39967198e150eee 0x389a405c7eb1015 0x398c7328e278b26 0x2c00480071156)))) (q (q (q (w 0x6ec3bb890f1232 0x39967198e1500be 0x399e3a78c1d126d 0x24623f3c7e70081) (w 0xd92732ce651cce 0x17fc2ab4e6784a2 0x9c03185870e8a 0x21ba2ffc05f0056)) (q (w 0x24ac19f837f1886 0x164c39f8e171156 0x24842e38e1b126e 0x246448e82f30bfe) (w 0x24315885b124e 0x385473280070016 0x17fe3bb890f1c66 0x3802621c6a10cfd))) (q (q (w 0x158a2ffc9190bfe 0x161c0898e019be2 0x385e02f8027004a 0x17c7198e151c01) (w 0x3ac01280270226 0x389c2ff8777121e 0x24640058009000e 0x31122ffc777121e)) (q (w 0x98420047778ba6 0x343e1bd8d0e9c03 0x1dc270ac5cd0a85 0x1d0c49b4e1b8b9a) (w 0x17fc48a89190e9e 0x24662e987708bff 0x148a713c6dd1789 0x1ea470f4e3389e6))))))))) (q (q (q (q (q (q (q (q (w 0xda45f98aee9c3f 0xd1a5f9c3e71236 0x17fc17382ef01da 0x39941d78bf29ccb) (w 0x21bc3a985ff03de 0x24740058009000e 0x23b43ef88e31692 0x6d42094bf3858a)) (q (w 0x2cbc4334e65864a 0x1004735c76f1cd3 0x41c2c581b89cdb 0x69406080fc9cdf) (w 0xfb41f7808a9ce3 0x2ba61f78ae89ce7 0x19fc1038b9b0116 0x16345a34e758bfe))) (q (q (w 0x3b45ad4e7781da 0xb0a73dc3251cf3 0xb942b44e7d8526 0x1e5a740c6851cff) (w 0x1e5a741c6850abe 0x39f41154e858c5e 0x3882743c201191e 0x3a2e2ff8e8987ba)) (q (w 0x323a48cc3671231 0x1d3449e8e8d87ba 0x3a464898e8f8bfe 0x243a71bce851c6d) (w 0xba4437831701da 0x2c0048007191e 0x2342749c5ff05e2 0x2400383131d12)))) (q (q (q (w 0x3a5674985ff0016 0xa4c3508e8f0585 0x244c100822b0462 0x940148e931d2a) (w 0x3a3e17885ff00c2 0xa46e8c6a51ba1 0x1502749c5ff004a 0x38d274ac4430ba6)) (q (w 0x3a4c4894e9787ba 0x17fc2c98e0a9d33 0x3a3c49b82f11d37 0x21cc1858e989d3b) (w 0x24dc3a188871d3a 0x2c00480071d1e 0x161c70585fe9d1f 0x24f42e28b389d3b))) (q (q (w 0xd241db88310286 0x2efa59cc05f000e 0x22c25e86291c5a 0x2ce4432835d04a2) (w 0x1f7c5f48ccf111a 0x1c47188ed165e 0x249c495800b0012 0x323c4894b3986fe)) (q (w 0x24ac2ff87570d22 0x25345df4e2d9d1e 0x17c3b483ad1672 0x2c443891d00c2) (w 0x238c5978009000e 0x2ce63a288aa929b 0x3d44398e2d129a 0x2c00487491d3a))))) (q (q (q (q (w 0x39524a6c5ff000e 0x2cf43ab86870d22 0x22ac1bf8ccf10d2 0x25341d782e50e8a) (w 0x24ac2ff80250052 0x1d24443891d1d1e 0x1c0048e9d10e6 0x244a4a6c9270016)) (q (w 0x2cf43ab86910402 0x22ac1bf8ccf10d2 0xba417583af0e8a 0x221c747892b0bfe) (w 0x24003800b0e92 0x21cc48e8927129a 0x1c00488a11d3a 0x39d449e494d8016))) (q (q (w 0x1d5c3a686871cab 0x22ac5df88f9167a 0x253472b85c50bea 0x221c48e8e8f1142) (w 0x24003800b0e92 0x395e1f38790929b 0x21ca4a6c7411299 0x24747478e9b1c9e)) (q (w 0x1d0c443894d1242 0x39d600480070016 0x39d474fc73f1155 0x39d600480070016) (w 0x17fa750ce4f1d3d 0x3a4c7064ea39cae 0x1c36e8acd11f2 0x3836495800b0012)))) (q (q (q (w 0x1a1c7068dfb1265 0x1d0c443837f0ece 0x162c00480070016 0x25344908e75124e) (w 0x21ba6fdce8f123a 0x647098e0d0d1a 0x24ac6fd87b51c1e 0x2c3a18887123a)) (q (w 0x39d44938009000e 0x2c00480071d3e 0x940148e869bf7 0x383e38a85ff00c2) (w 0x7bc17383e71c41 0xa9c67c821310ca 0x17fc707886f03b2 0x238c5a4892b123a))) (q (q (w 0x1a1c3ab88e90fb6 0x240038dfb1142 0x24aa707ce8f0016 0x1a7c4454e7591c2) (w 0x2c00480071cea 0x1a844894e878d0e 0x248470789331d0e 0x1d5c4718b43129a)) (q (w 0x1c6fd88a10d0e 0x383e747800b0012 0x24f4606c6211819 0x174c743c9270e9a) (w 0x1dbc36e89330ee2 0x1a1c3ab88e3165e 0x2534490892b1d1e 0xb5c1b387471156)))))) (q (q (q (q (q (w 0xa40138e0f122a 0x240038dfb1142 0x1e9c7514e0f8016 0x3a8e074808a9d3f) (w 0x238c2e98b2f1831 0xf9c74f8e2d124e 0x22844a689210bfe 0x2400588ab1bf6)) (q (w 0x1b4c4974c19800e 0x228460c8e20925f 0x2c00480071bf6 0x3a7e0d280fc9833) (w 0x37c0768e7110e5 0x17fc0058009000e 0x2c6fd8e1c9ce3 0x1e42752c009000e))) (q (q (w 0x24f41f38ea78f36 0x30662ff8c191d4a 0x39d448982010461 0x1a3c3ab88e31686) (w 0x24ac2ff80250052 0x22844a689211d1e 0x2c00480071bf6 0xf8c0454e759c1e)) (q (w 0x39c2754c5ff07ca 0x38b417488eb1022 0x248448e8e8f0bfe 0x1c6fd88a1129a) (w 0x125a738c00b0012 0x3aa4755c52908c2 0x222c71e89271ce2 0x306416b88871cea)))) (q (q (q (w 0x2c00480070052 0x383c0158027004a 0xac0128eaa9833 0x1d1c1d44e719c1e) (w 0x17c013802905ae 0x39cc2ff4ea980c2 0x2c6fd88a11c42 0x243a739c009000e)) (q (w 0x244c06081fd1d46 0x238c5a48cf90596 0x39cc71682e905ce 0x17fc73a888b1ce2) (w 0x24ac4a689211d1e 0x221c1b48dfb1142 0x24003800b1d52 0x246e60c891b123a))) (q (q (w 0x21cc6d285071cc5 0x16242c889270a6e 0x18c23284970932 0x64153802b004a) (w 0x24f40058009000e 0x1d5c47687df1d4a 0x21bc747892b0d12 0x383c48d80191c26)) (q (w 0x240038dfb1142 0x22aa031c91d0016 0x39d448a87471c4e 0x238c5a18063123e) (w 0x246c00c86890eae 0x25344908dfb1142 0x24ac0058009000e 0x238444340639d1e))))) (q (q (q (q (w 0x1c36e88ab0e8e 0x2f14495800b0012 0x1a3c3ab88e31686 0x221a470ce8f1256) (w 0x238446e8749185a 0x3a3c3ab88e31686 0x1c495868f0032 0x19d248dc00b0012)) (q (w 0x1b7459c494d886e 0x6447088dd1236 0x24ac0058009000e 0x246e60a892a91c3) (w 0xfc48785871c15 0x17fc33f81ef042e 0x110c46e868f123e 0x2c004892b123e))) (q (q (w 0x246c49581d9000e 0x23a43ed88e31686 0x3a3c495868f0eae 0x24647434c15923e) (w 0xb5c3a488ab1242 0x238460a89150e8e 0x2c00480070052 0x1d5c4718b2f004e)) (q (w 0x3a3c495891f0d1e 0x39ba470c0631d22 0x17c3b3841b0306 0x226c572891a982b) (w 0x1a4c2e98c6c9237 0x221c749886f03b2 0x2c39f88ab0e86 0x306622180070012)))) (q (q (q (w 0x37ee49587411242 0x21cc060891b0a89 0x110c6fd89271b8e 0x21bc34987411242) (w 0x24dc3a188871d26 0x2c004800711c2 0x238648f80631256 0x24844958e491d31)) (q (w 0x243a188870e82 0x30458f800b000e 0x21cc3a089210886 0x1d0c443891f1b8e) (w 0x24ac00480070016 0x249c60c892a9237 0x24003891b1ca2 0x246e48f80630016))) (q (q (w 0x22340a285b70d85 0xd9c36686d306be 0x24ac02f87710eda 0x1d144558e590b8a) (w 0x3d400380090016 0x311443283d116b6 0x39642e287451156 0x2c3a488870bfe)) (q (w 0x1ef260cc009000e 0x371e20b84130e5e 0xba42ad87971c41 0x1c00488a10bfe) (w 0x17fc7448c190016 0x1d5c4718b2f00c6 0x24003891b1142 0x3a3c47086870016))))))) (q (q (q (q (q (q (w 0x228474580629833 0x37ee0058009000e 0x168c3a68dd51279 0x17fc6fd82e901da) (w 0x1c48d88a100c6 0x37ee60c800b0012 0x383e2ff83dd1ba9 0x315416b80c1110d)) (q (w 0x1c01485d31232 0x24ac013800b0012 0x1e42014cb2f162e 0xa445589198f3e) (w 0x17fc1ee8e0f124e 0x2c003800910e6 0x17fc6fd8e0b1c42 0x22843ab88e300c6))) (q (q (w 0x2c00480071236 0x248474788e10d0e 0x2462014c91f1832 0x3872470c5ff07ba) (w 0x22ac470893d0e7e 0x18c0058009000e 0x38742c78e4a91c3 0x18c0058009000e)) (q (w 0x163c6c749198052 0x81c1608c150f72 0x21941e88b5b05ce 0x1d0c35188871292) (w 0x246400c874d126e 0x2c004800710de 0x18c74785ff00c2 0xa6470892b0052)))) (q (q (q (w 0x1c0148e931c39 0x22a014c00b0012 0x81c3cb81911bae 0x24f41ee82e905ce) (w 0xa603185ff0052 0x18e1c380bd05a1 0x2372045c6590b79 0x1c2e988e18e92)) (q (w 0x84a48cc00b0012 0xf3a48dc2a303ae 0x23e45df486190c2 0x2efc6e688f8982b) (w 0x363e31685629833 0x37ee1bd81db05a1 0x12640d28589124d 0x1a9c02284650206))) (q (q (w 0x110c3f5888b0fca 0x2d2469e87ff088a 0x2c004801b000e 0x24ac485802b004a) (w 0x222a022c9130182 0x1d5c343868f1612 0x22841008e8f1256 0x1c2ff80290656)) (q (w 0x1123ffc00b0012 0x1ffc47188eb1022 0x3822022ce8f1226 0x244e351802b004a) (w 0x84c69ec1ef0cfd 0x76474782a70d1a 0x3a844934e099256 0x127470489330a62))))) (q (q (q (q (w 0x2c8c416802b004a 0x24221888b0d46 0x82c1a3800b000e 0xff401482c501f2) (w 0x24ac747804503b2 0x82c1a387630182 0xff401482c501f2 0x2c7c7244763808a)) (q (w 0x1d8c2a24b1f8886 0x1140ec8b1d0182 0x116060892b1d1e 0x12742988e090031) (w 0x249c445859b0d46 0xd1c15188ef163e 0x219c47187ff10de 0x37ec4258b490fb6))) (q (q (w 0x1c1fe804506f6 0xac012800b0012 0xb1407c80291d1e 0x2e9a022c0c11256) (w 0x1d8e3ab88e31692 0xc8c450886f0d22 0x1c02288d1064e 0x3a3c2ff800b0012)) (q (w 0x3892022c92b0052 0x127c2d7885b027e 0xd7408e82510d86 0x1dac369888d06be) (w 0x241c43283670d9a 0x1c00580091256 0x241c43283d10ce6 0x20845a48b4303b2)))) (q (q (q (w 0x21bc348875711c6 0xc9c450892b0646 0x2400380290bfe 0x234459c8e8f0016) (w 0x23740058009000e 0x2c0048007008a 0x1d5c4718b490592 0x2284437869103b2)) (q (w 0x3a3c46883270646 0x2449585ff0052 0xd1a3ffc0070016 0x1a845ac485b8e82) (w 0x1b74499885b111b 0x1d5a42dc92b0bfe 0x1a346f44b1d8d12 0x2c7449b8e9310de))) (q (q (w 0x24ac0058009000e 0x3952591cb3d1d1e 0x22841a386a10e9a 0x1c59189330e82) (w 0xff442d800b0012 0x2b2a591c029058a 0xa442d8b2311f2 0x1ffc59c83fd058a)) (q (w 0x2402288dd01f2 0x2452022c0070016 0x1dba3ffc0450e8e 0x22ac42dc6e90702) (w 0x2cbc18d891d0ffe 0x21bc348875711c6 0xc84450892b063a 0xa42ff8045122a)))))) (q (q (q (q (q (w 0x3a3c0058009000e 0x222c0f78b7c9647 0x240038ce10426 0x2ce649586910016) (w 0x249c0d289190c95 0x1a7c39b85110a62 0x23ac45a831b123a 0xc7443786910eae)) (q (w 0x245419088a11256 0x1c01485ff008a 0x3386747800b0012 0x338448f844311c1) (w 0x24cc59c829d0cea 0x2d0c3b786cd0dba 0x238c59788e90fb6 0xc7443786910eae))) (q (q (w 0x3a3c19088a11256 0xa42ff8045122a 0x2c00480071156 0x1143a489149673) (w 0x17746d485229bf7 0x242c00d87711232 0x1a443ab88e3165e 0xc84450831d10de)) (q (w 0xa42ff8045122a 0x3a3c0058009000e 0x36a649586e71646 0x13cc6d48dfb11b9) (w 0x22043378d3908fa 0xa9c59c820f11d2 0xc7443786910eae 0x3a3c19088a11256)))) (q (q (q (w 0x11448a831b123a 0x1c45580290bfe 0x222a107c00b0012 0x1dbc366820f19c2) (w 0x2cbc14e82a71266 0x21bc348875711c6 0xc84450892b063a 0x245418d891d1d1e)) (q (w 0x22ac01485ff008a 0x83e0058009000e 0x24cc34f8e1919c1 0x24ac03086cd0dba) (w 0x11448a831d0636 0x11f2279c5ff0052 0x338601f8d391c66 0x1fac48f8da99122))) (q (q (w 0x1b74373866f09e6 0x83c6d588ef0ede 0x2474485801b1672 0x22044718b2f0636) (w 0x1d5c47687df11d2 0x24ac18e886f0d22 0x11448a83211142 0x2c8c74780290bfe)) (q (w 0x1c004800b1156 0x302c279888a841f 0x1d5c4718b170ed6 0x24ac18e886f0d22) (w 0x17fc74783211142 0x2400588ab0052 0x83c3a48921000e 0x2f12279c045122a))))) (q (q (q (q (w 0x1a443ab88e31686 0x2284495831d10de 0xa42ff8e8f0642 0x248400380090016) (w 0x13cc02289150e92 0x133c27b8c8c8ed7 0x24ac485801b0a4a 0x1a4455e8756899f)) (q (w 0x2284495831d10de 0xa42ff8e8f0642 0x1c004800b1156 0x14962798045122a) (w 0x317c499869f1c79 0x249c3f58891099e 0x222c29289190bb6 0x1d2449084f30ed6))) (q (q (w 0x6c455820f0706 0x2cbc18d891d1216 0x1d5c47488db11c6 0x24ac18e886f0d22) (w 0x11448a83211142 0x2400380290bfe 0x1ffc5918e8f0016 0xa9c5f982128037)) (q (w 0x1a443ab88e90fb6 0x247419688a11d1e 0xca443781d9064a 0x6c487831f110e) (w 0x2449585ff0052 0x38da022c0070016 0x1dba107c5ff07ce 0x338c0c6820f125e)))) (q (q (q (w 0xeb41bf8de116ae 0x1e443cb879b1156 0x17c1f380451266 0x2bbc4328b2f00c2) (w 0x1a443ab88e31692 0x247419688a11d1e 0xca443781d9064a 0x6c487831f110e)) (q (w 0x2449585ff0052 0x228471080070016 0xa400d890f065a 0x17fc0058009000e) (w 0xa63a089368037 0x385a022cd9d160d 0x243c74e80ed064a 0x249c3a088a10afa))) (q (q (w 0x17fc0058009000e 0x21cc2bf891e80bf 0x24f43108d1d17ea 0x237402f85ff0e9a) (w 0x1c004800b0036 0x2400388dd0052 0x244c44540298016 0x1c19688730aea)) (q (w 0x6c2ff800b0012 0x1a34706405f8052 0x1ee43da891d0032 0x24ac0058009000e) (w 0x15d4705890e8033 0x1d9c708856b0bfe 0x17c39f88ab0032 0x15ac0058009000e)))))))) (q (q (q (q (q (q (q (w 0x3a6a00cc0290036 0x17fc2b8890f065a 0x249c00c8e9880bf 0x66014801b00be) (w 0x11942b386550929 0x243c49380ed0226 0x15cc2bb856f1116 0x1c01480191142)) (q (w 0x9c012800b0012 0x6c2b585ff0056 0x15dc6b4890e8033 0x1d0c3a488a11242) (w 0x940058009000e 0x6c2b585ff004e 0x2382012c019122a 0xc7c45088730aee))) (q (q (w 0x6448a80250642 0x2c00480070036 0x1aac3b340078bfe 0x2e0608b1e8013) (w 0x323a00cc1d30599 0x2b5200dc32307a2 0x1bd2012c1d703a2 0x223a013c445087a)) (q (w 0x24e2014c8a10e9a 0x5a40dc402b800e 0x186135825480bf 0x44a107c1610285) (w 0x58c1b043218b32 0x1c56e44cf82de 0x149600386f289e7 0x1aa2ffc00715b5)))) (q (q (q (w 0x1c56f406b800e 0xe8600383a08de7 0x32fa37ac0071681 0x1c37e476b800e) (w 0x1ffe0038c888dfb 0x334201dc0070075 0x1c01c48e1800e 0x20e00380828073)) (q (w 0x1fa01bc007006d 0x1c66b407f800e 0x206003808091df 0x3362485c00719dd) (w 0x1c6aa490f800e 0x24560038d3a9227 0x372248cc0071aa5 0x1c6d9491d800e))) (q (q (w 0xe9e00383a6923f 0x1fda003c0071bb9 0x1d1c4c54921854a 0x2c7447687df1b12) (w 0x1912493c57d062a 0x21ca495c1a30baa 0x260c0078011001a 0x24ce5b58542925f)) (q (w 0x1baa49bcdf70b79 0xea375c057119a 0x19f433f845f040a 0x8433c48cd8d3e) (w 0x1eec33446798046 0x4445b49398a62 0x22de4c7800f001a 0x1e7c49ec3df0f21))))) (q (q (q (q (w 0x18d41f08792957b 0x2d4c55e88b715b7 0x1b9c5f84add8f3e 0x2c7e0ff867e95bf) (w 0x165432f4b238d42 0x180433a4b398a62 0x2dae0ae81429683 0x2fce275816f00d5)) (q (w 0x1b225d9c6cf1765 0x22da644c3630b72 0x16e425e835f0326 0x322664482510d86) (w 0x12f409f8e23116d 0x322664485bb0b7a 0x2b6613c8ad90df9 0x1aa469c7d511a5))) (q (q (w 0x35a65fc393072a 0x1b3c35d4cd1802a 0x33661cb835c99af 0x1a4c0ec8bab19f1) (w 0x338e15e87349757 0x5740f3821d0825 0xb9c1ae835f0392 0x1941e8831b05ae)) (q (w 0x33bc0af8ace99df 0x74c56a4acf87a2 0x32d41bf894495ab 0x46408983330162) (w 0x25c03d807900fa 0xca41194cef8132 0x34ee04d80970402 0x354e20d83d70755)))) (q (q (q (w 0x306a6aac6211b61 0x2645ea4c1b8b16 0x1b3439c4bd58136 0x19c26b4c09d0136) (w 0x1474221871d1bc6 0x36ae5978c529b3b 0x2eca6d8c1410b81 0x174c6294bb38d16)) (q (w 0x372673484029b67 0x2eda6eec5cd0ed9 0x22442904bb78dba 0x3786373876c8a43) (w 0xd8a6fbc6d30ce5 0x6642014dfb8282 0x382e0cd86449c13 0x261a706c79d1791))) (q (q (w 0x88c3584e0f96b2 0x2f22111c6850cfa 0x384e6118e119aaa 0x26da70bc4bf0b75) (w 0x383670987ad1c1a 0x384e27a84ff0e39 0x1dba70cc3810801 0x389c4d94e1d86de)) (q (w 0x2f2470689bb0f4e 0x1a3c3ab88e31686 0x26433085891336 0x15dc70885fd013a) (w 0x38443108bc89c23 0x2f243d58d549c23 0x26ac7088315132e 0x15d462d4bc99306)))))) (q (q (q (q (q (w 0x1ed44d98c291336 0x26ac70689bb1836 0x198430b89a30b9a 0x17f45e489b70b16) (w 0x26403d807900fa 0x260c70689bb013a 0x27404d8c2a9793 0x30ae36686c29837)) (q (w 0x2642fe86210cc1 0x35562c685fd813a 0x2f22490c2a11241 0x2a406d4d559aaa) (w 0x25c02c811b0232 0x1d4460840a98132 0x35544df8bc901f2 0x2f266aa89bf17fe))) (q (q (w 0x17f22eec5dd0ee1 0x26fc5e4899f0b02 0x2f2461f899e8bfb 0x1f2c15545fd8bfa) (w 0x215c0a082548f97 0x50a42bc07b00b6 0x16442b801304a6 0x1a74634485780f2)) (q (w 0x393a5e4c6dd1366 0x7b40e54c11860e 0x35563a1898a987f 0x383634386911c1d) (w 0x267c4c18d1f1335 0x269c2b7857d0af2 0x19bc5fc4d1f8bfa 0x21fc46d821b1a72)))) (q (q (q (w 0x192445888b3105e 0xc440d282a70a3a 0x269a459c693007e 0x226461a85fd18f6) (w 0x2f242e9876d11f2 0x17f44d3873f1376 0x2ffe5ff8c35982e 0x30a63a78c29136d)) (q (w 0xc0c4c58743136d 0x15f458e4e0f85ee 0x388623286849c23 0x3a344cb4e2583de) (w 0xbc418b8315130e 0x38b63a389ba9c4f 0x384447687df1ae2 0xf744d98993132e))) (q (q (w 0xb9c35083af07ce 0x26c04b831d0466 0x389c2fe89a703de 0x264a719cbff137e) (w 0x269c1d783e71b12 0x1d144dd4e378bfa 0x269c0d2840306fe 0x76c33a4e3d8bfa)) (q (w 0x19246bf84750fda 0x17f44d3808d1212 0x367c3f54e4f8d1e 0x10245ef84790556) (w 0x2bbc27f84fb09ea 0x5fc1e7807706d2 0x20a441f885f1c9e 0x7d4413882b104a))))) (q (q (q (q (w 0x3044cf8e3d051a 0x37c07e810117c6 0x22d43ef8e3705de 0x2d2446d88811022) (w 0x23a447588ed1686 0x24240d28c6311c6 0x15ec0f7893f011a 0x1a3c16c85fd134e)) (q (w 0x26fc7138e251336 0x261c7198cb517fe 0x3f603e807b00f2 0x3f44cb83dd1739) (w 0x261c0f78bff137e 0x264c1b78e2c81fb 0xebc1f383470806 0x40406f82ef05d6))) (q (q (w 0x23ac47688110fbe 0x3e41fe81a518c6 0x17f44d3857b03de 0x26fc713868f0ea6) (w 0x3f401f820b17fe 0x267a0face251336 0x241c31f89bb0e8a 0x19fa146c5fd134e)) (q (w 0x2f543d484f58d62 0x1e4227dcbff137e 0xa344c984fb081e 0x266c34787531692) (w 0x32d41058e271c4a 0x26fc1ee82e70636 0x7d44cb81ef17fe 0x3f403e807b00f2)))) (q (q (q (w 0x17f44d3857b1636 0x38944cd8e270d1e 0x317a07ecbff137e 0x307446c89bb0dba) (w 0x22cc23f860510fe 0x116434e89b30a3a 0x15ec0f786850cfe 0x311c4cb85fd134e)) (q (w 0xfc3498bff137e 0x3f44db8b97130e 0x26ea07ece251336 0x2ff44db41f58e7e) (w 0x2cf423f8e11007e 0x263c707857b10fe 0x1a1422c867f01fa 0x38944cd851d03de))) (q (q (w 0x305a146c5fd134e 0x1474392820d102e 0x261c2fe89a71336 0x8360f7867f0d4a) (w 0x8340facbc903e9 0xfc23f887d1686 0x19fc2bd86a5130e 0x14740f7868508b2)) (q (w 0x17f44d38e251336 0x8364d9828d11b2 0x19ca146c8d30e25 0x83462441bf837e) (w 0x3122106c0fd131e 0x7bc33f820d0d3a 0x19fa07ec0fd131e 0x7bc07e820d8d0e))))))) (q (q (q (q (q (q (w 0x103e3d08c1a81fb 0x1a3c34589b71366 0x262a27dcbff137e 0x2c2a27fc1d90e92) (w 0x13fc4cf471395ca 0x26dc27d8673178a 0x261c39c86cd081e 0x2ffc4df873b0d42)) (q (w 0xc5c389809b013a 0x26c39d86a1130e 0x17f44d3857b013a 0x26fc20789b709f6) (w 0x15ec74a44ff97fe 0x31a412c5fd134e 0x267a414c7d3100e 0x262c412885f8e92))) (q (q (w 0x3f401f821703b2 0x238c58b879b1376 0xc5463188e90fb6 0x103c4db87a9132e) (w 0x13ec27f8bff137e 0x13fe5ac888481fb 0x26dc07e89870d42 0x3f65ff89bf081e)) (q (w 0x11fc01f84ff130d 0x23a4440867d08b2 0x13ec2bd8bd318c6 0x26cc2fe89a70a3a) (w 0x2f3c4c744ff81fa 0x1ac45ff89bf0e9e 0x1d4c23780fd09fe 0x2096302878e89ff)))) (q (q (q (w 0x318c47588b50c92 0x265c3e181a5062a 0x15ec5ff89bf09fe 0x26cc3a9851d09f6) (w 0x13fe2fe89a701fa 0xebc1f389271325 0x2ffc4df84ff0f2e 0x23ac45a86490c0a)) (q (w 0x15ec27d831518c6 0x3f44d9851d034a 0x22ce44285fd134e 0x26fc469c79f1725) (w 0x234c4cb492797fe 0x2ffc4df84ff1166 0x1b12459cc2309ff 0x174c5db48d39abe))) (q (q (w 0x26ec60b893f8886 0x26cc27f89b71166 0x17f44d384fb01fa 0x13ee614898e81fb) (w 0x160c4b344ff972e 0x22ce04e809708be 0x8243b7836716ad 0x215c6af81c9165e)) (q (w 0x1b7426086c511c6 0x26cc492870117ae 0x335434284950d4e 0x16c03e805d0cfa) (w 0x26fc04e809700f6 0x22cc3a289bb17fe 0x17607e899b08ca 0x238c0ec8b430ce9))))) (q (q (q (q (w 0x38341008bd1130e 0x15f407e899b1c42 0x10c427d85fd134e 0x1f43a48cb500ba) (w 0x3f44cd807b00f2 0x266a02ec741136e 0x1cda27dc0fd09f6 0x19cc4d986cd0d3e)) (q (w 0x76404e809b189a 0x1a443a48cb50e26 0x38847138201130e 0x15f402e89af09f6) (w 0x1e403e8741136e 0x26fc2fe89a700f6 0x17607e899b17fe 0x38444718b49184d))) (q (q (w 0x1a7c4c389b303b2 0x266c1878b510d4e 0x267c2fe89a701fa 0x1a345d644fb80ba) (w 0x26cc0fa805d133e 0x26fc27d89b7081e 0x13fc4c341f597fe 0x266c27d89b703ea)) (q (w 0x103e6aa81f581fa 0x13ee07e8b511335 0x174c27fc6dd0ed9 0x238c597805d133e) (w 0xc5c34f89b31c22 0x266c27d86a7130e 0x269c20789b701fa 0x7d44c58e2d0bfa)))) (q (q (q (w 0x27404d873a80bb 0x3f61eb8790813b 0x100c20482850555 0x1b746b489b283eb) (w 0x27604e89b2850b 0x15e44238b93132d 0x302445d869f1336 0x2ffc4df85fd134e)) (q (w 0x1f942e885408557 0x1b8458281d90082 0x2c5c4408481178a 0x2f4447188e91686) (w 0x1d1c4cf8cb50886 0x1e4484807d0e8a 0x147402e808d00f6 0x269c2bc82ab1366))) (q (q (w 0x267a020c9b70bfa 0x15ac2b78cc701a6 0xccc2fe89a70132 0x25c2c8811a811b) (w 0x103e02e89830132 0x260c054810516d9 0x7e417340a980ba 0x22143a280a8820b)) (q (w 0x2212054c747081e 0x1744c180a90652 0x263c72b89928153 0x2d244cb874f19f2) (w 0x2f042b78b1d11c6 0x17f44d38bff137e 0x1e465a82ab1366 0x267c493807d00f6)))))) (q (q (q (w 0x1d1c05489870e8a 0x1064db80411336 0x16c02c8d530839 0x2212054c09b0132) (w 0x260c05482ab864a 0x2a65ff89bf00ba 0x103e1bf8de91c05 0x15ac3a788e519dd)) (q (w 0x261c02e89830eae 0x265c1bf88f5081e 0x1f465a8bc10152 0x2ffc4df807b00f2) (w 0x217a054c9bb050a 0x269c3b684fb8ba6 0x1c4e4718b2f0bfa 0x2344cd47e5850a))) (q (q (w 0x2362fe89a70af2 0x260c04687e50ead 0x3b4175408d80ba 0x1744c187e58402) (w 0x23417f8847931e 0x23602e89830666 0x13ee2fe84fb134d 0x17f44d3856f10bd)) (q (w 0xc4c389875690af 0xa144cb808d130e 0x231420d408d90ae 0x26ec054808d065e) (w 0x26fc04d80990082 0x26dc02e898317fe 0x83 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089733908562725355524),(3,8191340760960827867280),(4,9445854494552153850025),(5,30528623955072463600427033),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,11363649243757330849812),(13,106115422937257),(18,16783045073334918462869202503613857796),(19,16783227622452618341074143565794295812),(20,1144050657814397074),(21,13020446866),(25,99139296414993015154343943),(26,13423149193),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,1153057853780328549),(33,145140366901257),(34,4612100382032457539620),(36,92369178460297),(37,109961364504713),(38,116561655931074),(43,15089778950057228369924),(46,9731612697),(47,1008927823371681944),(48,837765199679496354),(49,93091900048575592447320089),(53,112161730035856),(59,14942214005766452543494),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,9482639885863357194394),(78,140753058799728),(82,1252030385236434967),(83,1878015339741216787),(98,10182981046451145187346),(99,10182981059645553156114),(106,98966449619093),(107,954848893111279762),(108,954862087250813074),(109,954862087519248530),(110,954862087519273109),(113,1252030385236402194),(123,819742003801809042),(126,140754602696891),(130,855785096552456355),(132,977382834300985491),(149,10404224882845128286229),(150,17614096474918247351157474233877225490),(168,11806208975238511067165),(173,129660688624812113319378964),(192,123156108107928),(211,10625612834976808796184),(212,10625756950164884652056),(219,864779649745649816),(220,1008894837821505688),(221,1008911880453079196),(223,13134568226422339723299),(225,1878024136908111907),(238,10773132750418941878306),(239,10773348923201055662114),(242,98967523492005),(243,94569275629730),(244,98967322140834),(245,98967590576290),(246,98967590600869),(249,1324083581899038754),(250,6491123774564741343056225133461536),(251,1324087980348203042),(260,819750800968704162),(262,1359977),(263,851282594758877330),(273,1117024662406611129),(303,14020939695025891532845),(307,128452316392185424108691497),(326,311994441502471184922318077958),(340,11215908654132681343016),(341,869296443176919161),(342,11216124835161333678124),(351,864788446912544936),(352,1080961229026328744),(353,1080969475564880044),(400,64382716206256697879199880),(440,11363460092572981370921),(443,1711436585461309485),(464,1139522868864327824),(465,8560118013149794607240),(467,1139522868595826832),(505,1144019871287689398),(506,104465886896278),(519,37782916828106973918961705),(531,1896056129751384131),(540,254427066361588396300845661517396213053130167845699588),(547,29961943340161403395828418473295736410162019237892),(552,112163609419970),(553,1080987069898670280),(554,116561924366530),(555,116561924391109),(557,179225227747394),(558,179225630400578),(580,1117024663547216038),(615,995399983804268701),(620,128452353245149422426865732),(627,1153054011328929968),(633,9335119983614021296272),(634,1117024662406365350),(637,99515534123101),(639,1711436585461653596),(640,130568047225458517709766726),(651,69792339663148629916429328440216387588),(655,12396644407632502292552),(656,14462751801482010001480),(657,12396716473473078771788),(658,1139541013624488080),(665,1008921229322191048),(666,1080978823360118984),(667,1080987069898670284),(668,121510263562434),(670,7221300421399992418324907028815908),(744,118780540864369113610452996),(750,1711436583582269469),(751,1947341606001797778061369811271684),(766,1843345),(767,1058449827690676368),(768,3449189),(799,2109620691987296771846894547968025),(814,633898146602654643770208157857),(828,1603340847951945733),(832,127556637876387),(882,15101313225),(885,2271899778577775211282198008299524),(889,1139532216457855120),(890,1139543212781961360),(893,138554573168874),(894,1058450378587455632),(905,1697956575052800108),(913,111225861386504544165683241),(945,2454429084098647435457914175037465),(949,1085497818096042128),(955,14020088499304699224117),(994,14351864145614343290884),(995,15705251985),(996,14499438098204019703812),(997,2271818057305997054198241195851780),(998,14647012050793696116740),(999,1703885825068828578298268649308164),(1000,14942159955973048942596),(1001,14794631044877875544068),(1002,15089787958356128956422),(1003,37783101322573159686963280),(1004,1896066026564132884),(1005,3481897),(1006,3514709),(1007,3547457),(1008,11806208973589176557600),(1010,101167352062105),(1011,188180185631259202587132502020),(1012,14315015698961427202052),(1013,14499483139698522718212),(1014,14610163604140780027908),(1015,14794640053176776130566),(1016,14942204997467551956996),(1017,1950072933779144723),(1018,14351918195407746891782),(1019,1582216129875072045039775274549252),(1020,14610172612439680614406),(1021,1896029738250698771),(1022,1932084926770348099),(1023,1139534415615328400),(1024,129661279064764051601571908),(1025,3547417),(1026,3121467),(1028,3186967),(1029,10293625490892744949764),(1031,3449113),(1032,3514649),(1033,3383643),(1035,107598382910851810100584484),(1036,3416379),(1039,1582186419313723367543556622385158),(1040,3416411),(1041,3252517),(1042,17181958239),(1044,1703910589310370787994355133186052),(1047,3449129),(1048,1711436584052072507),(1049,3547433),(1050,3186987),(1051,3219755),(1052,14295834774),(1054,3219787),(1059,828755249900331062),(1060,3449141),(1063,3547445),(1064,3449143),(1066,3383611),(1067,99515534090329),(1069,1711436584656052269),(1070,11695578040494670872580),(1072,2555776747748960717202868393869318),(1074,873800593164091450),(1078,70730351788226115544826010),(1079,873790697559441448),(1080,106663500726372),(1081,873787398353469464),(1082,106389051217824414873919509),(1084,12064521930267762491398),(1087,3449161),(1088,3481929),(1089,3514697),(1090,12215001209),(1091,873797294629208116),(1093,900826588974825544),(1094,16174735529),(1095,1144020968852832382),(1099,1878051628054650948),(1100,3449173),(1102,26599504284292136235868180),(1104,1116999371088609400),(1105,1008912980031717472),(1107,981901275388715101),(1109,1135013769598091388),(1110,2892123),(1114,3514721),(1115,927841590474686518),(1118,1715930838636208164),(1119,2924885),(1122,1148524020670537849),(1123,3416427),(1125,3481963),(1126,132504641527954),(1127,3187055),(1128,873803891698974784),(1129,8707921650969600164007),(1133,3481969),(1134,954869784503271508),(1135,1139516821147672730),(1136,118760276246674),(1139,13134568226422339772457),(1143,1085496716369821840),(1144,15772237997),(1147,96718234826097957422948393),(1152,3383679),(1153,11363649248705603084329),(1155,93091900251240875556249641),(1157,1058450378587398288),(1158,9187311813598091051032),(1159,8892389092255713165456),(1161,66195440915950079998869648),(1162,7600842276523591581840),(1164,7342628395736930435216),(1165,732891939054790170753278222374),(1166,7600842271575050961040),(1167,8302039231554921971856),(1168,18776927656597554358921924727409786884),(1170,1135039063264952522),(1173,106389051217824416216391709),(1175,927837191354384408),(1177,1589821251902939156),(1179,120960977592474),(1180,72846082657525255842046112),(1182,140754602696879),(1183,37783101295547713162223689),(1184,923340188796805266),(1186,4612172440176251281428),(1188,37783101282013821784203305),(1190,13134550210372683980836),(1192,129758144110765),(1193,1080993115064877224),(1195,104465954168979),(1197,131957099831405),(1199,819747501359243321),(1201,136347026006057),(1203,65289853509024612403929224),(1205,1117015866313211993),(1207,1157557611157856458),(1209,102266796236858),(1211,107603769945603031427776580),(1213,1004404981955256466),(1215,1144042956669296749),(1233,981897980142665818),(1368,864790092622274615),(1369,6715371514092491055158),(1370,7084369471803746623542),(1371,7084369445960928378933),(1372,118760544854169),(1373,3121509),(1374,140204712665263),(1375,82473237307413),(1376,14462598659850004201478),(1377,1582191371073917402547305542893572),(1378,986402131136774339),(1379,8265042120479133573189),(1380,1116998264529788969),(1381,1711436585125814325),(1382,14020088508101866037301),(1383,7121289991998452179101),(1384,1148538865957069002),(1385,1148547112361484495),(1386,137486705240789364724719626792226586148868),(1387,1062978719374139562),(1388,586854609913043118387526656144),(1389,140754602696863),(1390,1148557006153891894),(1391,13134644787616005333065),(1392,1878051628054650900),(1393,14899789913),(1394,3481957),(1395,999920078253678739),(1396,17114259615),(1397,17114292383),(1398,8264952076524132671509),(1399,11363739320698083385380),(1400,140204713058526),(1401,1067474072664383642),(1402,140204444623070),(1403,3383659),(1404,3121515),(1405,13356005719799457685578),(1406,13355951676603929239594),(1407,129206173786275),(1408,1342104578082299938),(1409,136904097570966),(1410,13134550210373489336356),(1411,11363757331797856657444),(1412,15570903206),(1414,113945095817803035383988232),(1415,1711436584387829820),(1416,140202431004822),(1417,3088753),(1418,2924853),(1419,3416405),(1420,2109598406346506540876728308670489),(1423,15570690217),(1424,100617462030486),(1425,16174669993),(1426,75264524646595421894131848),(1427,1013431976647631002),(1428,123709958037654),(1429,869299193969549462),(1430,1148524020402397338),(1431,3416445),(1432,1715937985461682232),(1433,14899765398),(1434,129207314800794),(1435,864791192536604731),(1436,77380144799411771899814089),(1437,3088705),(1438,3449209),(1439,3088665),(1440,1896072624506175524),(1441,3416421),(1442,2924873),(1443,123709756735638),(1444,3416373),(1445,2629941),(1446,2454429082889943008314959898017817),(1447,927846537807249552),(1448,1900745),(1449,17181958351),(1450,1337626270712234020),(1451,1148521271623344282),(1452,15570755753),(1453,869297544769233046),(1454,3121493),(1455,3121461),(1456,1148524020133961878),(1457,169882935853116),(1458,113945095673670252974342152),(1459,986392784549527699),(1460,13490380953),(1461,837758051981418642),(1462,101167352062102),(1463,1697907642959831108),(1464,1359943),(1465,101167352012950),(1466,1622055),(1467,15348127970173423124512),(1468,76473450290568017609162921),(1469,9445818463005818880169),(1470,16174882982),(1471,9445818456959310561487),(1472,117111277166742),(1473,15570952393),(1474,58337681405927365620793497),(1475,9445818460806728720560),(1476,1148550411030372527),(1477,76472749431393404698706078),(1478,131954818482281),(1479,1974473),(1480,1144024264971460649),(1482,77077212219594732180193438),(1484,1900739),(1485,1900751),(1486,869299193969451174),(1487,15570690211),(1488,8560158545546440941704),(1489,14228742341),(1490,3187019),(1491,11363649259700249501721),(1492,14093884489946221781051),(1493,32644723700696387932299305),(1494,32644834507272614469509145),(1495,562164749229097569010686127702842412154884),(1496,267426484283631322373177286724),(1497,13134590746069744394313),(1498,196271215050844),(1499,4612194982366664163396),(1500,32644834507274265884696596),(1501,11363577191111565156377),(1502,1711436585059000412),(1503,1711436584052072501),(1505,2292179710789748355117882213310489),(1506,13134626775416519172169),(1507,12544182333623511719961),(1509,240188780772721990179408486425),(1510,106115624263849),(1516,104465886945430),(1517,13490503849),(1518,11363460092572981239833),(1519,11806208971939237896224),(1520,132042519879907102740454599140095184388100),(1521,84628054292744129894096918),(1522,13134626778165701025860),(1523,1481743658012942404),(1524,1711436585059000380),(1525,13134563722822712729677),(1526,1711436585126076501),(1527,833265447134699641),(1528,13134568226422340034633),(1529,1067474620406661264),(1530,14899912905),(1531,4612194980716792586276),(1532,111225344855152483302449200),(1533,111225344864161882050404425),(1535,9731825765),(1536,70730351792736862132076738),(1537,70730351788226115544473747),(1538,13289054371),(1539,106389051217824415880568857),(1541,12544240884268300673097),(1542,17114734817),(1543,111225344864161882050142249),(1544,4612122914324849532953),(1545,106389051217826615239647257),(1546,1891580569146892341),(1548,4612100385330790957081),(1550,140204713124062),(1551,1013416031312617608),(1552,30528513220557679190515753),(1554,106389641527148872808964169),(1555,11363577186163292930073),(1557,15772237933),(1558,13134568226422339837993),(1559,117111277412505),(1560,1715904447135522836),(1561,106389936747113295601434697),(1562,16711295077),(1563,1067476271016558792),(1564,3121505),(1565,130870057148278909912252424),(1566,140204444491998),(1567,6641602579141110317219),(1568,1715904447135522852),(1569,16174620838),(1570,1711436584052023349),(1573,1715931938416320554),(1575,4612100396326712680473),(1576,70730351788226115544768659),(1577,1711436585461702748),(1578,102762421323924269040869396),(1579,1715922041469313092),(1580,4612172457770585071684),(1581,37783101282031965873807433),(1582,812122821762973238486863757380),(1583,111225344855152482161532969),(1584,1481734860846047300),(1585,13872496536163998695449),(1586,15570641059),(1587,1148520721598955670),(1588,132506721591405),(1589,3023169),(1590,31435797966662797806305316),(1591,77078319276470423518953659),(1592,128656686538949),(1593,267426484283500700389851177001),(1594,9150512897751291920504),(1595,257522057127387094765193830441),(1596,257522056942901639629588832297),(1597,12544240887017348177993),(1598,140754602647727),(1599,267426484283590779530163814408),(1600,106115154305177),(1601,8633941019887496151101),(1602,1153058407294771353),(1603,9371950397727291424942),(1604,584378731052155633333641330742),(1605,1117024662406611112),(1606,111225344864161881848815657),(1607,104465954169001),(1608,3121521),(1609,37783101322573159686864956),(1610,37783101322573159686701104),(1611,8892375602350102421680),(1612,9445854480807251869865),(1613,37783101322570960462118960),(1614,17114554558),(1615,1058450378654703779),(1616,954869236425367636),(1617,1058467972988494031),(1618,1711436585126076507),(1619,855787295844130979),(1620,116560313409685),(1621,8634085152667758051421),(1622,1058450378654703791),(1623,1541621601013594069809542570573828),(1624,77379554359468630784475293),(1625,140754602959038),(1626,927840490963058740),(1627,1711436585461702716),(1628,11363757330148387692569),(1629,1711436584387518493),(1630,122059751022794),(1631,918838240383246480),(1632,77380144799411771899748512),(1633,1004407183126257823),(1634,77378373754336014710841499),(1635,65289410679062857581273236),(1636,129758144454863),(1637,1695910),(1638,76170591772478738653487284),(1639,96717644530288698296016921),(1640,954870333856481429),(1641,122609439637699),(1643,13355951676603929239626),(1644,1139515171880214698),(1645,13288988835),(1646,1144006672785547369),(1647,9371954915616207380573),(1648,457394001761455872600189615078820624539673),(1649,9445818463007429632169),(1650,139650191573113),(1651,1053942376752324662),(1652,819747501359702073),(1653,1116999372430917778),(1654,2292152470062705267505270049783812),(1656,96718677547955176495046704),(1657,8560293671679284551816),(1658,1148540513613627536),(1659,9150593986731625611357),(1660,11363649248705535975465),(1661,819754099503210553),(1662,864790095776915513),(1663,2842965),(1664,12544240887017079742541),(1665,2629947),(1666,123875410563966681466545386598760192196612),(1667,21103076649220553042591711637287256068),(1668,1008921229187940551),(1669,96718234826099056934559785),(1670,1589821251902939204),(1671,11363487114170745593897),(1672,104465954168985),(1673,106115624263833),(1674,96718234826099057001693225),(1675,11363937509868415967285),(1676,11363865421487649783861),(1677,122060287697049),(1678,122060086370457),(1679,100615045718105),(1680,6198790602642570936341),(1681,12544222869869589602329),(1682,106389641527148872808865817),(1683,7140002437647005208856540536709144),(1684,13134536690777708634148),(1685,106389051217824416216490057),(1686,29319845709401078253256729),(1687,15532613424209248034889),(1688,1116958683990401093),(1689,1116958681842655269),(1690,107598382910851808959569961),(1691,111225344864159682825822285),(1692,812120101089506725772176728089),(1693,1044935730206548113),(1694,1900583),(1695,11363577187812761837597),(1696,96717644530287048760139807),(1697,129758144077987),(1698,1445688469493293076),(1699,240186059693386569398882836505),(1700,864760954154901563),(1701,8855491103255029473344),(1702,1080992561953103972),(1703,254427431837355166972089606210977398781048151655628804),(1704,122060556427291),(1707,27808540860932401333182484),(1708,1143983578141761573),(1709,9371810780636921716795),(1710,93096659623805182041038889),(1711,837765199746654375),(1712,693273021504043187489242030088),(1713,8855491096657959706676),(1714,12544200349672429494291),(1715,11363577187812560371741),(1717,77380144848956864553558189),(1718,196271215050812),(1719,614080526323379183558149144696),(1720,792319407653467451461401509913),(1721,1008921229322182856),(1722,633898146602668158417850974408),(1723,11363446580124026429460),(1724,15839617099),(1725,10920940896787183771655),(1726,13289054383),(1727,12986944728738331992096),(1728,120960977551519),(1729,756671265435885608),(1730,812120101089475198925517692953),(1731,12765583799854018551837),(1732,96717644530288698228908057),(1733,96718751479049958145302553),(1734,128106796474565),(1735,120411020058774),(1736,96718751551107552183230505),(1737,16711925961),(1738,2040009),(1739,29319587364915352709799961),(1740,309514329740872988889262284853),(1741,11363577188362316226585),(1742,279807698323500494243863633993),(1744,14056855885013754445856),(1745,13624737989),(1746,96717644530288697490612249),(1747,13134590746069945851972),(1748,533617251951746088415985527143536703905817),(1749,1878069771674411100),(1750,50516667710399487297460785818942865416),(1751,1896074823731028004),(1752,990912328102273171),(1753,14020088508102268952661),(1754,11363577184513220182041),(1755,13134590746069744132137),(1756,96718234826099057001693231),(1757,1715923141249425482),(1758,1116961435118608493),(1759,111225787599531549473415248),(1760,16710926420),(1761,77380144799410672119685280),(1762,1134975281523138629),(1763,42208100647479886865194521586801508512),(1764,14056711752231344865312),(1765,137486705382805846031427771464211859816452),(1766,15532721495754548740121),(1767,11363464596172608577555),(1768,1121496923871936648),(1769,819740354534367378),(1770,140202833617086),(1771,17114456254),(1772,309512516130751096919064748057),(1773,1711436584655953965),(1774,1711436585126027349),(1775,8265069193209423577184),(1776,1711436584656273485),(1777,3023205),(1778,107900798860221651618373673),(1779,314470926117869363709855932457),(1780,15532644956004581548073),(1781,104466155413658),(1782,12544222869319833788441),(1783,13134568226422339837997),(1784,1008928924963709084),(1785,4543811930510723900533779375227016),(1786,7084410014100092207259),(1787,13134644789265474297892),(1788,16783227622449898147299546207893897220),(1789,986391685037899923),(1790,2535568624824790168057856701931545),(1791,12581116359116990382112),(1792,96716463925156082222473253),(1793,230905831325756),(1794,309515538334565629152750641193),(1795,37782510914146418796437529),(1796,96716463925156082222358553),(1797,106389051217826615440695321),(1800,113643491664803269873958937),(1801,13577312604388730855503),(1802,12544348970109601751060),(1803,1058467972988494019),(1804,96718677547956825762431021),(1805,1711436583985127484),(1806,1711436585125814331),(1807,140203907358903),(1808,1646758),(1809,129758144192687),(1812,140204712927454),(1813,871586863688215891832329699401),(1815,869299194237984938),(1816,1139516821349032106),(1818,140204444229822),(1820,75263934175139728844816520),(1821,1711436585125978189),(1823,70729171056983362176868514),(1824,13893197990),(1825,963155738054457713162245505030),(1826,891812793455804578),(1827,13356014728647979868202),(1828,13134536690777708732457),(1829,9187564034978299257016),(1830,37783101282031964866912297),(1833,12629004707941053651874026557576101892),(1837,70729097265496320885670042),(1838,96718677547956825762471984),(1839,1148547110146531482),(1840,1445724206037213237),(1842,68009198652322638539915417),(1843,1058450378587496602),(1844,3121473),(1845,176480005750844),(1846,37782916652445147639250992),(1851,123709756465305),(1852,869297544769233049),(1853,106115422937241),(1854,1080969476504428716),(1855,999907981746692263),(1856,122059079803063),(1857,140200484585623),(1858,140202431078590),(1867,140204444229815),(1871,693275741697858330437659836436),(1875,140204713058494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475458,get4 s2475458 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475458 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10434386890139 0x34ec4424041936e 0x260c3438691130e 0x262a046c9b700ba) (w 0xc4c20787570e26 0x34ec68f809d930e 0x260c634874f131e 0x265c04689b700ba)) (q (w 0x2ffc4df80410f52 0x347c350809c8153 0x2344db874f131e 0x26fc02087a9132e) (w 0x1b1204ec0a917fe 0x2e3c4cd428584a6 0x26dc2fe89a70af2 0x2d24164432f9366))) (q (q (w 0x2344db875711c6 0x76435089868e27 0xc241bf832f0e26 0x1ec03c807d196a) (w 0x26fc3d48997136e 0x26cc4dd80a917fe 0x2c416b432f8082 0x2c1422181cd0a92)) (q (w 0x1dc41b38749133e 0x1ab4199899b09f6 0x26ec4d980a9011a 0x260c4db832f10ae) (w 0x2cbc58b8b4300ba 0x267c2e985428a93 0x17f44d380b101a6 0x34e58b805d1306)))) (q (q (q (w 0x94c0f38bef05ad 0x1dc441883671326 0x2cbc39386c500b6 0x2343ab88e301a6) (w 0x1744c189b710ae 0x27436989af0152 0x2ffc4df87a9132e 0x238c2a484fb0082)) (q (w 0x26cc4dd808d0eae 0x2764db832f10ae 0xc4c17f8847130d 0x1ea44cb809d05e2) (w 0x26dc5ff89bf1366 0x3b45b0409d8082 0x2ffc4df874f131e 0x1f0c4db805d1306))) (q (q (w 0x1042fe809d0e2a 0xeac46284128153 0x26c04c805b00b2 0x1f0c4db8bff137e) (w 0x1042fe809d0e2a 0x39e44c740598152 0x1744c180590e9e 0x27438a87c3136e)) (q (w 0x1f0c15580410bfa 0x260c2fe809d0e2a 0x16602089b700ba 0x79a04dc85d0711) (w 0xf9c469409d838e 0x1ec02d82e905d6 0x25c08c87c70ef2 0x2ffc4df80590132))))) (q (q (q (q (w 0x1d3c4c780ed0082 0x16e02e8983136e 0x84c4c981ef18cd 0xa9c5a487db15de) (w 0x261c47188e903b2 0xc7c1948757196a 0x1e403e805b05e2 0x1e6c4d9808d00f6)) (q (w 0x10402c879f132e 0x3b468f8bff137e 0x260c4db874f131e 0xbd4639404180ba) (w 0x10661a804080b3 0x16e05888110205 0x310202ec3750edd 0xdbc47b407986fe))) (q (q (w 0x30417b82ca80f7 0x2361ba894480fb 0x25e076831f05d5 0x86a04cc3e705cd) (w 0x1d5a054c03f0622 0x172432140d39626 0x6745f042ab8c12 0xe2617982c8865f)) (q (w 0x200c44f44fb86fe 0x10602089aa8a93 0x24522fecb6f0ead 0x1045a74713801e) (w 0x211e06680ae8f8f 0x289a42bc20113e9 0xaa42eca290e7e 0x1040068011001e)))) (q (q (q (w 0x22163538b5890bf 0x217a44fc6a516b1 0x4446848b39706 0x22ee020800f001a) (w 0x2522462c50d0cf9 0x27a45188a71060a 0x2862468c7411b82 0xc1461048d398b6)) (q (w 0x23d60568dd291cb 0x357a030c1c700c1 0x5dc05241c7852a 0x5de2b68d2a814b) (w 0x2d3247bc3051a1d 0x24440f4909862a 0x9e0108026903f 0x18fa012c0210049))) (q (q (w 0x1a2c49f463f8d26 0x249e3458d9c922b 0x242249fc6d71bdd 0x1b3c6f349098afa) (w 0x18fe185863e9307 0xbba4c3c8a70ed9 0x3445b8039006e 0x10431a8cf5001e)) (q (w 0x1c4e02087129317 0x1e3a4c7c0f50ac5 0x1b0c4ad49938c42 0x1e8c4c949978d9a) (w 0x4400688aa9337 0x15824cfc041001e 0xfb43c849a788c2 0x26be0b583ac9357)))))) (q (q (q (q (q (w 0x26ce02082510df9 0x26de06083071d3d 0x2f2a4ddc1fd05cd 0x3ac2b149bf8ae2) (w 0x58c27486029617 0x2c4e5d185c30b76 0x2c6e28184db0a6d 0x16ec0b184e50c05)) (q (w 0xd7258dcb1b0b86 0x121c2764b1d849a 0x173453c4487890a 0x29125a6c8a714d6) (w 0x3448e48d191a2 0x15b462e4b4f8082 0x292a5c1c68b0886 0x2e4e36e8a09177e))) (q (q (w 0x2e5e17e83b11ae1 0x180a5e0c0ad0285 0x58c0a14bc980ca 0x23425e5c5c30b76) (w 0x63c1f848d18e82 0x28dc0ec89e2979f 0x2f4e26f84c297a3 0x5040358ad90101)) (q (w 0x10425f84b70272 0x32d4443824f0d8a 0x50409f84bd097e 0x2f5e6ca8a0097ab) (w 0x23243008be19766 0x1d0c50487411406 0x17342dd8a0497df 0x28443a08a030b8a)))) (q (q (q (w 0x2f825fec7430e7e 0x2ff45de88fb15ca 0x1c0c5f78afb093e 0x28443a08a031412) (w 0x28025f0c7430e7e 0x281c33e891508ca 0x284c3c787a30eb2 0x28243a08a0317c2)) (q (w 0x2f863a1873f1422 0x1f1a5f7c91517ad 0x64c33f867d0a1a 0x173430b8a0497ff) (w 0x1a2c5db8c09940e 0x1d045018443122a 0x1d0c504873f1422 0x2f5e5f0874317ae))) (q (q (w 0x361c1bc863b02b5 0x2c0425381290172 0x2b0441b883d0f92 0x97428a828119da) (w 0x1c7438f843d0382 0x1b4c5db8beb0ce6 0x236c47c860111fa 0x2bf457d88f31026)) (q (w 0x174c5de88fb1196 0x280c2e98c0882b7 0x1d0c39f8a110e82 0x20de103867e8c77) (w 0x1d0c3a889fb0d3a 0x188c30f8cb4907b 0x31ec5004afb8e86 0x1db447c8899171e))))) (q (q (q (q (w 0x1d045018afb140e 0x1cfc5088a090da6 0x1d0c5eb8a0d0c76 0x284c5eb8a0d107a) (w 0x20f45094b018e86 0x2f863a18bd7141a 0x2ba604c58b0ac1 0x315a60bc0f1027a)) (q (w 0x1b4c2e9876d0ada 0x2804221873f1422 0x1d0c50487411406 0x15d462b8bbc9837) (w 0x3ac33189c30b8a 0x162c65a85630306 0x2c0439f8a111736 0x1d04501844317c2))) (q (q (w 0x28343da869d1412 0x306c503874317ae 0x2c046c987431402 0x2f5c5068af51603) (w 0x2ffc3c84be18e86 0x2c043d08be10d3a 0x2c063a18bd7141a 0x28045068443176d)) (q (w 0x2ffc6ca86870d3a 0x28443a08a031412 0x2f5e31d87430e7e 0x24325f0c68b176d) (w 0xba4349856d1632 0x11642af89df140e 0x20f433e8b5915f6 0x110c5f08a0d0d3a)))) (q (q (q (w 0x1d444fd8d951402 0x28443a08a031412 0x2f5c31d87430e7e 0x1e845f78a0c8c77) (w 0x284c4cd8791140e 0x280c5048bd70c76 0x1d0c39f8a110e82 0x24360ce8cec8c77)) (q (w 0x19540d9876b0e71 0x1d444fd4afb8082 0x2f5e13482be9633 0x197a5f7c5350cbd) (w 0x2daa60dc75f0eb2 0x2d1c3308189015a 0x12dc2de85350b16 0x2ff45038a05097a))) (q (q (w 0x280c2e285d30b9a 0x282c39f8a110e82 0x2dae31d87431602 0x110c39f8bb71421) (w 0x282434587411406 0x2f542de4c238e86 0x17345fe8b6b140a 0x36545008c230b8a)) (q (w 0x1cfc50887411406 0x1c5431d8b011416 0x140c6b94b6b8e86 0x331a5fec73317ab) (w 0x80c65a4c23867e 0x270c07380eb11c2 0x280c2b585750ac6 0x2e6c33f863b0e82))))))) (q (q (q (q (q (q (w 0x280434e867d08d6 0x1d0c5b58a0d171e 0x284c41e8cb49853 0x1a745cd863b15ea) (w 0x20f63a18b6b141a 0x284c2b180f51631 0x2dac506863b15ea 0x316231dc83d0e86)) (q (w 0x2e3c50084430d9a 0x1d0450185d31412 0x30a431d858b140e 0x1cfc5088b6b141a) (w 0x162c3ad8d750e86 0x282c5cd8b8f0c76 0x2dac506869d1602 0x63c057463b8e86))) (q (q (w 0x2c06078807e907b 0x14bc3ff83a10f01 0x10439a87330576 0x194632884189633) (w 0x4aa356c6ad0e79 0x4ae2d785a902f6 0x1d3c4fd846d1d01 0x27ea2d7c63b141e)) (q (w 0x110423c4b6b8e9e 0xa942004c298a32 0x2dac5074c358702 0x16bc65a4c418c76) (w 0x16be62083ef07da 0x2dac1f783ed1969 0x16bc319863b141e 0x2dae18189fa8b5f)))) (q (q (q (w 0x310606680e70229 0x283c2d7874d1425 0x4e41b145af8c76 0x31260c585bc988f) (w 0x15cc347844308f1 0x31260c98c48989b 0x1ca633187290cc1 0xbba5e0c1891781)) (q (w 0x27ec50982011d06 0x283c2d7874f0e9a 0x3cc17745af8c76 0x2c263538b0898b3) (w 0x1f2405c81210fe5 0x1a9433f47f38fd6 0x5c25d825698bb 0x142421684c098cf))) (q (q (w 0xcec3db800898d3 0x95614b82548013 0x3c006801110c9 0x17a42e048658082) (w 0x17cc2fb806a98e7 0x64c6614cb58082 0x33560b18bc09987 0x33be2e18b110b76)) (q (w 0x15842b4859101ed 0x10429286c49a1f 0x34ae2e98bbc9a3f 0x32fa69dce691c39) (w 0x139429a4cbf8082 0x31d26a9c6630cce 0x31d6020862f0c62 0x355602080111add))))) (q (q (q (q (w 0x12a6afc3291a21 0x35a6020822b1612 0x7da6b7c27703d5 0x17a40354d738e9e) (w 0x1f1a6bac0410bda 0x36765be867d08c6 0x3c6cfc03b0d05 0x104389800d0022)) (q (w 0x379e23186829ba7 0x19d40aa84d50fd9 0x2a5a0aac2c9059a 0x1cfc54b44d58c76) (w 0x1042794def9532 0x1496020852489e7 0x1aa2ffc0410bfd 0x104025406b8082))) (q (q (w 0x12602080488097 0xe82379c0410de5 0x10437a43a18082 0x1dae020876a8deb) (w 0x1ffa37ec0410df9 0x10467a47ff8082 0x46020801099eb 0x3a006c0410019)) (q (w 0x104477400f8082 0x242e020890a91df 0x244a487c041121d 0x10448c49138082) (w 0x2476020891c9233 0xe9a48fc041123d 0x10400343a78082 0x2fce0208bf2800f)))) (q (q (q (w 0x3802020c04115b1 0xf441734ad984c6 0x2fa43698c4a9c03 0x383625087f69897) (w 0x383e1cd839900d5 0x38961c7838d00d5 0x3a396c72d0cc5 0xa9c6d24e27849e)) (q (w 0x38b65978b0e9b4b 0x241a719c3ed0f2d 0x38f66db8e37962a 0xc0e18a8303142d) (w 0xc0c4e482ff1389 0x32ce3ce8cb29c9f 0x39462008b4b0591 0x16ec09c84b700d5))) (q (q (w 0xe740354e558b7a 0xc945ad439d873e 0x390e3878e429caf 0x1e5a72cc2910581) (w 0x160450f4e6387ce 0xc4c1e88a549cdf 0x39c617889f91a22 0x19406881e705ad)) (q (w 0x2d5e18f8b57028a 0x1f0c1b2896f04ad 0xe2c1ca8397028a 0x18942858b570726) (w 0x398c3c8867d0c5e 0x814389803708d2 0x3a40728207191e 0xc7c1f3809905d2)))))) (q (q (q (q (q (w 0x163409a8df28133 0x15942b480af006a 0x80407680cb16d2 0xf94103891907a2) (w 0xe5e04b831f1a22 0x2a4421885c70bf9 0x15ac2c68cd30d36 0x2da42b2856914ce)) (q (w 0x2e0453b8397111e 0x246473889f9150a 0x8141f287c71226 0x25c07682070402) (w 0x1d343a980991a22 0x131c0124099863e 0x4a454d84570cea 0x204c57285ab1b0e))) (q (q (w 0x171c2a088951136 0x244c6698a850862 0x64c34d8a910f8e 0x299c2b5858d0c0a) (w 0x2da42b2856914ee 0x26f420f846b1702 0x27e410380ed12fa 0x51a1cbc74d0402)) (q (w 0x244c1fb81b18362 0x2bc01a818b0222 0xe5c01c80cb16d2 0x3b41038201040a) (w 0x1d345208d11012e 0x15a204cc099063e 0x1f1c1f689190c66 0xbac174809907de)))) (q (q (q (w 0x1d5a072c31f01ca 0x33d42b445fd9676 0x2d5e3e1878e92df 0x1f1c4b7c46912dd) (w 0x81c10283ef0072 0x26418f82eb05d2 0xfb4173409981ca 0x3b404c40e5840e)) (q (w 0x37ce7198b4e8133 0x22ca738c50d0d09 0x1d5a739c67f040e 0x2d9618b803f16ca) (w 0x3fa401c80311fd 0xc5c01f8757167e 0x39d65978ca4967f 0xb941038dd71239))) (q (q (w 0x2d343b84e7981e6 0x5bc29a86609d07 0x3a1e1d4806702ce 0x1a14236855f1be5) (w 0x9c41614df39cf2 0x219a73cc2330462 0x35c61b78d711c5a 0x20c41a985c51aa1)) (q (w 0x1a5c2fe8da49aa3 0x138c21745fd8afa 0x15a2256c4ad0a1e 0x1c4a6d2c2071232) (w 0x1e5c1038e2d8c66 0x1f1a744cdf305de 0x1d1446e4e8b96a6 0x35c448488ab0b8e))))) (q (q (q (q (w 0x3c49789a30d0e 0x377c00688651176 0x18cc3158cf51ba6 0xf9c1d780990c0a) (w 0xbac1788b6107da 0x1e3c6f98e891d16 0x217c236856890cb 0xfb46f988650f1a)) (q (w 0x59c0db48659d12 0x814665800e836f 0x11b4006803a9157 0xa9c64a48bb88d6) (w 0x22ac45d8568925f 0x3a241f68df30c42 0xc74647486590ca 0x2d861f787969347))) (q (q (w 0x1fb23cac7a90f29 0x2ba44324c959046 0x1ccc13a82be90cb 0x2c346314ae98e76) (w 0x2a6c3a48a770886 0x15fc22c8317161b 0x1194533803f0d36 0x2c3267ac9a313f2)) (q (w 0x92586c69b007e 0x2d9456f80bf016a 0x1d5c4718b43167e 0x12ec4cb4ddf862e) (w 0x174c551876d119a 0x299c2c48a911a56 0x1d5c4718b2f1bbe 0x277418b897d137a)))) (q (q (q (w 0x21943a68a9b0132 0x2d3c447841f0ad6 0x1a140f78207040a 0x1d243a38a77155e) (w 0x3d4079856119ba 0x27e467a856901be 0x219404c89dd1346 0xb9434248cd8e9a)) (q (w 0x33d6102888e932f 0xbaa6f9c00f1175 0x1f1c18d83d9169e 0x8043424e8987b6) (w 0x3cc2b44e8b93f2 0x3a3e74088cc9d1b 0x224c07180750a45 0xa8c3f480571012))) (q (q (w 0x98c72940e3854e 0x38c20082190152 0x67c6b040a9807e 0x2c8458689f881c7) (w 0x11ac22c888f01e6 0xc542328a670afe 0x3a3c2368e8914aa 0x26443289dd119a)) (q (w 0xa8c10d42638e9a 0x10d4063452395b2 0x1d2453b40c78f8a 0x1f4c40380c7016a) (w 0x13340cf85230fd2 0x2cfc23e847f0202 0x26f449d82c5007e 0x23a444087db12fa)))))))) (q (q (q (q (q (q (q (w 0x23b43ef88eb1022 0x31e18a857f0eae 0x63c5a782931ad1 0x81418e8b2103c6) (w 0xa5c16981ca9013 0x2b6623682d3801e 0x1dc59485131521 0x35cc221882b14ee)) (q (w 0x2d9410d8a9b0506 0x1d344be89bd039a 0x23a43ed803f037a 0x202a141c57f0eae) (w 0xd5c1a880a5029a 0x290414181cb046e 0xbac56c817107ca 0x11fc29180df099a))) (q (q (w 0x22043ef80c708fa 0x23a447688190fb6 0x24ec3a7875711c6 0x15fc22c83af137a) (w 0x6f47448a55062a 0x20244fc803f040a 0x2774466846d04c6 0x3a3c2328a670132)) (q (w 0x27e434d88650e9a 0x119453382631012 0x2644668e8f08da 0xb4a052c74d10ca) (w 0x157c17782eb0326 0x8140528c0508da 0x34008888e818f 0x35fc0ab8828829b)))) (q (q (q (w 0x694484853b0206 0x24ec3a98a910b46 0x22d4408856b137a 0x299c4ee8c6311d6) (w 0x1a7c3a485a284c7 0x150c55f85aa8507 0x29dc66985c7111e 0x20843588839091e)) (q (w 0xa0c3ab88e3162e 0xc5c30287530d0e 0x187c548857d13f2 0x159433e874d13ba) (w 0x244c5428201018e 0x1a143e382e5040e 0x26443280a50326 0x18b454242838e9a))) (q (q (w 0x29dc66985c710be 0x98a169c839091e 0x40413080a18142 0xfc5b282190206) (w 0x1f6c40882d314ce 0x24243ab88e911d6 0x7bc18b86050d0e 0x277454881a50ad6)) (q (w 0x4045ef80a084c7 0x23b440887df0206 0xfc6318b6511d6 0x15ac18b8a670d36) (w 0x2864ee8a91034a 0xb4e2e38cdd1211 0x295448f82630cf9 0xbbc2b28b2b040e))))) (q (q (q (q (w 0x27e40528099058a 0x219406382831346 0x2dbc70842638e9a 0x29dc5548a9b0b8e) (w 0x259c5428b8f0862 0x1d34283862919a6 0x35f400845138afa 0x12454885131013)) (q (w 0xa0c4d189f9062e 0x156c0c8809913ba 0x2943a6886504c6 0x202c30f88089017) (w 0x202605282630322 0x1d1c53b8ddf155d 0x1a140f78a9b0e92 0x2024533857f0d36))) (q (q (w 0x277420f826301be 0x27e44be89bd0132 0x21943a682831346 0x18a41698a8484c7) (w 0x37fc2a142d38c0a 0x2bc54280b10b8e 0xb4c006818d0c5a 0x694050883914ee)) (q (w 0x247c2b58a551522 0x159459581ef040e 0x98c44780f318b2 0xb1414189a313f2) (w 0x294302809913ba 0x2863a68865018e 0x318c057805b11d5 0x246454881a5031a)))) (q (q (q (w 0x2cac103891f14aa 0x11ac2ac88e105de 0x299c01f869b0afe 0x2c844fc831708ca) (w 0x155c53b405b8abe 0x40c21880b10a7e 0x23ac440881108fa 0x242463185c511d2)) (q (w 0x12a2131c57f034a 0x1fa45d287c5047a 0x16c40a4842309e2 0x133408e814706ae) (w 0x67c21a80a8828f 0x33c59f810314ee 0x13340a380af0162 0x1f7c23e847f0a46))) (q (q (w 0x20843ed88811022 0x23a447588ed1032 0x24ec3a78c6311c6 0x15fc04f897d137a) (w 0x290418b803f0d36 0x2a4430b874d150a 0x22ec52a83e304c6 0x16c1d781931d12)) (q (w 0x27e434d803f062e 0x11944708b2114ce 0x11b42ac855f08d6 0x181406380a108b2) (w 0x26443289dd014a 0xa4c39c405b8e9a 0x2861cb8cf48133 0x2a6c0ec8b55042d)))))) (q (q (q (q (q (w 0x1b3c5d640a58862 0x160c28389668153 0x3cc44740c797ea 0x11b45a7414785d6) (w 0xb9c07a83d9132e 0x2db401a426385d6 0xa0e5b48325183e 0xf441af42d381e6)) (q (w 0x108e1918b6c872f 0x158c334861f0a69 0x16340da806702da 0x36406d80ed16d2) (w 0x81c1ec8c588a47 0x22ec30f8e8c8a7f 0xb0420c83db001a 0x1940b2816b0a7e))) (q (q (w 0x3cc169842301ba 0x16f2291c5230026 0x2c5c70a8a850c2e 0x5b434b875711c6) (w 0x3744fc830f0aee 0x3cc169842313ba 0x32a40588a771426 0xa0e076828285a7)) (q (w 0x1ecc55782d301b2 0x1d34554805b0a46 0x148e235868485a7 0x29a2d8c3250fc9) (w 0x1f140d3817502e6 0x174421a87e9103a 0x35dc1b881770c92 0x2d2445a85430a8a)))) (q (q (q (w 0x1d5c47188eb162e 0x18142d889f9061a 0x26f402d8a131276 0x3e42b783fd12fa) (w 0x1d340768e571482 0x11ac5b9888e814f 0x1474053856902eb 0xc940a48a670d2a)) (q (w 0x36406d80ed16d2 0x2c43a68a7700b6 0x5640138a9a814f 0x150c2a282cd0596) (w 0x238c58b8b4901b3 0x27e418686970eae 0x29c04f80f30846 0x2c41698a910ade))) (q (q (w 0x25f44de805b1426 0x29e3a68a771552 0x3664be89bd01b1 0x51c08889130361) (w 0xc9472b8c81006a 0x2bc00a801316d2 0x44607984230a7e 0x51e5a48ba71535)) (q (w 0x6c62bb875711c6 0xc3434b811113ba 0x284c079842313f2 0x6c2088c74d00b6) (w 0x16c3a68a13061a 0x34440508a408363 0x27741928e5705d6 0x108c4fc86970362))))) (q (q (q (q (w 0x1a5c0d840a18e9a 0xf64665891c8363 0x6c44fc8201179a 0x28407680f513ba) (w 0x29dc05381110e9a 0x5d2050c74d1552 0x29e0768b81064a 0x4461ed83d910bd)) (q (w 0x171454d84ff155d 0x2c421885570e8a 0x157401f8b3f08fa 0x2e7417789f901be) (w 0x23a459788810222 0x15fc34a875711c6 0x11944478a67040a 0x2aa422c846d08d6))) (q (q (w 0x28405389dd061e 0x5d602d874d1426 0x117423f41b1980a 0x22043f488770a32) (w 0x73c0ea87c50f92 0x2d9405e80b311d2 0x15fc59f8c63007e 0x13bc063869714ce)) (q (w 0x80438989f90092 0x107c34281ef040e 0x37c07a81b1111e 0x2aa44be89bd1276) (w 0x28405389dd061e 0x5d402d874d1426 0x7540ec8446818f 0x6c45ba8b648363)))) (q (q (q (w 0x192432181a109a6 0x147444088b51a72 0xfc54888e911d6 0x18144fc869518c6) (w 0x108c533856b0b02 0x31c41c85650ad2 0x2aa44de893b02ea 0x29c4ee830f0a76)) (q (w 0x16c3a68a130142 0x2d940f78488814f 0x190c0d084d30362 0x220445a84810c92) (w 0x2a4447488eb0a3a 0x15ac2c08c63007e 0x2e042b2860513ba 0x26f449d87531d1a))) (q (q (w 0x20e453386950a76 0x27e41868aa901e6 0x31e02d874d1426 0x7bc0bacd5916c9) (w 0xf6c4ee82ef0afe 0x1a5406388bb1902 0x20e42118a6713f2 0x29c00980f30a7e)) (q (w 0x1d345098aa90142 0x15fc0ba40a180b6 0x81c48c8c8113ba 0x1a6c02d8a1303de) (w 0x29e3a6846514ce 0x11b41ed83d91be5 0x19cc3e68154818f 0x2a8c0ec894d127e))))))) (q (q (q (q (q (q (w 0x2a6c0598b431692 0xa6c59f88e3049e 0xadc0de857f18c6 0x3d448e888f13ba) (w 0xbbc62c832501be 0xc3434d80a704c6 0x299c0638bcd13f2 0x24ec236846b08ca)) (q (w 0x25f44de805b1426 0x28434280a78e9a 0x2e045828a7682ab 0x238c4ee8b4301da) (w 0x764186875716ca 0x5d602d874d1426 0x15fc2b280ed13b9 0x299c54d81750ad6))) (q (q (w 0x28405386870d3e 0x55410089f903de 0x2e9c53b41b18e9a 0x299c47188391692) (w 0x2a6c66e81750eae 0x1d3450989f9061a 0x27742b2856b00b6 0x2e6c3898c8101ea)) (q (w 0x7bc10382010362 0x1d3405080a702aa 0x2e041a382ea8143 0x5d458281ef14ee) (w 0x2d0c3a9820b03b2 0xc24347875711c6 0x1d3450980a114aa 0x80434140a780b6)))) (q (q (q (w 0x2a6c0538e8a82ab 0x552053c74d0ad6 0x33743b141558d4e 0x277453b815513f2) (w 0x29c53385911072 0x28452a83091536 0x15ac02d874d1426 0x26dc0a3880c814f)) (q (w 0x2fd42c48a771522 0x2a420a3c56b0e9a 0x29dc0808581034a 0x2cfc47580c11022) (w 0x299c34d803f0eae 0x15ac184874d028e 0x3b42ad89dd1d16 0x28452a80a701be))) (q (q (w 0x29e02d874d1426 0x51e1f183e510bd 0x1a3c54d415588da 0x21a459e875702eb) (w 0x1f2a0d8c3090e9a 0x96c140843f0d2a 0x238c1a885450eae 0x21345a488550fba)) (q (w 0x29dc06082cb108a 0x100c548819f0b02 0xda40d884011b12 0xebc4ee81551482) (w 0x8045b682ef0652 0xc244de893b0416 0x16c50980a114aa 0x1194533855d0ad6))))) (q (q (q (q (w 0x29020d8c74d014e 0xbbc0aa825b9aba 0x1d5c4718b490aba 0x119453389f90d36) (w 0x15ac5098a550612 0x290468c80ae84c7 0x96a169c1550316 0xba41a381090276)) (q (w 0x81448c888f05a6 0x238c5a48263040e 0x6c44fc869b0eae 0x11ac232855d14ce) (w 0xc243a9856b014e 0x1d3450980a114aa 0x36453b40a780b6 0x238c0668b171692))) (q (q (w 0x15e43ab83470162 0x1a6c04f82e9015e 0x223c0c9818d1522 0x81448c891f13f2) (w 0xc243a982070402 0x16c50980a114aa 0x1194533846b0ac6 0x3663a680a70aca)) (q (w 0xda41658abf06a5 0xebc00683e31482 0x290468b81ca8213 0x6c600783e3052e) (w 0x96e19480350225 0xd1c6318687045d 0x65c12d89dd0096 0xb2c0e684030162)))) (q (q (q (w 0xda45778b3d10ce 0x42452088591032 0x22ec44783e30526 0x295418487530362) (w 0x11b402d8a130142 0xebc175846514ce 0x11ac06c82ef0326 0x1d3405385630aca)) (q (w 0x98e1bf84028213 0x96c3a28197155e 0x206c4a687c484b7 0x5cc09481a91536) (w 0x7341a98403024a 0xa5c52081cb06d2 0x223c0de800f07c6 0x39dc542825b019a))) (q (q (w 0x15e44ee8a771522 0x5d43ab8c630ae6 0x2b9442a886711c6 0x42442588451692) (w 0xbac17783af0326 0x11ac2328a6701b2 0x24ec2b2856308da 0x28452a830912fa)) (q (w 0x29c02d874d1426 0x11ac0d8888e81b3 0x238c5a4868508da 0xc2433f86870eae) (w 0x372a084c0f301ea 0xda449f8be51b9e 0x93c6148a411546 0x8a414d8a9b049a)))))) (q (q (q (q (q (w 0xc244be89bd1276 0x1a540de84590afe 0x22044088be30cfe 0x23a44758b431692) (w 0x2aa434a875711c6 0x223c17383471646 0x1a14236846b169e 0xc243a9857f0212)) (q (w 0x16c50980a114aa 0x3b44ee80f501be 0x42606c874d01e6 0x1d340848e2114cd) (w 0x299c01f80a48213 0x334c54886870a26 0x223c2b0861f0cfa 0x246438989f90092))) (q (q (w 0x7bc1038201040a 0x3d407989dd0212 0xc2405380d901da 0x1d3450980a114aa) (w 0x15cc4e5405b80b6 0x148c01b40a18aee 0x29e1778c59014b 0x4206cc46b0075)) (q (w 0x1894714410992de 0x2c1c6e78ad482eb 0x2d2456f8ddb17ba 0x318c4718b43165e) (w 0x6c61ba868f061e 0x33b212dc583134d 0x1914321814b02e6 0x208445a88f70b56)))) (q (q (q (w 0x1d5c47188eb1692 0xd4a0a5c697061a 0xdd402e82d3900a 0x108e47d8aca86e3) (w 0x217c04189970211 0xfb41f788ab1176 0xfbc45d41098f2e 0x4c746879707da)) (q (w 0xfb442f41098212 0x42431986350f22 0x341038c58886b 0x29c2af8cda887f) (w 0x11f6103844785de 0x18cc21a878d1316 0x17345df44358212 0x16c3a784348913))) (q (q (w 0x10d67348d0a80b7 0xd94661826d04ad 0x1b3c6f244d3831a 0x189c3cb44ff9b6e) (w 0x1884578451387de 0x3a0c2218c568a33 0x163409e8a1b169a 0x2bc514836f0b0e)) (q (w 0x32c5788a150ac6 0x36431a8aeb01d6 0x2e3c33e8a191176 0x1d54510874d1456) (w 0xc244fd83fd1c9e 0x27840fd81ff0d42 0x19fc02d874f0626 0x16c18989e10d42))))) (q (q (q (q (w 0x174c44b455b8e9e 0x286c50f88e30886 0x15ac2c3858d0eae 0x16c3a780e70ac6) (w 0x1e9c50f455d8d1e 0x110c2a0878f0ba6 0x238c58b87491436 0x15744e2857f18c6)) (q (w 0x1d345158af11452 0x1d3c510868f0ab6 0x1d2450d45b180b6 0x2ba3aac5c70d37) (w 0x16ac4e2811d0196 0x238c41087551212 0x287c50e85790eae 0x1814310862b0abe))) (q (q (w 0x119450c868f0b62 0x1d3c510874d1456 0x28a22d8c05b0ab6 0x172450d87558e8a) (w 0x174c34d47638b8e 0x18ac5788a290f97 0x302a3b1c763143a 0x1d244718a1b162e)) (q (w 0x286434785790eae 0x16c3a78a2108ca 0x303450f48098d0a 0x28ac2ad88091017) (w 0x206e02d874d0e9e 0x28ac40d87631015 0x1d8e3a6874f00b6 0xb2450d837f0ea9)))) (q (q (q (w 0x238c5a18b49160a 0x303450f85790eae 0x28644f0868703b2 0x28ac5c78c430cfe) (w 0x27ec2ad8a210e9a 0x1d8e3a7805b0ec6 0x20e431a8633169d 0x18d4716480b97ea)) (q (w 0x1a3c5a88a189037 0x16c3a78a210d0e 0x1a845cd87128d1f 0x19f2414c76303fe) (w 0x35e43fe482b81b2 0x1dbc21b86cd19ce 0x23ac4e28b2f0362 0x27ec3ab855d11c6))) (q (q (w 0x11942d8856b1432 0x3c42b4856308b2 0x2bac50a836f1056 0x245c35081fb1052) (w 0x156c510894f131a 0x2bc4514868f0ec6 0x1d3c02d874d1456 0x1b343628ce681e3)) (q (w 0x18045e2869a8363 0x103c70e89fb11f2 0x7245c78a190362 0x2145758209142a) (w 0x28a434787631442 0x27843a68a2b15e2 0x157602d874f01e2 0x16c659e8ae30ead))))))))) (q (q (q (q (q (q (q (q (w 0x1e3c3d387cb143d 0x27ec2d888f90eda 0x3c0d8846d081e 0x156c51082030392) (w 0x2bc4514868f0ec6 0x28ac2ae80f113c2 0x15763a7805b0e9a 0x1e5a3e5c5791661)) (q (w 0x1d8c2ae82090532 0x1d3c02d874d1456 0xa6410440f181e2 0x28643e58ca48abb) (w 0x3a9c5148b8f0362 0x287c3e38a1d052a 0x18d4319862b1036 0x1d8c34780f10c42))) (q (q (w 0x1d3c02d8a2b0ab6 0xf7c45b40f18e9a 0x1ea45a9879115b6 0x16c51580f1142e) (w 0x2862078c74d0e9e 0x6c470e455b9612 0x313450d87451452 0x119450c851d08b2)) (q (w 0x1d3c02d80f1144a 0x23a459788811442 0x15e4343875711c6 0x1d3c02d84651432) (w 0x1a3e221869a8363 0x19c451186cd0d89 0x21f45a1876397ca 0x27ec510868f08f2)))) (q (q (q (w 0x14742bc81b10612 0x1a1c50b80f1144a 0x16c2328a1908b2 0xc4c68a41b18e9e) (w 0x6c44c98a1e8f97 0xa5c14c867f0d0a 0x28ac1ef83e9142a 0x6c63a7805b0e9a)) (q (w 0x2872414c1251a09 0x9740e08829164e 0x286c47c86010ce6 0x110c22084371c3a) (w 0x253c4c689170dba 0x3c45128695023a 0xd441a9874f00b6 0x19c458488551432))) (q (q (w 0x387447c88f30c02 0x1da41b787c30dba 0x28943448a170ea6 0x9763a7805b01e2) (w 0x285c184868f13f5 0x21963a28a1a8d1f 0x223e3a7805b0886 0x3c451286890ec5)) (q (w 0x11e23b1c74f00b6 0x1d8c460888316e2 0x16c0788a250d12 0x14742bc888f0e9e) (w 0x287c0788a25052e 0x288412e8a291c52 0xa641ef83e9142a 0x28ac0d8878d075e))))) (q (q (q (q (w 0x156c02d874f0e9a 0x6c614c874f00b6 0x976710875309e9 0x6c607882990362) (w 0x1f0c27ac6210f2d 0x6c43a68a2b0ea6 0x1d3c02d80f107fa 0x15e40698bf88ab7)) (q (w 0x1d343c88a2a81a7 0x1d8e3a7805b0362 0xa5412e455b8ab6 0x1b343678a230d8a) (w 0x1b1212eca21144a 0x119434282950ef2 0x22ae4868406911f 0x99c3ef8d8718be))) (q (q (w 0x23a4476882111b6 0x2192133c2a711c6 0x288c13387570ade 0x9fc4a78917111e) (w 0x18145108c9d143a 0x34c50c81b10f2e 0x156c3ce8a1f04ba 0x1a5c18982a70ec6)) (q (w 0x28ac0788a2513c2 0x34e3a6874f00b6 0x27ec66c82951011 0x286c2b785c70296) (w 0x18140698a150e8a 0x156c3ce8797143e 0x253c48b83130ec6 0x6c464e8a1d04fe)))) (q (q (q (w 0x28944f0874d1456 0x34e3a7805b01e2 0xe2c50a882906a5 0x2c417882d706ce) (w 0x111421e87d90eae 0x253c4c689170ade 0x215459e85c9176e 0x180433981cd11e6)) (q (w 0x28a436e8ca511f2 0x28943a68a2b15ba 0x16c3a78a2101e2 0x75c0e889fb0d36) (w 0x23e43008673185a 0x1a5c51086dd194a 0x28a40788a2513c2 0x16c3a68a2b15ba))) (q (q (w 0x22d4715414b8e9e 0x17240788a2511d6 0x28ac0d88c9d143a 0x97602d874f0e9a) (w 0x287a133c14f103d 0x6c464e8a1d0296 0x1d3451580d3142e 0x285c6ea874f00b6)) (q (w 0x1d3c02d8a2b01a6 0x28aa069c1b10e9a 0x16c0d8874d09ea 0x15bc34d414b8e9e) (w 0x2cf46db875713f6 0x3c451286970c02 0xf3a27ac74f00b6 0xd3443043cf90c6)))))) (q (q (q (q (q (w 0x19042d5840902f2 0x9fc4a7898d0c7a 0x28ac0d88c9d143a 0xa9c18980d30e9a) (w 0x52c50f851513c2 0x1d3c02d80f1144a 0x1dc6c383ce869b 0x26a1e7c51519da)) (q (w 0xed4204864502b2 0x36dc0eb83cf033a 0x1d5c4718b430ce6 0x236462f851b069a) (w 0x13d443488a51162 0x253c4c689170d9e 0x1a5c64e8a1d04fe 0xc4c0a58a1f01a6))) (q (q (w 0x3c451289e1054e 0x6c43cb86050ed2 0x1d343a7805b1456 0x26e3a7805b1442) (w 0x19fc34284650d61 0x288c3bc86c5052a 0x52c3a987c30136 0x1d3c02d80f107fa)) (q (w 0x6c43a68a2b0f22 0xf3204dc74f00b6 0x5e40acc07710c6 0x26342d485ab0946) (w 0x1724069827f129e 0x26c50b8add1452 0x327450e814b143e 0x1d3c3a68a2b0362)))) (q (q (q (w 0x384c0ac417980b6 0xa54365415982fe 0x286451184650d0a 0x16a46198179093e) (w 0x236c40988b502b2 0x329447d88f311fa 0x1a5c13f894f131a 0x3c451280d313c2)) (q (w 0x285c56e8a290b92 0x28740a58a1f0136 0x1d3451581b1193a 0x2882069c05b0e9e) (w 0x28a406981598dba 0x289404d8a1715ba 0x1d3c02d8a2b01e2 0x30e4619409b8e9a))) (q (q (w 0x181450f85c9194a 0x327450e87971baa 0x1b745848a190362 0x7fc5108add1452) (w 0x28943a68a2b0136 0x34e3a7805b01e2 0x9745db868f0ead 0x6c464e8a1d0b92)) (q (w 0x28940698a210d12 0x52c50f857901e2 0x26c0ff8b091432 0x1d3c02d874d1456) (w 0xc243a389fa82f3 0x171c432417f942e 0x23ac45a864304bb 0x5e4514817f0eae))))) (q (q (q (q (w 0x14742bc87970c0a 0x2864069814b143e 0x7fc51086891612 0x6c464e8a1d0136) (w 0x3c4512874d1456 0x1f9a04dc74f00b6 0xfc2069c1a3034a 0x97450e8c891892)) (q (w 0x100c32583670b8a 0x1e5c10583af01a6 0x1a1433e881b0d62 0x1b8451184591452) (w 0x120436686dd0dbe 0x1d4c3388be508f2 0x263448b874d1456 0x2d0c28e846f0136))) (q (q (w 0x22d4474888111c6 0x1d5c47687df11d6 0x289434a8a170af2 0x52e3a7805b01e2) (w 0x28a20bcc6dd0ea9 0x1d243a289fb1596 0x3ac5a7417982f2 0x5fe2b0856308da)) (q (w 0x52c22181791435 0x285c3ab88e3165e 0x16c0788a250d2a 0x28a20a5c5790e9e) (w 0x1d2450d89150e8e 0x28940a5830913f6 0x16c3a78a1701e2 0x52e3a7805b1442)))) (q (q (q (w 0xebc2c885fd1389 0x14442188797092a 0x238c5a18c5f0ce2 0x7bc10c803d1036) (w 0x119446d8a210d0a 0x1d5c47487db054e 0x202c50d856f0626 0x28ac04d814b1432)) (q (w 0x278434b8a170e9a 0x1d3c02d80f1144a 0x1b3c3628a22807b 0x8240e4803d0d9a) (w 0x3c45128a210d0a 0x26c0a58a1908ca 0x2d4201ec74f00b6 0x286401e81798d4e))) (q (q (w 0xf63a7805b0296 0x2f1436e8e291451 0x28ac31080f1144a 0x52e02d874d0e9e) (w 0x287c3108e6f0ac1 0x16c3a6874f1456 0x393c2c685608363 0x52c57288e90eae)) (q (w 0x1d345158a1f0c42 0x15cc0788a250d2a 0x16c01e81b11436 0x162450c8a210e9e) (w 0x86601e8a1f0ac2 0x17142e685bd1439 0x1d5c5ed8ce884bb 0x1db450c88f9167a))))))) (q (q (q (q (q (q (w 0x15ac47a825d18b6 0x28a451086dd0d12 0x1d34515821915ba 0x2862184c0f1144a) (w 0x16342c88a1f122a 0xd341848568869b 0x86456e8a291442 0x3c4512874d1456)) (q (w 0x316c51042198ac2 0x15cc0788a2504ba 0x22dc0c484651432 0x97604d821908da) (w 0x32cc56e803d143d 0x28ac0c7825d1452 0x86423688b70e9a 0x52c510425d8136))) (q (q (w 0x393c3ab88e31686 0x1d343cb8a2a8297 0x158c2c6814a8613 0x119450c85730d2a) (w 0x287c0788a2504ba 0x28ac18483e1007a 0x86423688b70e9a 0x18d445b414b8136)) (q (w 0x16c447c42198c66 0x27ec50e830f194a 0x1b742a687490b7a 0x271447a8a291442) (w 0x15a401e858715ba 0x22dc23681b10ac2 0x286c5fa8a190d2a 0x1d3451582190296)))) (q (q (q (w 0x6c60788a250136 0xf601e83e10f2d 0x27143d5830318c5 0x287c737817f0f1e) (w 0x1a5447c8b3d007a 0x52c50d8bf51432 0x26c3a68a2b0432 0xf60d880f1144a)) (q (w 0x4fc50f85c91439 0x28541f0835f1baa 0x1dbc02e8a1706ce 0x1b7401e8acd0eda) (w 0x1d143a48a2913f6 0x52c50d80f1144a 0x26c3a68a2b0432 0x16c3a78a210362))) (q (q (w 0x24dc63885c0807b 0x26e3dd8dc280b7 0x187c078c00f0299 0xf14560414b8c46) (w 0xc1410b414d8786 0x1a41d541b183b2 0xa641fc421980ce 0x1dac65f8c4684bb)) (q (w 0x23ba181c6c50dde 0x1b0a184c06b096e 0xf4507434d89d6 0x29142e98a488787) (w 0x2aaa1e2cacb0eda 0x1a8c02643cd807a 0x29dc3a68a72879f 0x2abc3a68aaa89eb))))) (q (q (q (q (w 0x15ce2e98a868ab7 0x16ea2bccc1113a5 0x123c2b045b18c52 0x12bc31ec4510bfb) (w 0x16c428485b9002e 0xf455645b1926e 0x18f6284863c8c83 0x15822b9c57314d9)) (q (w 0x2d5a347c48f0906 0x365c4eb469787ba 0x28ec5278a0d1516 0x1661ba80588d37) (w 0x16fa0afc15f0285 0x1323a6c1930316 0x336c007474f802e 0x1d8e3dd87388eab))) (q (q (w 0x120c5d1874d0ea9 0x1b123a7c5b10e9e 0x260c5284755852e 0x2a5c4fa8a9f0ef3) (w 0x1b3c55347e7954a 0xfac00748099542 0x9340e5480b87d2 0x207e3a88a269037)) (q (w 0x218e3208861807a 0x2882432cce51559 0x202454c488f8ea2 0x50c02d480992b6) (w 0x5c009845100ce 0x120c66d48cd810a 0x31240078755119a 0xf8c43148cd8b62)))) (q (q (q (w 0x16c4624800f07d2 0x2aec56645b1919a 0x284c5548a5512ee 0x1d042d848cd9536) (w 0x10a402645b18e9e 0x138c39c474f8906 0x122c271845691c7 0x115c00a894091d3)) (q (w 0x256c3b748eb809a 0x2a846d38aa691db 0x1d3c34248f79532 0x2ac0af49098532) (w 0x24363d8873882bf 0x2a4248bc03d1141 0x299c5578aa9122a 0x2ada48eca9b14ee))) (q (q (w 0xbcc52849379562 0x355249bc937144e 0x2506006893b807a 0x2e8c3a685bb0c52) (w 0x25be5d185ba92cf 0xf3c4bbc6290021 0x259c4b78ba30e9a 0x1d363528e44879f)) (q (w 0x18f21e7c909079d 0x16ec63884dd0856 0x122c271853289bb 0x18f64ad83708917) (w 0x1372484c4290d09 0xdc450744dd8c56 0xf344ad803d147a 0xec0568b2112cf)))))) (q (q (q (q (q (w 0x47435886850852 0x22463885ba92df 0x1ce43a087be9317 0x262c04486170916) (w 0x312426e83f70526 0x2345074ab1879e 0x120c4b74ab7947a 0x2ac43a0805b0d0a)) (q (w 0xebc1fb83f30532 0x13741e78c490b62 0x2ac645d8e8092df 0x2d3c07984670075) (w 0x2ac2233c5630ac2 0x1592558cc4907b2 0x2afe31488bb169e 0xf6431485851281))) (q (q (w 0xf645588ad5957e 0x25bc1e78c490b62 0x1ce43db88629563 0xfec04482930916) (w 0x25bc26e8c491562 0xfec30b898a95b3 0x13746248ad91562 0x18f631e8a0e9317)) (q (w 0x2a9450786cf00b9 0x2a5c51e8a9f1556 0x4743a489669563 0x2fd42c28da30b7e) (w 0xf6462483af08ce 0x2b561ec8ad492cf 0x27f256ccb451a71 0x312456a4add97a2)))) (q (q (q (w 0x262c3a0886312ce 0xf3c2d884dd12de 0x20a26ec3cf0e8a 0x24ea4b3cc710856) (w 0x24ee1f187410c52 0x2024b7c62b0b75 0x25bc1fc825d1212 0x259c2dd8c491276)) (q (w 0x13742d8805b0282 0x1d4445b43cf879e 0xf441eb862901e2 0x259c2dd83cf07a6) (w 0x312426e805b0282 0x2241f843cf8b62 0x44c170811a89bb 0x22de1b4835285c3))) (q (q (w 0x16fa484c3531479 0x18f451e45bf9782 0x24ee6b18a128c7b 0x15a42b0859311e9) (w 0x342858db092cf 0x262e5d186c292df 0x1a1256ac755079d 0x1f1c008800d0076)) (q (w 0x16c41e78c4915a6 0x368c3614aef95aa 0x2c342478abe961b 0x2b542d883cf1892) (w 0x2afc23383fa957f 0x262c6248aef0a9e 0x119e56a85b1079e 0x1f2a2a7cca30019))))) (q (q (q (q (w 0x262c1e747cb9676 0x2b9c70b802a957f 0x2bbe2d883cf08ce 0x1b22594c7c70d09) (w 0x368c2e08b3186b6 0x112c4b788e09677 0xf3c2d88b3b091e 0x31242338aef15aa)) (q (w 0x62c0a143cf957e 0x1db447b446782c6 0x115a2d8cb43165e 0x13a43a785fd8bfa) (w 0xa6434248f7879e 0x23dc0c98977157f 0x23de1e785390e9e 0x2a92486c2bb1219))) (q (q (w 0x2b5654b8aab176e 0x21c0c58c710b85 0x119e23385c295df 0xfea2d8c8090b61) (w 0xf456a43fb8112 0xf3c2a888f695ab 0x28dc4188a4a879f 0x33f44af8a5091ef)) (q (w 0xdd41b789fe92bf 0x311440283509677 0x1fa59fc375167b 0x2d160c7818b015e) (w 0xfea5aacc531471 0x314c50543fb810e 0x1aa5abcc45141a 0x12fc2334b658bce)))) (q (q (q (w 0x31145074467802a 0x2cec59e4b6d947a 0x2bbe0c98aee967b 0x2fd441c8629169d) (w 0x2dc634f845696df 0x2822364c24b0d91 0x396a5b9ca2105f2 0x1a8c22b4b9d87c6)) (q (w 0x1dc45de8c82978b 0xf3c64e48f791ee 0x2f76006814297a3 0x294a5f1c2b70e71) (w 0x16ea5f2ca3f076e 0x30a66d1845109d2 0x352451b4c338d3e 0x31662c08b46989b))) (q (q (w 0x294450786d31755 0x2a7c53189f51556 0x28a2631ca3d152e 0x15c45394c838ea2) (w 0x244a644ca8d13b2 0x63443182ef040e 0x1340338c731782 0xf3c34f8da308a2)) (q (w 0xbba489cc3317a2 0xadc3b14bd1840e 0x31ce0c6815e9867 0x1702651cd4300fd) (w 0x1aa639c5bb18e6 0x328e099813d1946 0x1b12659c69f1619 0x6bc49c4cd39c4e)))))))) (q (q (q (q (q (q (w 0x28b41de8a1499b3 0x3396102886299bb 0x33a62b280f310c5 0x1de654b877913e9) (w 0x19c2e08bc10ac9 0xf0a67ac4551746 0x185c2b04cfd926e 0x345634786b09a0b)) (q (w 0x2dbc0568cdb006d 0x16c68a818d1072 0x1ac4241848f19ea 0x154429c4b6f9226) (w 0x34560ff868499eb 0x218a68bc68f1851 0x19c4bd8629087e 0x16c353818d08a2))) (q (q (w 0x2dbc64e8d1719ea 0x71a21fc3cf19ea 0x2d3c3628685048a 0x33242b088390c5a) (w 0x1ac424784831316 0x2c3241cc43f1226 0x1b7402e49138d4e 0x2c3609e807e9317)) (q (w 0x2832122c2450d89 0x6ea5b7ca3b188a 0x345e19081170672 0x20e268cc1e10395) (w 0x20221fc43f1226 0x914035483999a6 0xbe418789c49227 0x35261d88a44861f)))) (q (q (q (w 0x336e42f8cdb0055 0x7726a4cd491435 0x58466241dd992a 0x33161bf8a2c992b) (w 0x244e00681371225 0xd541a982890481 0xd3c42a887a8483 0xd3e71381ca8513)) (q (w 0x8a66e382290831 0x28fc51a85d31461 0x21ee6ad8a4086ab 0x1a3a6acc0ad006d) (w 0x1b4438f468f8c2e 0x28bc1db8a429ab7 0x3a60748b4e9abb 0x331659d8cc513f9))) (q (q (w 0x2cec4fe8bbf1459 0x174c5454d618ee2 0x2aec3384d63954e 0x35ce0ec80449ad3) (w 0x13202cc6dd00b1 0x10fc6bbc6a30e82 0x16fe2df8562887f 0x57a6bcc3751b35)) (q (w 0x31cc02d8c71010e 0x27846858a1698e7 0x81c1734d7f944a 0x206e40d800e9b4f) (w 0xd726e1c7031449 0x80c126881b05aa 0x72434242d5801e 0xb526e5c13f06ca))))) (q (q (q (q (w 0x245c6e585610c52 0x10fc1e78ba31b62 0x174c53742d58e9e 0x13435182d49b97) (w 0xb54247804c85ab 0x1b4c52642d58a72 0x1d2416a4dd59496 0x377e129836485ab)) (q (w 0x29c26f2c37f196d 0x1c0c5574d639ac6 0x91c0e54df3954e 0x38463178cda9bff) (w 0x206e40d8203001d 0x38440148e2b8c52 0x36c46c085bb03da 0x2e8c3a780690d4e))) (q (q (w 0x10fc16a8455009a 0x9dc6728dfe8e9f 0x113c035824706ba 0x91e02d81390d62) (w 0x206c1138c8f10c5 0x1a9c61481fb1ce2 0x50464e8029048e 0xf3c3a7805b027e)) (q (w 0x7b47154029887e 0x36c448b845100d2 0x368c6c082d50d42 0x10fc014869f1852) (w 0x6442aa80ae8053 0x5046d8896f1746 0x123c2418561122e 0xa421f8e230d62)))) (q (q (q (w 0x368c6d8891680b7 0x16e21f805b0d4e 0x3c113c13f06c9 0x388c659805b04a6) (w 0x10fc1e780291992 0x16e0d181f48053 0x19c2014cd770051 0x1e8463e41f59ada)) (q (w 0x90c471806a848f 0x11463a88a2285ab 0xd72241c5070e71 0x123e008848304d2) (w 0x123c15882d504f9 0x1d3e1048e708aab 0x238e39c82910d09 0x1ac226c44d0e95))) (q (q (w 0x155600b81e90aaa 0x9cc14d820710c5 0x18a4008835900d6 0x4e435083cf0aaa) (w 0xa42158d810b82 0x138c5f183ac922f 0x18a4008891700d2 0x360409c83cf0aaa)) (q (w 0x1a84014842b0b82 0x5c24782568aab 0x123c14782d4891f 0xafc24142d586ba) (w 0xc044f244838022 0x120a180cab505fe 0xe4c1c584e311c6 0x1a842aa82d5197e)))))) (q (q (q (w 0x4e46c08429079e 0xa421586c30b82 0x123e121897685ab 0x5c0f4806b04fa) (w 0x1d2422b4555889a 0x289c1de8a50922f 0x25be14a8684877b 0x245c0348ab584ae)) (q (w 0x5c1e7855506ba 0x1a7c39781390852 0x185c3df45558d42 0x11362268e250e5f) (w 0x1554226838b0e5d 0x1b0c6c085c105aa 0x233216ac0290856 0x2b94211444d9346))) (q (q (w 0x268c33885af14a2 0xf44318a970036 0xf3c343844b0d62 0x108e218855b1012) (w 0x90c3a58cbf06b9 0x18a400883cf00d6 0x1d2c4d188628aab 0x108c2aa84490d62)) (w 0x4e46c083cf05aa 0xa421586c30b82 0x2d58c56 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089733908562725355524),(3,999919526484476058),(4,1121528812863496361),(5,30528623955072463600427033),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,11363649243757330849812),(13,106115422937257),(18,2048711556803578913924463196241926),(19,2048733840631423137338152290746374),(20,8707912662465063198914),(21,13020446866),(25,99139296414993015154343943),(26,13423149193),(27,106663500767378),(28,106663836401810),(29,109414427410578),(30,121),(32,71637525624150771287539875),(33,145140366901257),(34,4612100382032457539620),(36,11275534473),(37,13423018121),(38,116561655931074),(43,15089778950057228369924),(44,2535581006341135157495995430248489),(45,53175285961244032673358975059657818141),(46,1711436585125765173),(47,1008927823371681944),(48,102266259726501),(49,93091900048575592447320089),(53,13691617436),(59,14942214005766452543494),(60,14056981969857986076708),(61,96718677764131257345040425),(62,11363577188362450542617),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,9482639885863357194394),(70,4612172439626495467540),(75,100617462005913),(76,9445818463005819003055),(77,72846082657525256110481568),(78,94569476980901),(80,900803496478711893),(82,91270337978514),(83,104465886920866),(84,279806791481548311084377907225),(98,10182981046451145187346),(99,109414360539319),(105,1967581918086851471303006681636868),(106,98966449619093),(107,954848893111279762),(108,13355991186),(109,954862087519248530),(110,954862087519273109),(113,693273021504083733080027897864),(114,140200082071727),(116,927842140230459543),(120,1144027566728003710),(123,819742003801809042),(126,140754602696891),(130,855785096552456355),(132,17114579127),(136,113262651236535),(149,856739739850376759401481732117),(150,17614096474918247351157474233877225490),(163,113262516986039),(165,1144038015376932990),(166,118477608298068373619736582),(168,11806208975238511067165),(170,109414226288823),(172,819723859242360886),(173,1393950400817067627923708945881330515504578564),(175,102265185853589),(186,140204712927439),(187,12986944728738130665545),(188,1646761),(191,122060287623321),(192,123156108107928),(211,10625612834976808796184),(212,10625756950164884652056),(216,732891939054790169103742320648),(219,864795043109781656),(220,1008894837821505688),(221,1008911880453079196),(223,13134568226422339723299),(225,1878024136908111907),(227,102266125508775),(238,1541591888941272553707278082113540),(239,10773348923201055662114),(242,98967523492005),(243,94569275629730),(244,98967322140834),(245,98967590576290),(246,98967590600869),(249,1324083581899038754),(250,4612172464368527114300),(251,1324087980348203042),(260,819750800968704162),(262,1359977),(263,851282594758877330),(268,1135019818724311220),(273,1117024662406611129),(275,986392784549527711),(276,348491351827688466473360792531717449916576),(288,777516413555760094552778883098),(290,129758144094381),(291,1148554810351902895),(298,860289794953273506),(301,122060086567113),(302,9371810785588482990238),(303,14020939695025891532845),(305,96718677547956825762471968),(307,193137990638882247014325854214),(321,123708011634841),(322,129758144192675),(324,12138236856667090534426),(326,311994441502471184922318077958),(340,11215908654132681343016),(341,106390158162085375443140688),(342,11216124835161333678124),(351,864788446912544936),(352,1080961229026328744),(353,1080969475564880044),(361,1715905546915635226),(362,5111781309714927039876205129539771),(368,65289041739672835490742408),(384,864791195288543289),(385,8892389109849510027434),(388,1085496717510803612),(391,819738703185780789),(400,64382716206256697879199880),(407,16118471665027722502496899308154044420),(422,129207449002186),(423,8670897547437199876254),(426,9298167936026860560442),(440,4612172441275964235802),(443,1711436585461309485),(452,11363487116369903132708),(459,869298094726373530),(462,112163139592373),(464,139101912703165),(465,8560118013149794607240),(467,139101912670389),(478,9150449851752474673215),(481,16644472884),(482,114856217959603475984515125),(486,16913465468),(487,1062977619862528191),(505,1144019871287689398),(506,104465886896278),(509,1144028117624897718),(519,37782916828106973918961705),(531,1896056129751384131),(538,115154353575222151848828969),(540,254427066361588396300845661517396213053130167845699588),(543,8707912661913830965434),(547,1004407182790615206),(550,345766766378106300015280881795181119864900),(552,128655075303530),(553,1080987069898670280),(554,116561924366530),(555,116561924391109),(557,179225227747394),(558,179225630400578),(563,71032583252144118314819770),(574,122608298680495),(577,42540184510206891337731978089643442334),(579,71334740848004541286244489),(580,14020088496006164389941),(581,1049461872507076805),(583,67405694995724604559155358),(598,999912930488664259),(615,995399983804268701),(617,70730388551099426396192927),(618,8053882932),(620,128452353245149422426865732),(622,7637816842660053696670),(627,1153054011328929968),(633,1139541013624758459),(634,139654621462612),(637,11363757335096324431908),(639,34156213169750180115161129),(640,130568047225458517709766726),(649,140202833535135),(651,69792339663148629916429328440216387588),(652,140204713058529),(655,12396644407632502292552),(656,14462751801482010001480),(657,1597606),(658,139104127639708),(665,1008921229322191048),(666,1080978823360118984),(667,1080987069898670284),(668,121510263562434),(670,7221300421399992418324907028815908),(671,106115154436243),(676,2793753),(679,71032583247640517277892755),(685,139654890193020),(686,860287595661549730),(697,1008922873152962653),(700,45943793281787630782521397),(728,126039814934830801486577732),(735,67103500542411430606356636),(744,118780540864369113610452996),(750,1711436583582269469),(751,1947341606001797778061369811271684),(766,8597182654027851677893),(767,129205301231772),(768,3449189),(797,2039860),(798,5030631863653494694638757029068826),(799,30528955996465790372356121),(800,17047683198),(808,633893310419711282147162030256),(814,633898146602654643770208157857),(828,1603340847951945733),(832,127556637876387),(839,1049462422933938373),(843,631425591512845709467268407479),(845,4868332960049303093139618782683198),(854,77380144848943669944123561),(868,1062978718233223341),(882,15101313225),(885,2271899778577775211282198008299524),(889,139103053766828),(890,139104396091548),(893,138554573168874),(894,129205368479914),(905,113261375971486),(913,111225861386504544165683241),(916,72846525401904322818277536),(918,596757527166580597898155270304),(934,9187527996284400418978),(935,8228180202064562159778),(938,129758144225455),(945,8892393616749081665712),(949,132507057873052),(955,14020088499304699224117),(956,614076294123568150447718752324),(970,1148550411030372542),(994,14351864145614343290884),(995,113262516822174),(996,14499438098204019703812),(997,113945723119687133609558057),(998,14647012050793696116740),(999,1703885825068828578298268649308164),(1000,14942159955973048942596),(1001,14794631044877875544068),(1002,15089787958356128956422),(1003,37783101322573159686963280),(1004,1896066026564132884),(1005,3481897),(1006,3514709),(1007,3547457),(1008,11806208973589176557600),(1010,101167352062105),(1011,614090803668666504092473819204),(1012,14315015698961427202052),(1013,14499483139698522718212),(1014,14610163604140780027908),(1015,14794640053176776130566),(1016,14942204997467551956996),(1017,4828646273487268707177574572442548048733716484),(1018,14351918195407746891782),(1019,1582216129875072045039775274549252),(1020,14610172612439680614406),(1021,1896029738250698771),(1022,1932084926770348099),(1023,139103322218668),(1024,129661279064764051601571908),(1025,3121433),(1026,3121467),(1028,138554573144173),(1029,1148531167496462499),(1031,3449113),(1032,3514649),(1033,3383643),(1035,107598382910851810100584484),(1036,3416379),(1037,927844338582708382),(1039,136351656697976),(1040,3416411),(1041,3252517),(1042,17181958239),(1044,15121510078609214046209153087049875460),(1045,15570583698),(1047,3449129),(1048,1711436584052072507),(1049,3547433),(1050,3186987),(1051,15570755759),(1052,71335294254825952408486034),(1054,860274950338150547),(1059,959351393294139539),(1060,3449141),(1063,3547445),(1064,3449143),(1066,3383611),(1067,1116993324109987880),(1069,1711436584656052269),(1070,100063880609846),(1071,13825851550),(1072,16644489343),(1073,17047683254),(1074,139654621216894),(1078,70730351788226115544826010),(1079,873790697559441448),(1080,106663500726372),(1081,873787398353469464),(1082,106389051217824414873919509),(1084,12064521930267762491398),(1085,9371810782839703584831),(1087,3449161),(1088,3481929),(1089,3514697),(1090,13490380969),(1091,873797294629208116),(1093,900826588974825544),(1094,16174735529),(1095,12214853732),(1099,1878051628054650948),(1100,3449173),(1102,26599504284292136235868180),(1103,16711606441),(1104,1116999371088609400),(1105,1008912980031717472),(1107,981901275388715101),(1109,29231292870764793461572785248373097691872525074436),(1110,2892123),(1113,127556839129246),(1114,3514721),(1115,11584848046354197815322),(1117,109413085233310),(1118,1715930838636208164),(1119,2924885),(1122,15571083471),(1123,3416427),(1125,3481963),(1127,3187055),(1128,616566682197683740852770996277),(1129,4056932568687735245241479412228150),(1133,3481969),(1134,954869784503271508),(1135,1139516821147672730),(1136,118760276246674),(1137,9445818463005819060399),(1138,30528513220560428238020649),(1139,13134568226422339772457),(1140,128107333427397),(1141,7822320315492702863515),(1142,1711499815500619836),(1143,132506923384988),(1144,15772237997),(1146,100065961246871),(1147,14020579443897663463516),(1152,3383679),(1153,11363649248705603084329),(1155,93091900251240875556249641),(1156,94909827262544455701856282),(1157,129205368479907),(1158,9335137998563561709741),(1159,1085496715363246236),(1161,584378731015203607185213055123),(1162,4612194980717128228937),(1164,896316942838980766),(1165,732891939054790170753278222374),(1166,76776087785529172307804286),(1167,1013432523383169186),(1168,18776927656597554358921924727409786884),(1170,1135039063264952522),(1171,34156213174253781890277449),(1173,106389051217824416216391709),(1175,309519166034519324153791086633),(1177,1589821251902939156),(1179,9150449851756030926901),(1180,72846082657525255842046112),(1181,9372026982009962094644),(1182,140754602696879),(1183,13134563722822712467501),(1184,136353267695774),(1186,4612172440176251281428),(1188,37783101282013821784203305),(1190,13134550210372683980836),(1192,129758144110765),(1193,1080993115064877224),(1195,104465954168979),(1197,131957099831405),(1199,74960485185585412803067961),(1201,136347026006057),(1203,1121518366294982811),(1205,1117015866313211993),(1207,13288988843),(1209,102266796236858),(1211,1004423126514516126),(1213,1004404981955256466),(1215,1144042956669296749),(1217,38387564218865824685367337),(1219,14020507397294648033377),(1221,14020088508101865988149),(1223,122060287697055),(1225,17181958369),(1227,108864470442135),(1229,17114800353),(1231,1135020367473262716),(1233,104465887043753),(1235,122060287893705),(1237,140754602614959),(1239,9298023808193998979221),(1241,129205368479919),(1243,693275741697948407379888644118),(1245,855785096552505513),(1247,29319919527918514207105049),(1368,940910601334190783687191593080),(1369,6715371514092491055158),(1370,1053951175999971490),(1371,614074481177551579073395228692),(1372,118760544854169),(1373,3121509),(1374,140204712665263),(1375,13289119919),(1376,14462598659850004201478),(1377,1582191371073917402547305542893572),(1378,986402131136774339),(1379,8265042120479133573189),(1380,1116998264529788969),(1381,1711436585125814325),(1382,14020088508101866037301),(1383,7121289991998452179101),(1384,1148538865957069002),(1385,1148547112361484495),(1386,9298276037805577306180),(1387,1062978719374139562),(1388,883920623368058781716325933081),(1389,140754602696863),(1390,837768498012176421),(1391,13134644787616005333065),(1392,1878051628054650900),(1393,14899789913),(1394,3481957),(1395,999920078253678739),(1396,77380144830929270830645416),(1397,17114292383),(1398,8264952076524132671509),(1399,1053962722549948575),(1400,140204713058526),(1401,1067474072664383642),(1402,140204444623070),(1403,3383659),(1404,3121515),(1405,633898146565729629324275220641),(1406,13355951676603929239594),(1407,129206173786275),(1408,106663500832919),(1409,136904097570966),(1410,13134550210373489336356),(1411,11363757331797856657444),(1412,13490266278),(1413,122060287500441),(1414,986394981894971547),(1415,1711436584387829820),(1416,140202431004822),(1417,9298167941526634266821),(1418,2924853),(1419,3416405),(1420,77380587593334832353779905),(1421,76171182081805395611517137),(1422,855787295844196515),(1423,15570690217),(1424,100617462030486),(1425,16174669993),(1426,75264524646595421894131848),(1427,1013431976647631002),(1428,113262986780830),(1429,869299193969549462),(1430,1148524020402397338),(1431,3416445),(1432,8707921659766834159771),(1433,14899765398),(1434,129207314800794),(1435,864791192536604731),(1436,77380144799411771899814089),(1437,864790092890742843),(1438,475423381359569067556051787818),(1439,4612100383681926307882),(1440,1896072624506175524),(1441,3416421),(1442,873803341943267476),(1443,123709756735638),(1444,3416373),(1445,2629941),(1446,1008926177526521949),(1447,113261375897751),(1448,1900745),(1449,17181958351),(1450,114856586777354525418946618),(1451,114856808354486429422420027),(1452,15570755753),(1453,869297544769233046),(1454,3121493),(1455,3121461),(1456,140202632208543),(1457,169882935853116),(1458,1013431426891743404),(1459,986392784549527699),(1460,13490380953),(1461,6715425557287482589209),(1462,114857103286218826661691484),(1463,114856808138313647308800092),(1464,1085495617529675973),(1465,819754096348921913),(1466,1622055),(1467,15348127970173423124512),(1468,76473450290568017609162921),(1469,9445818463005818880169),(1470,16174882982),(1471,9445818456959310561487),(1472,117111277166742),(1473,99136086627477145067790406),(1474,58337681405927365620793497),(1475,9445818460806728720560),(1476,1148550411030372527),(1477,76472749431393404698706078),(1478,131954818482281),(1479,1974473),(1480,1144024264971460649),(1481,114855037223830736052527196),(1482,77077212219594732180193438),(1483,96718677692073663307112473),(1484,1900739),(1485,1900751),(1486,579413671530262612657850040474),(1487,15570690211),(1488,8560158545546440941704),(1489,14228742341),(1490,3187019),(1491,11363649259700249501721),(1492,14093884489946221781051),(1493,32644723700696387932299305),(1494,32644834507272614469509145),(1495,562164749229097569010686127702842412154884),(1496,267426484283631322373177286724),(1497,13134590746069744394313),(1498,196271215050844),(1499,4612194982366664163396),(1500,32644834507274265884696596),(1501,11363577191111565156377),(1502,1711436585059000412),(1503,1711436584052072501),(1504,102265051635863),(1505,2292179710789748355117882213310489),(1506,1121524414548639941),(1507,12544182333623511719961),(1508,9298167940976408625325),(1509,8191340768108593004690),(1510,106115624263849),(1511,7084410014100092207255),(1512,104465886994582),(1513,1053963822665654466),(1514,123159329726664),(1515,864788446912536744),(1516,104465886945430),(1517,13490503849),(1518,7600896323567142273179),(1519,11806208971939237896224),(1520,4612194980716792586308),(1522,9298023806541174374463),(1523,1481743658012942404),(1524,1711436585059000380),(1525,13134563722822712729677),(1526,1711436585126076501),(1527,5192891137763953309664745130393800),(1528,13134568226422340034633),(1529,130306960498860),(1530,14899912905),(1531,4612194980716792586276),(1532,111225344855152483302449200),(1533,111225344864161882050404425),(1534,77380144848956865627381960),(1535,15571083455),(1536,70730351792736862132076738),(1537,70730351788226115544473747),(1538,13289054371),(1539,106389051217824415880568857),(1540,136904298971334),(1541,12544240884268300673097),(1542,17114734817),(1543,111225344864161882050142249),(1544,4612122914324849532953),(1545,106389051217826615239647257),(1546,1891580569146892341),(1547,120407194763411),(1548,4612100385330790957081),(1549,9187528011130492125392),(1550,140204713124062),(1551,1013416031312617608),(1552,30528513220557679190515753),(1553,75263602169766953224446100),(1554,106389641527148872808964169),(1555,11363577186163292930073),(1556,999919527222878402),(1557,15772237933),(1558,13134568226422339837993),(1559,117111277412505),(1560,1715904447135522836),(1561,8892393616749081665711),(1562,96718677764131257546375213),(1563,1067476271016558792),(1564,3121505),(1565,130870057148278909912252424),(1566,140204444491998),(1567,6641602579141110317219),(1568,7969952807728964640915),(1569,16174620838),(1570,1711436584052023349),(1571,986391685037899933),(1572,120960977461407),(1573,4612181473217049231402),(1574,864793391560163391),(1575,4612100396326712680473),(1576,70730351788226115544768659),(1577,1711436585461702748),(1578,102762421323924269040869396),(1579,1715922041469313092),(1580,123709756711062),(1581,37783101282031965873807433),(1582,16711491750),(1583,111225344855152482161532969),(1584,1481734860846047300),(1585,5111781309109246505329742948139128),(1586,15570641059),(1587,7637866384454172639403),(1588,119860459299015),(1589,3023169),(1590,31435797966662797806305316),(1591,77078319276470423518953659),(1592,128656686538949),(1593,8634067138823836876949),(1594,9408956492909703970936),(1595,257522057127387094765193830441),(1596,257522056942901639629588832297),(1597,12544240887017348177993),(1598,140754602647727),(1599,267426484283590779530163814408),(1600,106115154305177),(1601,138550679953532),(1602,1153058407294771353),(1603,9371950397727291424942),(1604,9150593983434902667353),(1605,1117024662406611112),(1606,111225344864161881848815657),(1607,104465954169001),(1608,3121521),(1609,37783101322573159686864956),(1610,9445602264933326889115),(1611,8892375602350102421680),(1612,9445854480807251869865),(1613,37783101322570960462118960),(1614,17114554558),(1615,1058450378654703779),(1616,954869236425367636),(1617,71335294313378246397517979),(1618,1711436585126076507),(1619,855787295844130979),(1620,116560313409685),(1621,8634085152667758051421),(1622,1058450378654703791),(1623,1541621601013594069809542570573828),(1624,77379554359468630784475293),(1626,123709890928812),(1627,1711436585461702716),(1628,11363757330148387692569),(1629,1711436584387518493),(1630,122059751022794),(1631,112162871140533),(1632,77380144799411771899748512),(1633,122608164495519),(1634,864793395117137981),(1635,65289410679062857581273236),(1636,129758144454863),(1637,1695910),(1638,76170591772478738653487284),(1639,96717644530288698296016921),(1640,954870333856481429),(1641,1062978718501462174),(1642,121508518387863),(1643,13355951676603929239626),(1644,72846082657525255842046111),(1645,927850387909886098),(1646,7084387493899240202298),(1647,9371954915616207380573),(1648,457394001761455872600189615078820624539673),(1649,9445818463007429632169),(1651,1053942376752324662),(1652,1144050659291086995),(1653,1116999372430917778),(1654,2292152470062705267505270049783812),(1655,9408839397119228428474),(1656,96718677547955176495046704),(1657,8560293671679284551816),(1658,14832672962),(1659,9150593986731625611357),(1660,11363649248705535975465),(1661,819754099503210553),(1662,1116998272919437369),(1663,2842965),(1664,12544240887017079742541),(1665,2629947),(1666,123709756735686),(1667,21103076649220553042591711637287256068),(1668,1008921229187940551),(1669,96718234826099056934559785),(1670,1589821251902939204),(1671,8191259701116008644754),(1672,104465954168985),(1673,106115624263833),(1674,13288988841),(1675,304928894237698004548296326711805285138568),(1676,779216205366214819),(1677,122060287697049),(1678,122060086370457),(1679,139103992889500),(1680,6198790602642570936341),(1681,12544222869869589602329),(1682,106389641527148872808865817),(1683,7140002437647005208856540536709144),(1684,13134536690777708634148),(1685,14020088504803331416149),(1686,29319845709401078253256729),(1687,15532613424209248034889),(1688,1116958683990401093),(1689,1116958681842655269),(1690,107598382910851808959569961),(1691,111225344864159682825822285),(1692,812120101089506725772176728089),(1693,1445724207110955067),(1694,1900583),(1695,11363577187812761837597),(1696,96717644530287048760139807),(1697,129758144077987),(1698,1445688469493293076),(1699,240186059693386569398882836505),(1700,7822284278442500808763),(1701,8855491103255029473344),(1702,1080992561953103972),(1703,254427431837355166972089606210977398781048151655628804),(1704,7708093142835769205414487828955195),(1705,633897843965326329546490314912),(1706,9150512897751291936888),(1707,27808540860932401333182484),(1708,106663500800151),(1709,111225787599531549674766384),(1710,7379562422875380580415),(1711,104465886945433),(1712,14020390289414376366172),(1713,9298240000219713241181),(1714,12544200349672429494291),(1715,11363577187812560371741),(1716,1715930838636208196),(1717,77380144848956864553558189),(1719,103915929772194),(1720,309514329630070912962005499929),(1721,37782658519623656108630057),(1722,121510733455532),(1724,93091900179183281316896793),(1725,10920940896787183771655),(1726,13289054383),(1727,6490965342422546231178928872407093),(1728,120960977551519),(1729,756671265435885608),(1730,812120101089475198925517692953),(1731,12765583799854018551837),(1732,96717644530288698228908057),(1733,96718751479049958145302553),(1734,128106796474565),(1735,120411020058774),(1736,96718751551107552183230505),(1737,16711925961),(1738,2040009),(1739,29319587364915352709799961),(1740,309514329740872988889262284853),(1741,11363577188362316226585),(1742,1085495067035558046),(1743,1044941777319248018),(1744,14056855885013754445856),(1745,13624737989),(1746,999899733798666390),(1747,104465954169007),(1748,533617251951746088415985527143536703905817),(1749,1878069771674411100),(1750,50516667710399487297460785818942865416),(1751,1896074823731028004),(1752,990912328102273171),(1753,14020088508102268952661),(1754,11363577184513220182041),(1755,13134590746069744132137),(1756,96718234826099057001693231),(1757,1715923141249425482),(1758,1116961435118608493),(1759,111225787599531549473415248),(1760,16710926420),(1761,8855256880339204530230),(1762,1134975281523138629),(1763,42208100647479886865194521586801508512),(1764,14056711752231344865312),(1765,8634031058343663771741),(1766,15532721495754548740121),(1767,11363464596172608577555),(1768,1121496923871936648),(1769,127557174673566),(1770,1053947874310463552),(1771,17114456254),(1772,309512516130751096919064748057),(1773,1711436584655953965),(1774,1711436585126027349),(1775,1058450378587398298),(1776,1711436584656273485),(1777,3023205),(1778,14020088508102268690485),(1779,127557242003622),(1780,15532644956004581548073),(1781,104466155413658),(1782,12544222869319833788441),(1783,8322482276),(1784,1008928924963709084),(1785,9372081028500267327595),(1786,7084410014100092207259),(1787,13134644789265474297892),(1788,16783227622449898147299546207893897220),(1789,986391685037899923),(1790,2535568624824790168057856701931545),(1792,869297544769233062),(1793,230905831325756),(1794,309515538334565629152750641193),(1795,37782510914146418796437529),(1796,96716463925156082222358553),(1797,106389051217826615440695321),(1798,145655974592827369775372087065332959723524),(1799,139101912670395),(1801,13577312604388730855503),(1802,12544348970109601751060),(1803,1058467972988494019),(1804,96718677547956825762431021),(1805,1711436583985127484),(1806,1711436585125814331),(1807,140203907358903),(1808,1646758),(1809,129758144192687),(1810,112163139592379),(1811,1058459173606678686),(1812,140204712927454),(1815,869299194237984938),(1816,1139516821349032106),(1817,140202632208559),(1818,140204444229822),(1819,107901241541520082946400297),(1820,75263934175139728844816520),(1821,1711436585125978189),(1822,309519165923807309774526521385),(1823,70729171056983362176868514),(1824,13893197990),(1825,117572721930475793989894150),(1826,891812793455804578),(1827,13356014728647979868202),(1828,13134536690777708732457),(1829,9187564034978299257016),(1830,37783101282031964866912297),(1831,864791194214801465),(1832,19647332235249631598346276),(1834,8670969634721742938284),(1836,1080961228892078247),(1838,96718677547956825762471984),(1839,1148547110146531482),(1840,1445724206037213237),(1841,140202632241335),(1842,68009198652322638539915417),(1843,1058450378587496602),(1844,3121473),(1845,176480005750844),(1846,37782916652445147639250992),(1848,14966972582),(1849,127556839202974),(1850,1878069771338784859),(1851,123709756465305),(1852,594281343638898662748470952072),(1853,106115422937241),(1854,1080969476504428716),(1855,999907981746692263),(1856,122059079803063),(1858,140202431078590),(1859,343044507260271390135932491307052562858156),(1860,927847638929694901),(1862,122059079737491),(1867,140204444229815),(1875,140204713058494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475458 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac1cc848f06b9 0x4e416a8d81079e 0xe66014842b0b82 0x27a2211ce3f0d09) (w 0x1ce2247ca0303b2 0x25dc34282910efa 0x10a400b83cf0846 0x1d1447486c31b02)) (q (w 0xe64034842b05aa 0x1c0c49344238052 0x2a9454686cf0aab 0x2a7c5568a9714c6) (w 0x108c27a8617007a 0x1d1436183990892 0x18ac014842b05aa 0xe661db863c85ab))) (q (q (w 0x186420c82b70021 0x38dc50744238f76 0x207c369831b0ce2 0x2aac54f8a9713ea) (w 0x1a84320803d147a 0x108c6e382f10d0e 0x22424588e28847 0x1a8430b87bf0906)) (q (w 0x57421180650852 0x170400a820f12f6 0xb542158d810d86 0x108e21883cf0052) (w 0x8a630b87bd0451 0x1ef420c8e590d09 0x10a411486b10d1e 0x25ec0ae8065041e)))) (q (q (q (w 0x1134432420f802a 0x29444d183988453 0x8a401e8863147a 0x10c42ad86870d62) (w 0x190401e87e68453 0x108c10782290d4e 0x4746c083cf0862 0x10ac2e082d50d86)) (q (w 0x2762107c62b0052 0x283c43180a916d2 0x2a7c54b89f5154a 0x1a1c27a86a7007a) (w 0x36042e088eb0d3e 0x1b0c3a287470c56 0xa421582d5041e 0x83e39686608153))) (q (q (w 0xa421580a90b75 0x29b42ba89d28153 0x1a74054422994ba 0xe6615b841885ab) (w 0x108e1ae828f0829 0x2dda226c7410151 0x358c545856d0b62 0x2a22241ca6114e2)) (q (w 0x1554547448b9b96 0x2a845328a751532 0x287c2e98a1a89eb 0x223c6b488ec8aab) (w 0x46c0cb848309ea 0x369c01a880911ea 0xd9c7128449123a 0x1d0c2b2842301b6))))) (q (q (q (q (w 0x1a1c3af87590ec2 0x1a9421480150862 0x2a41e7844d12ee 0x360416a86050d86) (w 0xa421585c10272 0x2a41e78e350c2e 0x1126351803485ab 0x11362158d8112ed)) (q (w 0xd7407b829505cd 0x159406d83ad0236 0x1a43af87610e86 0x543518457006a) (w 0x1d043528df10852 0x360405483cf089a 0xa421585c10272 0x276a06dc2d50c2e))) (q (q (w 0x27dc54c8a8f0c7e 0x4208dca6514ea 0x4216ac6190c3a 0x1702226c6290c5a) (w 0x120e351808511d6 0x13d640484f5154d 0x2a422687410905 0x36e06d80290856)) (q (w 0x16ea08dc11b1421 0x10ac054873f01b6 0x37ac6ba40298052 0x10fc27484550b6a) (w 0x1b0a054c029079e 0x23e206dc0290b66 0x154401443cf9bd2 0xa42748b710857)))) (q (q (q (w 0x10c43438ad5087f 0x7a222ac0290b8a 0xe84157827d0e8e 0x2a7c5528aad0ef2) (w 0x115c353896f007a 0x10a400b84e90862 0x2a4226843f0856 0x18ac01484550de6)) (q (w 0x7645a040a981b6 0x2f143a080a881b7 0x2a6054802909d2 0x115a0f4ce2506c1) (w 0x196c20c427d89d2 0x29ac28e8a56855f 0x10ae59b887a8853 0x10fe528837f141d))) (q (q (w 0x13a46c680a90bf9 0x152c2b0444d8052 0x13a46c680a9089a 0x4fc2e140298052) (w 0x9dc1d640a98022 0xd8c14b8256889b 0x170c26f8cbf06be 0x115e0348bc888ab)) (q (w 0xe62241c4b90021 0x178c5b2439987a6 0x15460068d5489d3 0x1e6f5800706bd) (w 0x13a40b784df0c05 0x37ac1af85c31aea 0x1aa2adc14115ce 0x16f42dd81390966)))))) (q (q (q (q (q (w 0x50422a8ae68b5f 0xf941f1800e88ab 0x16ce317878e8b63 0x17f652b85d314b5) (w 0x18f62dc842f0101 0x2ab2347c5fd14c9 0x9bc1ae43bd877a 0xc5c4e1426f871a)) (q (w 0xdd41a8472d861a 0x280c17c8a1a8e5f 0x1df60b185c28ef3 0x27023f3c36f125d) (w 0xba218ac313062a 0x15fc52b481f9d12 0x37da050c0a1139a 0x178459c457f83b2))) (q (q (w 0xe461c8878090cb 0x111622286e70ce1 0x177204ec26b0139 0xa8c70c426b870e) (w 0x17763798e548547 0x1062466c24b00d5 0x238e15b83d315f6 0x14b422785e909d9)) (q (w 0x3952296c6ef096e 0xf8c2a848e99aea 0x94400648eb87ca 0x156c59a83650c5a) (w 0x4e42e149178282 0x156c41e800c925f 0x25de25f88f0907b 0xce619c81b50839)))) (q (q (q (w 0x25ee3b6805d06a9 0x378256ac0830985 0x2aec6ed4afb8bae 0xc8c5bc493f927e) (w 0x2443254b378742 0x2cdc5134b39812a 0xebc1db83c714a2 0x35e00980d6966f)) (q (w 0x2d0671283d30831 0xd7a5b2c24306b9 0x311c09c8b71852e 0x2de6147873896ef) (w 0x20a474c8f111d1 0x92c6fd4bc58282 0x15f42bb8a6a9793 0x15f607380368aef))) (q (q (w 0x1dba5f1c62b0f1d 0x242c0404b3b9676 0x6cc3324c4787d2 0x29146958a489967) (w 0x15cc24586d31c3a 0x21b21aac8f706aa 0x2a82436cbdd0022 0x1dac66448f78916)) (q (w 0x23a625e88e899cb 0x12f4672877d15a5 0x355626f85c28efb 0x35b61f5855b00fd) (w 0x155a6bbc4eb0b75 0xf844cf4dc782be 0x12dc1a6499f87be 0x6140c78118869b))))) (q (q (q (q (w 0x17fc13683a89b97 0x378625e89248753 0x23c234bc6970f2d 0x2d545b74dff897a) (w 0x244c0404b5596ae 0x137c2de491399a6 0x2d5e0568c030b86 0x1e3a5b7c58d01ed)) (q (w 0x5cc0964c038f3e 0x4b620084030502 0xb4a26ec08709b9 0xb4e1b78e1d0762) (w 0x38461ef83e10aa1 0x170a70cc3b11b2d 0x283a66ac5bb19aa 0x35a46954e2b85ea))) (q (q (w 0x299a716c4431a57 0x13ac3804e358886 0x28445f28d969c6f 0x2abc54789db14a6) (w 0x365a5f2ca3f14ea 0x29b454389d3076e 0x292c51b8a091536 0x1a6e34d8a709c7f)) (q (w 0x394e5488c1113b9 0x27a22bcc5791411 0x29b45018a711292 0xbcc17b89c89caf) (w 0x107413c865c9cb3 0x8d40e28d6f03d6 0x387232ec2bd0466 0xcf43b34e5b9ad2)))) (q (q (q (w 0x652737c7b90b3e 0x13743cb4e8382d2 0x396417e89c29d13 0x3a3e19f87669d17) (w 0x16846114e918b3e 0x284c7298aae9847 0x2712729ca7714aa 0x286c4fd8a1f1a8e)) (q (w 0x249e36789269a8f 0x27745098d9714a9 0x3a561db869a9d27 0x290c5008d971395) (w 0x9026aecd5d14b6 0x67432240a38146 0x24404984088483 0x2fce13d8bf29d33))) (q (q (w 0x52a633c08918cd 0xb1449b414b8c42 0x38a630d8e28926f 0x10aa745c3fd1d15) (w 0x81c48c442b8692 0x31062c38c409233 0x3412233c4671c2d 0x1be44864d058b02)) (q (w 0x243634f8d9c8df3 0x33ba58cc7bb1631 0x15c44db4cef8c56 0x2e2ba800a936f) (w 0x1df2639c55318e5 0x94c020477d8c5e 0x2346468863a8083 0x34a269c08509a5))))))) (q (q (q (q (q (q (w 0xf4c21140d3803a 0x345e2cc8d168847 0x197241ec1411079 0x1384634465d8f76) (w 0x217c14b86cb0eaa 0x1e3c31a87c70d0a 0x36765f1879116a6 0x134a1cac395159d)) (q (w 0xfb423e44d38326 0x34e04880d288fb 0x345a567c2c51679 0x30c2a14b3d808e) (w 0x3a6e1da88b69a2f 0xb2c167830503bd 0x1fb43e288230176 0x9cc39c41df8fd2))) (q (q (w 0x2eec67c89c08fdb 0x74c3e7482386d2 0x1f3e17983890596 0x1e4274ec00f11b9) (w 0x4474e4e9f8f42 0xf7c74f4e9d801a 0xcf42d08e4a9d43 0x30de61b87348b43)) (q (w 0x2eec4e94e4b8e76 0x2eec4ee4ea39496 0x19740044ea594aa 0x1aac747465d8676) (w 0x326619d8c989d53 0x1ea42d98e110f21 0x12fc129807e9d57 0x130c00b82569d5b)))) (q (q (q (w 0xd8c0b6883d1d5a 0x137c66684570c06 0x21409f85bd0b86 0x6ec0b38b769d5b) (w 0x12f44978ce482cf 0x37ac4d780ae925f 0xfa44d94b779986 0x3ac622b8e369d5f)) (q (w 0x170c22b8e371661 0x18bc74284bd15a2 0x311c25f86ca9663 0x12fc0544c4784a2) (w 0x2143188d6d1d67 0x397a6b6c13f1bbe 0x35b2623cc470282 0xa8438f4d6d87d6))) (q (q (w 0x6860d086448e3f 0x86a75ac3eb0f25 0x1f8c3f4804303aa 0xee415084068087) (w 0xa866f5825683ab 0x101e3808e3715e5 0xc0a3f1cc83155d 0x30c43b8430384a6)) (q (w 0x30c63e382ea95e7 0x7b275bc27b080d 0x9dc0f64eb984f2 0x10b447a85c29d77) (w 0x278275ec5610ac6 0x288c50b8a2509fe 0x1b3c6464ebf93f6 0x26ee1f189ba9d83))))) (q (q (q (q (w 0x2f4e2e18bd30b79 0x24ac4904ec391ea 0x22c46a0840102ee 0x5de1b4856d10d2) (w 0x2a2c52d8bb31511 0x3574517492b950e 0x273417e8a1a9a83 0xda45dd4d5d948a)) (q (w 0x29ac52489d1140e 0x3a4c5484ec5946a 0x3a4e520887b14ee 0x126c24c84e30a6d) (w 0x15b42bd89cc8933 0x295c2b889ca89c7 0x118476144e389c6 0x14de2b085631d7a))) (q (q (w 0x170a75ec1cd045d 0x1b4c2b94ec392ce 0x3b1e3b8876f11ee 0x282a764c0f5169d) (w 0x1d4450c4ecb8da6 0x2dc65b883629d9b 0x3b41968c311a21 0x3b3e17b8c269863)) (q (w 0x228c439863f110d 0x2374437888b10e2 0x15a2437c8e10b26 0x1fda438c03b006e) (w 0x21ce49489691352 0x24b44b689ad0fed 0x19c03287008fef 0x222e06082ce910f)))) (q (q (q (w 0x1edc15e86ab1c95 0x23760438eac9147 0x24b604280871d65 0x4fc2ad8ddf00fd) (w 0xbcc579496d925a 0x377e2748e54935b 0x93412185af0101 0x13a42d7408195ce)) (q (w 0x16be5b2806a89d3 0xd725b2c27903d5 0x3ace15f826904e6 0x28444fb800b13b5) (w 0x3b4653a8a9914ca 0x1aac32e8e910095 0x18744b6465d8f6a 0x1a42f18e549da7))) (q (q (w 0x3b5628484929cab 0x3a463da86ab1d21 0x297a76bc5090cf9 0x89c6e94ed99706) (w 0x89e33f82030392 0x336a76dc70314dd 0x388c008800f0076 0x2a6a66dc55b12da)) (q (w 0x284c4fc89dd0016 0x16ea76eca7714ce 0x3b7e04480870906 0x3b862b0875f0cf9) (w 0x113440d8ee381b2 0x4fc42f808106ba 0x16f43a1873f0272 0x3014438408195ce)))))) (q (q (q (q (q (w 0x2042368edf12ce 0x21c2040cae70b7a 0x133a226c011001e 0x10bc26f8603156a) (w 0x133e22b802b01b2 0x3ab46668b1d10bd 0x3ac466d84cf0e86 0x1cfc2ad8b130102)) (q (w 0x3dc3af8680956b 0x15842b484cf0b26 0x2ad4043846d1992 0x1cfc2ad8eb11626) (w 0xacc11640818102 0x2b12267c33b03fe 0xac5898ab588d2 0x2c763ac8414958b))) (q (q (w 0x3ac470b890b10e1 0x3b8a772c55b19b6 0x2a4a771c73f0ab6 0x3b665448a9d1db2) (w 0x223c33b84431d99 0x13d476388f90c02 0x32845e68b09123a 0xd741b3838d03da)) (q (w 0x206c1268203039a 0x3b8c003813f10be 0x1cfc3a18ee51012 0x11b477040818102) (w 0x1a7433e40818102 0x19f4216803a8cef 0xe46cf4ee18b76 0x13ac27287368073)))) (q (q (q (w 0x4e433f86030522 0x19dc21680a90b86 0x156c34e80391dc2 0x4fc00344e58e7e) (w 0x13945cf800f1b3f 0x20434e8b9b0d3a 0x13966e18ebe8103 0x237275fc7c70cfd)) (q (w 0x1cfc0408ebf0e86 0x5b441e887091bb 0x12fc75886030eaa 0x2042e185bd09be) (w 0x3ac456b4ee38e7e 0x5041ad88711c2e 0x3b8e39f80811dc6 0x2e742168abf0e99))) (q (q (w 0x137c22b8ccd0986 0x3b8c39f85c30b7a 0x137e3a1808111ba 0x5043e380d90d09) (w 0x137e04084df027e 0x23761ea83d310bd 0x3ab226fc08109be 0x3afc1ea8ead8e86)) (q (w 0x3b96040873f1dc7 0x3c40d8eb91c45 0x137c39f87431d5a 0x300275ccee50d4a) (w 0x206c0f6806908ae 0x3ae400b87431d5a 0x1cfc77286a509be 0xf541e9800e9803))))) (q (q (q (q (w 0xf5604084df1802 0x16ea26fcd5518a1 0x300666484bd1d62 0x2b9c22b8ccd1739) (w 0xfe46008ac50282 0x1cfc3a18089010e 0x2b125cec08107aa 0xf5439f85c30282)) (q (w 0x3b5c284874c958b 0x2045ce83d1158a 0x3012562c3d50112 0xd6c61f4b9d8a12) (w 0x1d0c2dd85c308ae 0x2e7433f86a51803 0x21c04083f9040a 0x1cfc56283d50112))) (q (q (w 0x170c2368966987f 0x19ec28749679dae 0x1582600c6a51802 0x259c3af8c010a12) (w 0x1cfc56283d51636 0xf560408c3f07a2 0x37ea4b3c4bd15fd 0x115c301825702de)) (q (w 0x20434e8ee2958b 0x1a745cd83d50e7e 0x137c573408187aa 0x12fc49243d58282) (w 0x3afc2ad803909bf 0x3742c98b468ab7 0x3b4c03f883d031e 0x1942ad8085125a)))) (q (q (q (w 0x1cfc72a8ddf0e86 0x167c333455b8102 0x20f40c280dd0eb2 0x2144968ed300fe) (w 0x377c03287430e7e 0x137e26f802a8ccf 0x2f240068bf31c45 0x14d433384df15ce)) (q (w 0x20439f8e551bbe 0x206a26fc55b0d46 0x156e4b68cdb04f2 0x3afc09f85ff06c5) (w 0x1cfc6ef80650ab6 0x156e26f82530102 0x3c40d82791c45 0x1d643af8d53030a))) (q (q (w 0x156c351890b1bbe 0x2a6a26fc08109be 0x61442f455b9a9a 0x4fc389466787c6) (w 0x199c00382e71b4e 0x1c4e06c8c088ccf 0x20f604084df07aa 0x2f4c09f8ebf044d)) (q (w 0x1d4442e490b802e 0x19cc510492d955e 0x13ec515496d8ea2 0x1804424896d14aa) (w 0x1714496876d11f2 0x199c29a84231836 0x7b46a9806904ee 0x1a8c3ac875f0ec2)))))))) (q (q (q (q (q (q (q (w 0x73448586870d4a 0x2f4c09f800f1036 0x1d4c3a1863b1012 0x5c040873f09be) (w 0x71433f41ed907a 0x92c37886c489bf 0x1cd2333cddf09f7 0x13a43da827317e6)) (q (w 0x199c1ea8ee10072 0x1d7e0f6869d0102 0xd7241ec67703d9 0x1a7404282431d7e) (w 0x2a4216883c8487 0xe4274875f0486 0x7b434e866707aa 0x4fc5e940a98102))) (q (q (w 0x199c48580a88487 0x2a604081ed0d3a 0x19f20f6cea314d9 0x326402444e988d2) (w 0x39bc3dc859b0936 0x1d7e2368c088ccf 0x29c2040c0810152 0x2c53040a99db6)) (q (w 0x20f654a89d713e6 0x19fa485c6290101 0xa4433f492d852a 0x2c6e30b808092db) (w 0x187416a800d0071 0x2d9c25f803a85ab 0xd925e4c2510d96 0x134c42f42a18542)))) (q (q (q (w 0x362600c90b0102 0x2144968ebf16ce 0x3006485867d1802 0x2dda60dc8bb0cf9) (w 0xd7a5bbc1910326 0xe425f8d81199a 0x4fc61fc19316ee 0x300458d87430102)) (q (w 0x3afc48b80d898a3 0x242c6008c510cfa 0x2d9c31e83649803 0x18f6040896f157e) (w 0x1b2c2dc8eb716e1 0x223a628ce2304a2 0x13963a8845109ca 0x2dc40b5811901b9))) (q (q (w 0x504057876102ce 0x18f42ac80d90abe 0x1d0c485808110be 0x134c35186a5006a) (w 0x300404086fb0052 0x3ac436141679636 0x2ddc03f84bf1b02 0x59c628885f027e)) (q (w 0x1d0c48580811636 0x137e26f881a82cf 0x89e26f8193044d 0x16c430b84e51239) (w 0x9346288ebb06ba 0x1a8c352800f1036 0x242c3a18167044e 0x59e040862d0102))))) (q (q (q (q (w 0x2aa454d868b14cd 0x137e76c8a6e844f 0x20aa0b3c73f02cd 0x2d9a272c69d002a) (w 0xe400685b1925a 0x1a744628ebf09ca 0x134e040816709a6 0x139675f8bc91ba5)) (q (w 0x4e4272861d187d 0x134c33e84fb0612 0x1a74462873f0e86 0x3a184c08102ce) (w 0x23141848b9f0c5a 0x59e04081670d3a 0x217c4968b671055 0xc2604088c51d7e))) (q (q (w 0x13430b845309d9 0x3aec19d8233090e 0x16d42dc8e250df6 0x206c101836506ba) (w 0x59c3a18309002e 0x217c496896d0cfa 0x13604088c51d7e 0x10bc2dc84b303d1)) (q (w 0xc261e981e992de 0xc22229c96f16cd 0x5455a801101b2 0x114e55f84528613) (w 0x137c3a88dc30d79 0x23e447d887f1196 0x2d9c1b382371d8e 0xf4c5b8853f08b2)))) (q (q (q (w 0x504314885f08a6 0x247427a83090056 0x1a8c0b380811636 0x13437d80291012) (w 0x206c75d84228613 0x1d643b0862910be 0x59c04087430612 0x13639f804d0d4a)) (q (w 0x245c4708c51001d 0x3afc33e846b0ab2 0xd6458e4309918a 0x254c20383d1064e) (w 0x33246ff82090d96 0x31443528e710a16 0xc24628885f0e7e 0x2040b3804d0e7e))) (q (q (w 0xc244b3800e8613 0x13439f808118a2 0xc261348256809b 0x136040862d0099) (w 0x1cec27386551681 0xb52203c2b706b3 0xb564628407001e 0x1d0c60d85b110dd)) (q (w 0x1194451846b1d7e 0x204462867d05aa 0x59c026869d0f6e 0xb565cf800e82cf) (w 0x13434e88c502ce 0x214150404d8102 0x134316808082cf 0x2063798ccc809b)))))) (q (q (q (q (q (w 0x2864150c9151441 0x1d4450d8a1f144a 0x30f2203c91d09ea 0x121e02684538c36) (w 0x13a4259cebf0f2d 0x3a01cc04d0072 0x317a01cc0391736 0xfa43cb44d39922)) (q (w 0x12bc60e8ac489bf 0x2b9c00685c3097a 0x13426f80130282 0xe43ac878e89cb) (w 0x121c02684df09ca 0x3f201cc04d0c56 0xfac0b340fd8f4a 0xfac6cf4167827e))) (q (q (w 0xe602680390c62 0x1c72243c42d0cf9 0x139628e8db71bc6 0x23a2273c68d176d) (w 0xdfc4d644e98c5e 0x13d65128a0d09db 0x2b5229fc3051381 0x120e5e58483173a)) (q (w 0x170c00b842d0e99 0x2143cb818b17a6 0x2f4c24385c28b63 0x100a243c7970316) (w 0x7fc34145b58346 0x2f4c0338bc08b73 0x2a5a31eccd50986 0xf455246f3807a)))) (q (q (q (w 0x2a5c3698aaa8e9b 0x6ac5c2486f953e 0x28345fc8a009147 0x2ad400848e1940e) (w 0xf47558c629217 0x1d143e149178e92 0x1d043cb878f07be 0x804720885e92a7)) (q (w 0x16ec3cb818b07e2 0xf7c3e149678b7a 0x391255ac7970f1e 0x2f4c2e18017085a) (w 0x2afe043818b07de 0x2b162de818b1d7d 0x2a9458dc68b152d 0x2b1258ec03d14c6))) (q (q (w 0x121a562c5bb1dae 0x3a2475f4b41810e 0x1a5452e4b778f2e 0x254c0c5885e8d2b) (w 0x2e163cb8ad30b7a 0x2ad43e183e110bd 0x1d046ba85eb1bfe 0x2e165c2878f0f2e)) (q (w 0x18ac3a0874518dd 0x161c47a85689783 0x57c42f855708da 0x32744b3818b07ba) (w 0x2f044a9862b0b7a 0x1ac431585bb1b46 0x15342b049538e82 0x1f0c1f0885f08da))))) (q (q (q (q (w 0x18ac55a8c9d17c6 0xf864a985eb0e82 0xec31e880b1939 0x3414056846d08d6) (w 0x254e3158c59164e 0x18ac5a08ebf1939 0xf864a983e11736 0x16f24a9c13d17a5)) (q (w 0x15842c388f50a9a 0x2bac42f846d0ad2 0x259e31584df1cc6 0x1d0456286a1122d) (w 0x1d144b38c9d0c56 0x15342b1491787c2 0x18ac342846b0c7a 0x120a2a6cc9d0f8e))) (q (q (w 0x2242368e891d1a 0x1ea42a68bc18c56 0xf8448b85e917c6 0x1a8455f454d92ce) (w 0x32742a680851682 0x217a1f0c62b07c2 0x18ac26f88e915d6 0x16040c78dc68a9b)) (q (w 0x2e142f08c59164e 0x1e5c2a684671852 0x217a474c3e10c56 0x12dc0c587271226) (w 0x119c2dd85bd158a 0x283a489c77d0f2e 0x2aac4fa8a3d1ae6 0x31044af803d152e)))) (q (q (q (w 0xfbc0c286a10686 0x21c442f87370e92 0x1b146a1875504d2 0x35d42f4876b0a66) (w 0x1d0448985c50bda 0x2bc43cb854d08ce 0x1ea43be87a70c56 0xf861f08d9d11d2)) (q (w 0x3c126880b06b9 0x15360078cea88cf 0x333a3bec3d70f29 0x1e5650789091a06) (w 0xdde1bb8e691869 0x202e36382690e6d 0x12dc099876b1945 0x23a670b85bb0b7a))) (q (q (w 0x7a2489cd6d0aa1 0x2c7a0f4c44b08be 0x3aec40d49178d4e 0x119e450891708ce) (w 0xd9c46588fb17d1 0x8dc24f835f0d7e 0x257e5b38db10282 0x1e4423381e90f85)) (q (w 0xfa4318862f07c2 0x2aac4af874118ea 0x2a943678c7507d2 0x2a7c3a28741152e) (w 0xf820f4c741007a 0x27d43a08c75122e 0x2ac447c86011b6e 0x2a7c55281e90e8a))))))) (q (q (q (q (q (q (w 0x1d0401e8a97141e 0x36dc48b89f483d3 0x2aac5de88f90c02 0xf840f485c50bd6) (w 0x283c54f8aa518ea 0x1d243a0803d152e 0x1aec57c88ec83d3 0x14242168bd288cf)) (q (w 0xf840f48bf48bd7 0x137c257885e83d3 0x42c24a462f8c36 0x130c29384630cc2) (w 0x16ec26f890b0c5e 0x17842ab874901aa 0x2c9c09f83e10b2a 0x1e5a06ac1e90c36))) (q (q (w 0x57e0af810b8316 0x2c9c2ca855701aa 0x7a430d85e107c2 0x31c40148ed681ab) (w 0x1d142dd86fb01aa 0xa60f485e10c36 0x3561878b6b1385 0x249438084bf1071)) (q (w 0xa20f4c06700ca 0x50a187c62b170a 0x2f2a0a1c085188e 0x1a1224ac087097a) (w 0x18be3e38ebf1b1a 0x50a318c69113e5 0x25020a1c08503d2 0x2b4c0a187410216)))) (q (q (q (w 0x186c59387450bc2 0x1e5a085c029061e 0x2ac09e85570c5e 0x2c9c56985950216) (w 0x17842dd84b707c2 0xa6014830f0c36 0x2ae59e83430229 0x45419080470685)) (q (w 0xf8448687968217 0x4f63158029010a 0x2ae0dd85990155 0x50e1f085830a6d) (w 0x15320f4c5291da9 0x1e5a008c25b0022 0x398c008430f87d6 0x18ac1f08741027a))) (q (q (w 0x5040f485c28023 0xc3c00841e987aa 0xa434f859903d2 0x398c0a1862b07c2) (w 0x57c2ab40118c56 0x1e544ec415f8b32 0x2a345558a51087e 0x1d143cb83af007a)) (q (w 0x1d04008815f023a 0x57e31585bd07c2 0x2e520f4c5eb0b85 0x18ac014869f1682) (w 0xc861f08011027a 0xd0e29484630925 0xc841a18b6110d9 0x4f431580290d3e))))) (q (q (q (q (w 0x57c2f485ed0022 0x3622190c3e10b32 0x29444ec8b6d1cd2 0x2a345078a3d1556) (w 0xf561d7803d0687 0x171419087410e8a 0x18ac3cb801102be 0x57e3d4878e8023)) (q (w 0x4631580110052 0x1a7c2dd8ed718e1 0x18ac1f080110052 0xfa412d8b4e8643) (w 0x50a12dc3e1193a 0x154c187825b0156 0x18ac73183210bda 0x50e1f080110e82))) (q (q (w 0x224043869f1165 0x137431e80aa84b7 0x120c17288468157 0x123428785b71bce) (w 0xfb4170886d090a 0x1e5c57781bb0156 0x18ac3a080290d3e 0x31cc1f0844f0896)) (q (w 0xc842a585ed0286 0xf543cb40ab8022 0x18ac19085c50156 0x2ae0a187410e8a) (w 0x1bfa0a1c77d0051 0x14a45c387330576 0x1e4a0ddc7a918e2 0xaec5c38bdd15de)))) (q (q (q (w 0x16ec2e185ed1aea 0x2e243d481430376 0x1d14008844f0156 0x18ac1f080290d3e) (w 0xaec39a40118e92 0x21404484b28157 0x2d3c01d8b108287 0x23a42a78e17001e)) (q (w 0x2b4c09e862b0052 0x35b46e9400f8022 0x202a01dc74509d2 0x21c20ddc529097a) (w 0x6ec6a18977001a 0x3c6ba85ed0ed6 0xa434f862b027a 0x42a0ddc01107c2))) (q (q (w 0x2f3c1a18599019a 0x1e5c1d7818507de 0xec0dd807f007a 0x1d041f0869f0e8a) (w 0x25dc2e2813d0c56 0x442f6876b1a86 0xee0078d750052 0x2bc085c18f0f2d)) (q (w 0x6ec03f8ca3019e 0x18ac1f0852d0076 0x17b43b58d4312ee 0x3c6ba80290022) (w 0xec3d480aa8077 0x3c2f68d750ed6 0xa400883e10d3e 0x186c3d38864801f)))))) (q (q (q (q (q (w 0x3e1f08029001e 0x29c2008c92b14d5 0x36dc4f640298852 0xee5448a87140e) (w 0x2c7a03fc6a70b71 0x378c5fc40ab8d4a 0x6ee01e8a3c827b 0x21bc2218d2b153d)) (q (w 0xb865468a631556 0x37da190c5d31ac1 0xd0e21e868d004a 0x54342842d1795) (w 0xdae1b587ea87ab 0x1a5217fc2ff1565 0xdbc6a843e18d12 0x50c39387548897))) (q (q (w 0x2cbc40c844a889f 0x121631584de8907 0xa6458883d50c79 0x214044879708ca) (w 0x220c22c8b82891b 0x2ecc31e88c11622 0x123414c8a6307aa 0x29cc04280890f2e)) (q (w 0x2a9454b8a9f001e 0x12143158af1151a 0x2f9c5c1448d807a 0x11943668a630886) (w 0x1a143aa868708b2 0x327414c8a730286 0x2a942468a97001e 0x18ac578803d151a)))) (q (q (q (w 0x2241ea8bd2891b 0x113c1f48299010a 0x1e3c1d78353023a 0x23cc42a836f156a) (w 0x1e5c1f48a3d1062 0x2a3455585d30c56 0x2944007848d14e6 0xf7c3cb43d5807a)) (q (w 0x2dda1eac62b07aa 0x1e3c1f683df0eb2 0x18ac01c80850f2e 0x2a1a1eac00f07aa) (w 0x298a227ca6b158e 0x2c6c531448d9a62 0x360c4fa43e187c2 0x18c454a449392c6))) (q (q (w 0x242a259c493154a 0x9f60078edf04fa 0x1a14284877b0b75 0x1e3c13e808303f6) (w 0x34e069848084fb 0x120651c83b11445 0x13a668088bf17d5 0x22aa296c0bf0a85)) (q (w 0xf5c3cb415182a2 0x17743bf86c88a6f 0x152e3c784bd15a2 0xc3e2a5830f0aa1) (w 0x152e3cb83ef10bd 0x29145018d891399 0x724104454d94d6 0x59c00b8bd28a9f))))) (q (q (q (q (w 0x342264017827e 0x62c0f48b10801b 0x7ec6214167831e 0x27342b789d0889b) (w 0x9f464545538aee 0x2bc404380e70b22 0x9f623685611622 0x2e2a26ec4dd1939)) (q (w 0x21c2368bc1095e 0x11540408dfa8adf 0x20c573845704ae 0x2061ea862b001e) (w 0x1ac2041c76b15ad 0x1a1456a867d03f6 0x2c4400785a301ce 0x12bc67742578ac2))) (q (q (w 0x1156043846d1782 0x11b423582430aa1 0x16f2187c30f0487 0x16cc13e88f50ef6) (w 0xc3c5888aeb0aa2 0x9f601e83d50c56 0xc3e13e862b18dd 0xf5431580170aa1)) (q (w 0x1a1c1704017807a 0x2040098d0f1736 0x90c0438b131216 0x2a5c1878eab002e) (w 0xf40078a7304fa 0x228200bc62b07aa 0x4e40a0835b0106 0x2cd47428b3115fe)))) (q (q (q (w 0x3c00b8913097a 0x398c13e803d07aa 0x59c64e40178c56 0xf54040c62b0aa2) (w 0x1e7c2b74083807a 0x5c31580830f1e 0x298c6308b8282cf 0x1164232856b091a)) (q (w 0x2a5c58885630b8a 0x29cc3cb818f1892 0x15445788aa5001e 0xf454683d50c56) (w 0x8dc1448b828487 0x1b1c1b48a9714c6 0x283c528845908c2 0x300c677811d0efe))) (q (q (w 0x2cd45698747075e 0x90c74284bd16a6 0x18ac0b38af1154a 0x28f40078a73151a) (w 0x20a0b3c03d002e 0xd0c0ee424388da 0x5ec6fb8d2b06e2 0x192c32287190a36)) (q (w 0x180c0a484390336 0x276411e82390b7a 0x1afc383809f015a 0x95c66b8d0f0b22) (w 0x26d44ba8935152e 0xebc27785d3147a 0x127c2b0856b1622 0x1b4464e83dd0972))))))))) (q (q (q (q (q (q (q (q (w 0x232c47c88990c02 0x36cc47e88b511f6 0x21c5e0815f154a 0x5c1218cef095e) (w 0x2aac54f862b0106 0xf45398167151a 0x302c54b4083801e 0x5ee47c8899015b)) (q (w 0x298c528856d1062 0x1e5c23684651c22 0x174c00b8a3d0c56 0x3c53981671556) (w 0x1b0a0cdc03d151a 0x125409b86031aee 0x3c25e8b3515a6 0x66c0858b1083bb))) (q (q (w 0xf400b81dd0aa2 0x18ac0b3808307aa 0x1f5a041c73f002f 0x115442f410b8d16) (w 0xe41ea8be30f4a 0x121a0b3c00f002e 0x1e5c1f780870b62 0x59e00b81670c56)) (q (w 0x29b4014810b14ad 0x1dca085ca7514e2 0x66e1b7807b1cd2 0x12f46648d771bc1) (w 0x71c36241dd8a96 0x28c2121c4571d62 0x1d9433f42579cae 0x2f3c2de85630486)))) (q (q (q (w 0xe41ea81dd1bea 0x1e943cb8af50106 0x18ac00781670f1e 0x23e46f24017802e) (w 0x2c445b785608107 0x15820b3c0170c36 0x186c2de81e90cb2 0x38cc51341e9802e)) (q (w 0x4742428a3d05a6 0x2a9452886d103d2 0x1e7401e8a9f1556 0x5c30d87a70f56) (w 0x90e00b861b0f1e 0x77e1b48d3f03bd 0x59a13ec6e31c75 0x59e2368dd707ce))) (q (q (w 0xa2600b861b1cc5 0xb8600b861b0905 0x20601e82430101 0x1b445f583430ce1) (w 0x13740a081668487 0x5c3d58081010e 0xa2422a416783d2 0x20400b87ab02ce)) (q (w 0x152a040c0810b66 0x2f120b3c79707da 0x2bfc6ef85c312ee 0x7a625e80170c36) (w 0xa2637889510e69 0xf40408c471225 0x123436681f4861f 0x1d5434386a7152e))))) (q (q (q (q (w 0x1e5c1b78a730286 0x219c03d89f50c36 0x20400783b105c2 0x294455587a7154a) (w 0x1e741878a3d0f56 0xf4513803d002e 0x2f3c0458b46801f 0x1eac30d87971bea)) (q (w 0x3c00b879d061e 0x22e17e89d8801f 0x5c30d8167001d 0x1e9c0ee400f97c6) (w 0x1eac3cb808707e2 0x38a430d80890f1e 0x20400781e9002e 0x3c2298016801f))) (q (q (w 0x5e2468a72801f 0x20653b8e351535 0x50e50a805d13f5 0xdfc1538e610801) (w 0x77639f8aae82cf 0x2abc1bf85cd1359 0xcec52a8a850e7e 0x28ac19f89dd0182)) (q (w 0xcd45098a770656 0x15d4040854483d3 0x30430b86e514ce 0xda45dd884d0fba) (w 0x29dc19f89dd1482 0x13452a83351426 0x134749833b03d2 0xcec195833503d2)))) (q (q (q (w 0x3ac07841e9867e 0x2c40cb8b9b022a 0x1f044d687e11646 0x277447f87df14aa) (w 0x311447c884900fa 0xdd453b8a910ba6 0x119448e41f5955e 0x28ac0fa80090cfa)) (q (w 0x290439f863b16b2 0x7d60f48767009a 0x65c5d98c2314cd 0x1cbc3f081d3025a) (w 0x21543ef89dd0712 0x2ec06186011092 0x23fc16980b10182 0x1b7404688f911e6))) (q (q (w 0x2aa41798377159a 0x1ee43da8a5510f6 0x2abc515837503ea 0x1cfc31d8a9b16b2) (w 0x29dc2d2804d1482 0x32096c1e90ece 0x1d7c006c56301d6 0x2920a5c0ab0296)) (q (w 0x76463640a581ce 0xa3c149835c83eb 0x187c3e342e1857e 0x346c17582e90c46) (w 0x296c2ba89d085fb 0x171c53a430f89c6 0xcd65a68a83151e 0x29da0d0c5cb0341)))))) (q (q (q (q (q (w 0x36ba1a1c8491776 0xd6e0ec868d0dba 0x2c121bbc8491d49 0x3a444fc81d91722) (w 0x2a6c1fe860106ee 0x7721bbc46f14ee 0x27e21bbc37706fe 0x2aa436e8d350296)) (q (w 0x15ac23780811536 0x15d44ee856d1522 0x1a74737414b94ee 0x15b4548837714aa) (w 0xf5653b857513ba 0x1cfc113814b155d 0x52e237860107aa 0x89c33886dd03b9))) (q (q (w 0x20454d86011552 0x39bc76e422788de 0xddc52a865d0d3a 0x89e113846f058a) (w 0x2a442a085d303b9 0x11bc040814b044e 0x52e320889914ee 0x89e1b48d450fc1)) (q (w 0xdde6f589af06bd 0xf56311858b0ac5 0x29121f8c96d0e75 0x299221cca530b9a) (w 0x38542a284539b8a 0x2a0c3698a7c88ab 0x25fc557445794f6 0x12166738a288907)))) (q (q (q (w 0x10ae43d842b19b9 0x121e34984431ad1 0x287224ac751155d 0x34bc45844af8ea2) (w 0x69468686448973 0xdae1b6836a89bb 0xafa2a5c23b06a1 0x380a2a8c53300d2)) (q (w 0x2aec69a456f9b5e 0x2ecc51045778eda 0x1ee42cd8c988b07 0x16c669d8cf08b33) (w 0x29a453c89151505 0x147456c8bb28b67 0x16de22186930ae2 0x29642e38609137d))) (q (q (w 0x18dc4e58d41009a 0x299c5008a430a76 0x17762af867c8b73 0x17ae1f8896d186d) (w 0x1a3c6f68b5d177d 0x3c3cc8a5914ca 0x14ec31b89cb0b72 0xda2f6ca431402)) (q (w 0x39e07580e705aa 0x1546725855115d1 0x2aba30dc4530a81 0x347a315ca770ba6) (w 0x14f2317c0650496 0x2c9229ecb431692 0x171c69646318d56 0x1966134822e8c7b))))) (q (q (q (q (w 0x192a330c3d105dd 0x3292344c1a50af6 0x2b6c42f468f8dba 0x1e9449e869196a6) (w 0x160e2c18a228d2b 0x272a24cccf30931 0x2241fc46c98886 0x7b4411848e8dff)) (q (w 0x7b616283690592 0x1c662ba8443178d 0x1d964f8832b1445 0x1e3a3b9c7b90ecd) (w 0x1f5a3bdc85f0c4a 0x217a3bec51d0b92 0x23ca3bfc6350c66 0x71c36547959026))) (q (q (w 0x202e18f8d108f3f 0x217a134c2690581 0x18cc31a846500fe 0x29ec34689ea80ff) (w 0x2d645a88b8c8583 0x1a8410448238d0e 0x33942928e369073 0x16ec0b18cc911e2)) (q (w 0x211e59a84bd0c52 0x1d9a432c91f0ad1 0x3922436c33d0b26 0x76417a8c27162a) (w 0x1bbc297873290e3 0x1cdc26d88ee90f7 0x8b2450c0670dde 0x2a92455c6a1057a)))) (q (q (q (w 0x11942d148ed8e06 0x19fa485c5690ac6 0x245e20e8913843a 0xfee0c283fb1d7d) (w 0x245c1fd89130829 0x244e44c861a87f7 0x2a6c543860914f5 0x1384634867c922f)) (q (w 0x29cc2ba8a62923f 0x1194050c0a113b2 0x24ae3cf8684924b 0x217a0f3c27903cd) (w 0x2494674474f8e9e 0x154c64449418ad6 0x217c6be80f68aa7 0x64430f86211282))) (q (q (w 0x24942b585650ac2 0x1c0c4ea40f78aa6 0x17742b0492593ba 0x254623589418aca) (w 0x217c1018e270535 0x78432c8d188407 0x102e20581b683c3 0x329232cc7bb1965)) (q (w 0x38524afc5c91b76 0x259e6ee896396ba 0x29ac53480290555 0x32a41bb42ab94ee) (w 0x9bc0b1806a86ef 0x22d4692426f86be 0x1a2628e868892ef 0x270c50389ff1402))))))) (q (q (q (q (q (q (w 0xfa442f497f941a 0x26be3c889ad87d6 0x62c1fc4a3996a6 0x2a520c5c36306ba) (w 0x29ea558ca6118f6 0x29da2d9ca7f0b66 0x171c5424ab38e82 0x21c04483f6956b)) (q (w 0x2afe3a18a129577 0x2b16153868d0425 0x1302563c3e31ccd 0x2b4636286cb09c2) (w 0x1faa569c14b14cd 0x1bfa21dc7c90876 0x36ec3b646ff810e 0x1894313885e95ab))) (q (q (w 0x189e3e587568c4b 0x27323abc7b30f01 0x2fcc13746c98d92 0x1b4c4f7426f89d6) (w 0x5a45f744eb93e2 0x280a0b4cd5300ce 0x283a3d9ca011766 0xf427f87cb8c76)) (q (w 0x1d1c31d8aaa95af 0x2ef401e84ff15ae 0x24043c58b2f0b4e 0x235c4638cd711aa) (w 0x13fe367868d181e 0x1c54500869911c1 0xa4439a45a7854e 0xde07780368523)))) (q (q (q (w 0x27244f2800b1485 0x1e440c9878e81df 0x285c6a38a1491ab 0x2bc01548e18ea2) (w 0x291c1db8a32815f 0x33e45a58d8a95b3 0x29ac4f48a31139a 0x29a256dca03148a)) (q (w 0x27ac50289cf10e2 0x2b9e50e8a7b14b2 0x286c4e2800b1431 0xbb2577c9fb13c2) (w 0x37b45004107820e 0x14ec22186c914b2 0x2be62fc83a085db 0x270257fccff0b51))) (q (q (w 0x128c70647198e32 0x29141908a489623 0x1e6451c432194a6 0x29f46f68a0a9627) (w 0x39644ff4b1593aa 0x16e452b4b1b9d16 0x2ad655a8a768b73 0x272a58acb1514dd)) (q (w 0x37b455889d31766 0x1ecc5044b1f8b8e 0x386451f47b3941a 0x28a45088a8f14ea) (w 0x2a22592ca5313b6 0x1a245324b15962a 0x2a9c52989db151e 0x292469189c88d13))))) (q (q (q (q (w 0x30e470d4b27948a 0x2cd636489d29663 0x2cf66c48d0b1381 0x2d064ff831113bd) (w 0x2d04185830713c9 0x272429f89c29683 0x2b84406453f9682 0x354a570c0e30b9e)) (q (w 0x2d0604381af0c46 0x138c6918b350a81 0x2d2e3ca85aa966b 0x2d3e4f6800b150d) (w 0x258e5a68963177d 0x15da5accc2d13d1 0xd6c47c45778dba 0x2d86543835b959a))) (q (q (w 0x15de34c84430aed 0x2a6c5b3c56d18b5 0x2dae5548aaf14ce 0x286451282a11451) (w 0x4f46db42a18ea2 0x4f634c82a70d9e 0x2bbe3a88aef1441 0x299c54d85b713f1)) (q (w 0x2a8c5548a9113ba 0x61402f45b794ee 0x28ea02fc41d082a 0x10765278aa91d2a) (w 0x2db63528c650055 0x2db65b686a51731 0x254a1fdcd6f07f5 0x3b0a043c015010e)))) (q (q (q (w 0x18b404349539dae 0x22ec4628952810f 0x21e009808710be 0x101e007873f080d) (w 0x2db4352889f010d 0x3a3420342b38566 0x18a42368d930ebe 0xfec11a440796da)) (q (w 0x1ee42cc804b113e 0x104a1fdc33b0d4a 0x37460b8ebf0372 0x1a946b781eb00ca) (w 0x7ae19d80130e86 0x12c42f862d1b25 0x101c0f58235099e 0x13419d82b307f6))) (q (q (w 0x4c3a186a5001e 0x30446a541eb96da 0x1c74054893b124a 0x442dc851d0d16) (w 0x23e447d860111b6 0x38fc5f28d9506aa 0x3c026841d1ca6 0x2d5a159c73f1012)) (q (w 0x185c5a383558ebe 0x2db43a182b30b16 0x15d45e141eb83d6 0x87462e42b38886) (w 0x21e043882a843b 0xad410e823103f6 0x87644f81eb0d4a 0x1a940fd81ff010d)))))) (q (q (q (q (q (w 0x238472943fb913e 0x3c026842b0e7e 0xd54389440785e2 0x101c2c58617168e) (w 0x227c352823318ca 0xd5602583fb0e86 0xae412c83fb0395 0x7ac15a800f009a)) (q (w 0xd54025821d044a 0x1a941aa82b5010e 0xfec584889f03d6 0x163c5cd8e4a809b) (w 0x1edc00486a50b16 0x1360f5804d057a 0x21e2c980eb1b1d 0x2e6c42f41cb809a))) (q (q (w 0x72e05586a50396 0xc1c50b41eb8e82 0x87658d89c513f6 0x217a112cb650e69) (w 0x21c0f588470156 0x227c39f82a084b3 0x2d421aaca711552 0xd561aa83fb8d5e)) (q (w 0x171c22186931761 0xf46ca8aa4880f 0x2efc5af8902883b 0x16e62e484cf86fe) (w 0x2a92389c1931d7d 0xfd2415c03d0e82 0x20f206cc0d90abe 0x29c43a88a25113e)))) (q (q (q (w 0x2aa420e8a0d1056 0x2a943a1803d154a 0x31c33e441d807a 0x346c0c98c309057) (w 0x211e2c98ab908da 0x211c06cc95701b1 0xcb42c98d1b1572 0x1d44512841d108f)) (q (w 0x107601e8aa51552 0xb2203cc079177d 0x2ac453848c596c6 0x2efc47c88990e82) (w 0x1e8c5278a8b0b92 0x10740078a7f0f4a 0x1d0c5068aa71b2a 0x29c47168a8a91c3))) (q (q (w 0x2e3454e88091336 0x36743a0833f152a 0x164c55388e10ece 0x1cfc6ca841d14c2) (w 0x2c1c51c8a3a91c3 0x7642bf88c3109e 0x36745068a9d05ea 0x10744238a250e86)) (q (w 0x1a944f98a950d0e 0x240e39f8aa711c2 0x283403cc1d900f1 0x2a2c17d85c90e86) (w 0x240c3d287a3149e 0x2a544f9873f154e 0x3c53f88e10d4a 0x1e8e4238a25083a))))) (q (q (q (q (w 0x1c42470c7431419 0x1e2039c07300ea 0x3b417e407585f6 0xbf6478892a80f3) (w 0x2a4209bc1370055 0x18244e7462b8c56 0x35c4535471193a2 0x29a451889cd148a)) (q (w 0xfbc3bd490394ea 0x303c521477b9356 0x32445fc492b97f6 0x255e3d2878e92a7) (w 0x2c263bf8eb510bd 0xc3e271830f14d5 0x272c4e887111a4d 0x2c6e3d189d68e23))) (q (q (w 0x291a120c5c70481 0x4c0a244398872 0x5600a81448027 0xaa04fc09f0055) (w 0x32c01541418282 0x336066802a8197 0xaa064c0c90055 0x4ec01540f381e6)) (q (w 0x4be097802a8277 0xaa09ac1350055 0xb1431d402b819e 0x4b6007812c819f) (w 0x89a0a2c73f166d 0xc140b3422785e6 0x13fe38184fe82cf 0x2b820f6c3fd03d9)))) (q (q (q (w 0x1acc23340bf817e 0x2a3c28e8aa688cf 0x2cde2c68d1a95c3 0x1f243fc814d0a95) (w 0x2014397414d8f9a 0x74c21d454b80ba 0x6ea3e4c6730ce2 0x1e4a402ca3f0e7e)) (q (w 0x1dee3bd89ab0c4a 0x1b12166c0bb0599 0x183c70547938392 0x225c46b8bf89357) (w 0x1a2c22186e1054a 0x1d0451842a58ada 0x22642e48c7b112f 0x2d5e47c803d147a))) (q (q (w 0x3c520888d12e5 0x2d7c5ab8a3296bf 0x1cfc51f4b57945e 0x2d8e102867e96bf) (w 0x28cc5a3897301e6 0x25445208a3f0b9a 0x28d42c5899b0e7e 0x28b41ad8b5e92e7)) (q (w 0x16fa520c9e313fa 0x197c0b4853509b6 0x173451986170ebe 0x29043dc873f147e) (w 0x1a9451a85c50b16 0x1a8c51b869d1476 0x152407f416992e6 0x1d0c0b444db8a8a)))))))) (q (q (q (q (q (q (q (w 0x14d661d88c282d3 0x5a60b485d31009 0x225a2a4c69918bd 0xf3c3b6416982d2) (w 0x1d0c60889fc8b7f 0x1cfc51f87411462 0x315451b4805946a 0x3040b48899112f)) (q (w 0x1d04518874313fa 0x28c40b4889692e7 0x39244f148978e82 0x226c5728a3719c6) (w 0x28fc4bd86cd112e 0x27f406087b70e7e 0x1d04518869d0e86 0x2014516897311f2))) (q (q (w 0x164c2c589c7145e 0x365451748978b1e 0x28dc4e38a1510e2 0x1d9c4f1833d064e) (w 0x1d0c3db800913fa 0x225c34e87411462 0x28fc0b484ec92e7 0x1d0c4fe80c10e7e)) (q (w 0x1d045188973145a 0xcac56e8c1892f7 0x27f43b3897b142a 0x5a440287430f6a) (w 0x225c39f8a3f0d3a 0x2852195c973145a 0x2d445ab4805908e 0x2efc4f18e91146a)))) (q (q (q (w 0x1cfc51f816900ea 0x271c4028a37145a 0x1d64b9869d0656 0x1d603a874313f9) (w 0x1dca195cbb7147d 0x1cfc1954773864e 0x5a451b84430d16 0x1d451d87411462)) (q (w 0x22ca0b4cd95145e 0xcae29887bb07e2 0x201633f8289038d 0xcba0ddc1690375) (w 0xcbe321864509a2 0x1604268c46d0ac1 0x35640c48014912f 0x540c48012802b))) (q (q (w 0x1a7c2948732802b 0x25ce01e886e8313 0xaec035497b8d3a 0xe7420b84150366) (w 0x1b4c4e9439d8f76 0x1d0c43749c793aa 0xc2c18b89e39422 0x28224fec9f713b6)) (q (w 0x18ec4374a099d96 0x271c275830b062e 0x1d0c504431793fa 0x27f6189830510de) (w 0x285627586d3149a 0x13ac50a89fd1495 0xc4c18289e293fb 0xc4e4fe89f714a6))))) (q (q (q (q (w 0x21ba4f1c74312e5 0xbd41868485108e 0xc5c4fb89e31422 0x297c3698a5c93c7) (w 0x29bc3698a6c93fb 0x19f4282885e942b 0x1a746408733106e 0xc34242886f0f6e)) (q (w 0x20243668a0905ea 0x278c2758313062e 0x167449c43138e86 0xc4e1898972862f) (w 0x21ca282c6d31511 0x2a1a36dc6db0da6 0x11b407345058a0a 0xb5407940e788d6))) (q (q (w 0x24e6235846d01ea 0x25ca4f1cb9901e5 0x120a516c76907aa 0x28c63d08a2f8ea2) (w 0x3762519c7411429 0x1aac5a84a358ae2 0x28c42424a3792b6 0x1da42c988471d52)) (q (w 0x37645194a3192b6 0x27f451889c70af6 0xc1c4e34a33946e 0x115c518ca311466) (w 0x3752519c769001e 0x1aac3668a3319c6 0x3662519c95b0f42 0x1342e984570c12)))) (q (q (q (w 0x1d042b58511142a 0x1edc004886d0e7a 0x256c35586cd057a 0x1363b48a330906) (w 0x375451881eb08ad 0x271a026c769009a 0x1d0450a8c11108e 0x3c2418751090a)) (q (w 0x2bd448b44838ed2 0x77c25285a90c0a 0x26a436c8741142a 0x21244098a9312d2) (w 0x8413281d9039e 0x2c3c46288f911e6 0x256c24184570b92 0xc4c27583750c6e))) (q (q (w 0x21b20e7c769009a 0x28520efc95b0f6e 0xc4c1ba87411c0e 0x37540ef89c70ed2) (w 0x256c34e804d039e 0x18b4314885e809b 0x5b60b68602839f 0x11942b2858f12e5)) (q (w 0x119434089e30ed2 0x77e4fe895b0d3e 0x21ba132c76912e5 0x256c3b4803d0cee) (w 0x187c311885e8627 0x1d40268a088907 0x1da44bd404d8e86 0x81c33f807592b6)))))) (q (q (q (q (q (w 0x19de07a8a2c89d7 0x14142a8804d0f7d 0x256c33f82010cee 0xfbc1f281df08de) (w 0x1da423684eb10be 0x1d603a8313018e 0x2464177897b1271 0x1d4189895b0ed2)) (q (w 0xf543ae855087df 0x11bc4ad8265064e 0xba4042846d03be 0x3d417782010cf6) (w 0x1d6189807507de 0x77e28685090b75 0x25b4132c6250f1d 0x1a7436687a10e6a))) (q (q (w 0x256c3b4803d10de 0x1e3c28389ae8627 0xc4c282804d0f42 0x1a7436687a10e66) (w 0x256c3b4803d10de 0x1da403a8485145e 0x1d67508690809b 0x191a189c5310d59)) (q (w 0x166432e43ef832e 0x91c5a98b08890b 0x37243b842478f42 0x1416311898e89d7) (w 0x279c521840f1401 0x1e0c20e467794ba 0x27c41858dd88cf7 0x29f453789d51416)))) (q (q (q (w 0x295c6ec89ca8d23 0x2702356ca591402 0x277c4f589e91bb2 0x10d621a8de48db3) (w 0x5a239ec6dd1c39 0x245e1b3837506ba 0x2eda49cc35b13f1 0x164554495b8b9a)) (q (w 0x2abc54d8a2b1426 0x5663a8815880b3 0x24e4554496d8cf6 0x24e65578a551536) (w 0xe40b449739426 0xf0e31d83c292f7 0x263e08b81651be1 0x271e4968bd70e6d))) (q (q (w 0x34b24fec7410071 0x1d045224a018ba6 0x31400080a29413 0x9841438cae8003) (w 0x1072051c71d0e4a 0x1a9c1d140c5801e 0x28b63818cd68747 0x2854517c8050d89)) (q (w 0x1a742b787b70d9a 0x95c247869315b6 0xe40b483750ae6 0x280c1858769066a) (w 0x17f42e989e9139a 0x227c3a187690c56 0x162c2c2858f0b26 0x15563a8855484af))))) (q (q (q (q (w 0x155250ac7690c56 0x15563b4862b113e 0x2e6c0e788e910bd 0x15ca0e7c6a50156) (w 0x281c18583751842 0x95c53589d113da 0xe40b485fd142a 0x1d0c2c785930aaa)) (q (w 0x95e2c58585169a 0x226445a85430555 0x1f22b9c8f911fa 0x1d0c02c407d86ea) (w 0x1cfc01c808102d2 0x16600781eb13f2 0x161635186870e82 0x24722fec7431275))) (q (q (w 0x3b7250ac6a30e82 0x1d0c31d8939183e 0x1a8c01a8a150e82 0x182c3234a158d4a) (w 0x147464885489463 0x21e630588788a93 0x191406f86051605 0x23f440788b50202)) (q (w 0x32942e48a7111f2 0x69401f857b080e 0x29fc5278a8b0622 0x2a9c53089f3152a) (w 0x254c6294a339636 0x4f450849538cee 0x254c51bca9914ca 0x39344ff4953854e)))) (q (q (q (w 0x254c5258a531486 0x291c2e48a5292a7 0x29ec09e8a0493ff 0x28dc51dc6770b92) (w 0x27a24ffc95313fe 0x27bc51bc9150e82 0x28fe4ff89f713ce 0x2a1c524835b140d)) (q (w 0x33c51f8a8f13da 0x1a9435186871466 0x147426940cf9012 0x29f45268a890d1e) (w 0x2a845498a5f13e2 0x1a8c34380cf153a 0x18ea067c8090d4a 0x27c452684d386b6))) (q (q (w 0x266c2ad8a9d1542 0x24e649c863a9467 0x266c3528a330e06 0x33c4cd841d019e) (w 0x2aa46db85fc819f 0x277419e8e388bfb 0x15042a385750162 0x1d0453b80810b9a)) (q (w 0x156c2fe88c10fba 0x24ea2feca8514ce 0x24745fb81d90e92 0x27e453385fd19be) (w 0x1a8c35280351552 0x23822fec55b019e 0x1d0453848e18afe 0x23ec3b685cd1467))))))) (q (q (q (q (q (w 0x27cc53f88e115ca 0x1a1c2ad85fd0e06 0x16aa2fec8090d4a 0x101c51948e19026) (w 0x266c54a8a7f1516 0x108443c845c9483 0x34e40198d251672 0x23f443f88b508fe)) (q (w 0x14742e48c5311f2 0xc2c71e4421807e 0x2a1c23fc63b08bb 0x266c343842110f3) (w 0x281a54ac0fd02d2 0x21e222eca8708ba 0x5a454a899b0af6 0x11fc53d487981fa))) (q (q (w 0x2904382870710f2 0x29a223fc0fd02d2 0x29ec48a88798e82 0x280a520c99b14f2) (w 0x2fdc0ec87410e86 0x99a54ac5c9080e 0x190c32584550c16 0x23f42b68899116a)) (q (w 0x1d044c38a6d11f2 0x14742e48a9512d2 0x18ea133ca4107fa 0x2b9447d877506ea) (w 0x99c3a083350022 0x11fc58d87050e0e 0x5a44cd88090d46 0x33e06785fd01fa)))) (q (q (q (w 0x23e43008db70c75 0x296452d8a5d0d1e 0x266c35180cf14c2 0x28dc4f640cf8bfa) (w 0x33c4f989e713de 0x1a9435185fd1336 0x101c3a08a74819f 0x29946f9899b151e)) (q (w 0x33c5418a9913ee 0x33e40486a50d46 0x1db4304897711f9 0x17342bb42678b92) (w 0x1d043a180a91416 0x2a7454989f114be 0x29ba203ca7d1546 0x1d046558a8916ce))) (q (q (w 0x2a4c52f84071336 0x1a8c0678a9d1542 0x30b450540cf8d4a 0x23e430089f10e92) (w 0x2a7448a8a6f0eda 0x101c3a0848a880f 0x297c40486870c6e 0x156c55086a50d46)) (q (w 0x31fa203c0cf001e 0x15d430b8c0908b2 0x297c22189f1007e 0x2a8c73b845088ab) (w 0x2a422a89d5001e 0x2a8c2038a890e82 0x202435186a50d0e 0x101e067800f0ab6))))) (q (q (w 0x101c38180c5019d 0x31450a8584818b 0x31639f80cf001e 0x2ac2067cb110b51) (w 0x1d443b244078b8e 0x1146423845088ab 0x29f223fc35b1a99 0x122e4b3808d12f6)) (w 0x3044f8830b009a 0x2a42b887431276 0x2a843c189250e82 0x2bbc7030e7e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,427444172193749217512109798307643250638869),(2,15089733908562725355524),(3,999919526551707802),(4,1121528812863496361),(5,3726625148993387438105),(6,999917878357901465),(7,2089179),(8,107603253436822849469349984),(9,981874339568910491),(10,119857237680279),(11,1117009269243183173),(12,11363649243757330849812),(13,106115422937257),(18,2048711556803578913924463196241926),(19,2048733840631423137338152290746374),(20,8855446078258770772049),(21,959373385405841557),(25,99139296414993015154343943),(26,13423149193),(27,873798943896756375),(28,136903896236219),(29,107603032030833776471711840),(30,121),(32,8744815139666842198179),(33,35444715357133872064206818748589053145730460549124),(34,4612100382032457539620),(36,11275534473),(37,13423018121),(38,15704498285),(43,15089778950057228369924),(44,5050914273258363994327993033932904),(45,53175285961244032673358975059657818141),(46,1711436585125765173),(47,633893008114343298656281952408),(48,102266259726501),(49,93091900048575592447320089),(53,13691617436),(57,1648379043718709279),(58,1153061709051470017),(59,14942214005766452543494),(60,1013428675763691673),(61,96718677764131257345040425),(62,93091900179183281451212825),(63,140202699464873),(64,1144030867007455301),(65,15495828033999032819765),(67,136903895802009),(69,9150269673678358126647),(70,4612172439626495467540),(75,100617462005913),(76,9445818463005819003055),(77,72846082657525256110481568),(78,11476992165),(79,13020446739),(80,1117009269243445337),(81,4103490942106170434016579903012271205191385092),(82,91270337994903),(83,104465886920866),(84,8855491114250145751124),(85,16711540905),(86,102767844792786578513240137),(87,873787398487720084),(95,225331686654209989168158941192),(98,1121528264315969647),(99,109414360539319),(100,873787398689071253),(101,873797844385079445),(102,959373384130699413),(103,3858174575819135122623330466112263579389444100),(105,3657463786142335804643263436271428078085144609),(106,819754098429468729),(107,954852741670437013),(108,1004412131062775991),(109,15532626939954590031913),(110,954862087519273109),(113,693273021504083733080027897864),(114,140200082071727),(115,127556704739479),(116,927842140230459543),(119,495234050352284223600847224885),(120,1144027566728003710),(121,106664910143639),(123,136353670168665),(126,140204444229819),(130,855785096552456355),(131,65591236305604590248927385),(132,17114579127),(133,5111761499046746148053551399272532),(136,113262651236535),(141,623989487468050383928588173436),(149,856739739850376759401481732117),(150,75264192546667947235811454),(151,873787398823321755),(154,873801142919995547),(155,986394981894955163),(157,873801142920011931),(158,279806791370849825647346753577),(160,986394983572717723),(161,114854815871939288167710774),(162,626470505186066960744297521211),(163,113262516986039),(165,15533302540925483425845),(166,28683162828666156985474082927229408600369316020228),(168,3568273055513280451852146636764294151839727620),(170,109414226288823),(172,819724959559327853),(173,1393950400817067627923708945881330515504578564),(175,140203907596481),(179,37783101241484724075405353),(180,16711630906),(182,9298167940976408625301),(186,140204712927439),(187,2574677074154824625813154685754525058365538306248885190660),(188,1646761),(189,115159334443836527553978441),(191,122060287623321),(192,123156108107928),(196,1153054011597381833),(197,76773873942032803559751850),(205,309519165960660268824035516457),(208,106389051217826065684865049),(211,10625612834976808796184),(212,10625756950164884652056),(216,732891939054790169103742320648),(219,864795043109781656),(220,1008894837821505688),(221,1523770),(223,13134568226422339723299),(225,1878024136908111907),(227,102266125508775),(229,1121524964774281385),(231,9187564045424935002281),(234,96718234826095758131191840),(238,139654687867004),(239,120960977592519),(240,8560068465856640999560),(242,98967523492005),(243,130303403532450),(244,9372067502312316543102),(245,136904902926505),(246,762635143467024416331977392181),(249,1324083581899038754),(250,257522056942901639629253287977),(251,1324087980348203042),(257,8670897560632144715934),(260,819750800968704162),(262,1359977),(263,72846377827951733141864608),(268,1135019818724311220),(270,864791196094103609),(273,1117024662406611129),(274,77380144830913876594040994),(275,2398342472200383365140),(276,954873082366689369),(288,871539107576431130094172905503),(289,3969702805299427304236673657772283389913726982),(290,129758144094381),(291,140204444623035),(298,860289794953273506),(299,1144051209113411677),(300,136903895883929),(301,16174932169),(302,9371810785588482990238),(303,14020939695025891532845),(305,96718677547956825762471968),(306,140754602959022),(307,314474553079800149736623251481),(308,1080961229026320552),(309,1711436583582212125),(311,1067474620675244219),(318,1711436585461522509),(321,123708011634841),(322,129758144192675),(324,1153054011530477741),(326,311994441502471184922318077958),(328,9445818463007429484711),(336,76171181973697008147112021),(337,96718677547956825762406441),(338,279804977834523939713378164781),(340,11215908654132681343016),(341,58491184140854552678671433657444139092),(342,11216124835161333678124),(343,633893310345870262656795377840),(345,34156139355743491956580377),(351,864788446912544936),(352,981877085327663194),(353,1080969475564880044),(358,11363577186163292930067),(361,4612172442925231693850),(362,127557174583454),(368,7084396503850630348968),(374,6896559067551628863142590837071941),(382,129206173876410),(383,819747499278868537),(384,864791195288543289),(385,8892389109849510027427),(388,1053939631262097570),(391,1008922878186553433),(393,77380144848953015792959657),(394,756688308402659385),(395,72846082657517008967696537),(400,940910600448620944269822558272),(405,8892375602350102421662),(407,32154251543938362779916461161019725520770653274116),(410,1135030266031145053),(412,77379554359467530467483801),(417,1042422287689822696961709875225),(422,129207449116877),(423,8670897547437199876254),(426,76775977105058130094325857),(428,5192893615759762758713491464781999),(429,4612194980714980483113),(437,118779765975004035110010884),(440,4612172441275964235802),(443,76170148920004485466980501),(452,11363487116369903132708),(456,9445872506202152771771),(458,869297544702107805),(459,869298094726373530),(460,77380144655277889911382176),(462,72846082585455016682127541),(464,139101912703165),(465,7416419880579802407048),(467,139101912670389),(468,9298217464627847446684),(478,9372062987717371166783),(481,1474612),(482,114856217959603475984515125),(486,16913465468),(487,14056905430107817418793),(490,136904298455190),(496,136352864542825),(503,12987232960764153921616),(504,1153054011328954543),(505,1144019871287689398),(506,104465886896278),(509,16711753897),(515,102767550005180365070360661),(517,860291443482411160),(519,37782916828106973918961705),(526,17047617648),(528,18270164417036605023811001780295451621421127901209),(529,9445602263834016809135),(531,1896056129751384131),(532,8265096218101628436561),(533,1144019870952112191),(538,309519165923645181837409951785),(540,9298140914429498990656),(541,65300373987152985935015287064147050500),(543,9150449850652828827709),(546,13134644787616005398605),(547,1004407182790615206),(548,136904835399817),(549,940929338725069483082823221307),(550,16174620835),(551,1008922878186094661),(552,1121524960344399978),(553,1135017065582338117),(554,9187532492733510664232),(555,1135035763588440154),(557,179225227747394),(558,4543705447415218220918908687556633),(563,72540161358351517690183740),(574,140202699317423),(575,4868357699202793427466681934323753),(576,8633913996089433268287),(577,15101321390),(578,9187564039925564604585),(579,14056905428457476399145),(580,14020088496006164389941),(581,338960121672311772027687256006210745704468),(582,1117002666804420677),(583,7822230227551531991077),(585,136350717059177),(586,139654889177143),(588,594281344819665946943241633928),(598,999912930488664259),(599,119858982281306),(601,136355549347945),(604,13023856230184749015113),(615,4612140932571649712169),(616,14899937487),(617,9187041560789963513897),(618,8053882932),(620,128452353245149422426865732),(621,217903139096903148601212043272),(622,240188780772721990179609911321),(623,140202632241327),(625,954873082366664793),(626,18777576772945729477207423857900036137),(627,4612194980716792545321),(628,32342603052375556594769997),(629,37782326356634788933599264),(630,4612100385330925314068),(633,1139541013624758459),(634,594266231623165875646714355732),(637,132506923262125),(639,314470926080948848466913116201),(640,130568047225458517709766726),(642,123709555138719),(649,140202833535135),(651,69792339663148629916429328440216387588),(652,140204713058529),(655,12396644407632502292552),(656,14462751801482010001480),(657,1597606),(658,139104127639708),(662,12544200349672429297689),(665,1008921229322191048),(666,107900466575600955592835080),(667,140202632290491),(668,121510263562434),(670,1032473428561960299613580075044),(671,864790095777169465),(676,115154353768896178218868777),(677,4612172441275964235818),(678,6490925734386287186057427394478139),(679,819750801170038951),(680,5192893615759725788667999006605480),(681,1117015867118518361),(682,76775977033000536056504413),(685,1144046262451822692),(686,860287595661549730),(695,4612172464368527048740),(697,518632535044709357305427838983867768438804),(699,5050914273256482156176360212389985),(700,54407270255861656078426177),(702,106663500783767),(703,107599010113662765448470569),(705,107603031841645752912257078),(716,1121520015763841193),(720,1121528811856863385),(723,7464481391734346883939873338064937),(727,7527127369369341255836),(728,37782916652443498103365680),(729,76171182081803196117499977),(730,96717644530288698296041501),(731,5152326321276806813888465446568062),(732,37782658542159247035506729),(735,37782916828106975730901033),(744,118780540864369113610452996),(750,15571083415),(751,1947341606001797778061369811271684),(757,77380144830938067863404719),(758,5213195822731418759518608868155464),(767,129205301231772),(768,3449189),(781,102767992727044730833797205),(786,140202833862830),(787,2454451367926048846945140697661481),(789,9372081019710080008285),(791,139103993028781),(792,9187564022331767832712),(797,2039860),(798,29319808815912930834153497),(799,30528955996465790372356121),(800,17047683198),(808,633893310419711282147162030256),(812,72846082666534654589804701),(814,75264524615074074403963049),(816,869297544701984918),(819,75264192573685146215563457),(827,495234050795078152159597756488),(828,1603340847951945733),(829,16107167856),(832,127556637876387),(836,7140032174809002039936242764709980),(839,14020088508101866299483),(840,38884340966943369864263296520431534139),(842,17114800321),(843,77078319276470423518953655),(845,4868332966094153579178642782421054),(854,36225763251205354675166584226892439608),(868,7822320290747986255896),(876,36225763201684126326292529342530912296),(877,309517956997884121699099852828),(882,15101313225),(885,2271899778577775211282198008299524),(889,2031716),(890,139104396091548),(892,1139543210836107437),(893,138554573168874),(894,129205368479914),(895,1144028117692047542),(904,58490900147504206245070864889816981528),(905,127558315786431),(908,841850007206747510060953804840),(911,111225344864161882050142255),(913,111225861386504544165683241),(916,72846525401904322818277536),(918,810731503931039785),(919,11585118262331840045098),(926,14020088508101866037307),(934,16644964464),(935,8228067607675428683934),(938,129758144225455),(939,9335115474518916210876),(943,136904298971343),(945,8892393616749081665712),(949,132507057873052),(953,9187523507530461880503),(955,14020088499304699224117),(956,7822239241349198676025),(957,140754602959031),(958,309519166034519324155938824265),(959,17114587310),(969,129758144028835),(970,3121499),(975,1058456975590129831),(977,136905305038960),(985,107603253337730461379420212),(994,14351864145614343290884),(995,113262516822174),(996,4382581011548450427458792370138170240649969668),(997,12080578612),(998,14647012050793696116740),(999,28135032820598249706795323529964865252462692450308),(1000,14942159955973048942596),(1001,14794631044877875544068),(1002,15089787958356128956422),(1003,37783101322573159686963280),(1004,1896066026564132884),(1005,3481897),(1006,3514709),(1007,3547457),(1008,11806208973589176557600),(1009,139654889652348),(1010,101167352062105),(1011,309519166034519324153791078441),(1012,14315015698961427202052),(1013,14499483139698522718212),(1014,9445818463005818986669),(1015,14794640053176776130566),(1016,14942204997467551956996),(1017,4828646273487268707177574572442548048733716484),(1018,14351918195407746891782),(1019,579387977797812130688010534940),(1020,14610172612439680614406),(1021,1896029738250698771),(1022,1932084926770348099),(1023,139103322218668),(1024,129661279064764051601571908),(1025,3121433),(1026,9445818462457673760939),(1028,138554573144173),(1029,104465887043737),(1031,3449113),(1032,3514649),(1033,3383643),(1035,107598382910851810100584484),(1036,3416379),(1037,927844338582708382),(1039,7600927854263769931926),(1040,3416411),(1041,16107626601),(1042,17181958239),(1044,15121510078609214046209153087049875460),(1045,127556302397623),(1047,3449129),(1048,1711436584052072507),(1049,3547433),(1050,3186987),(1051,15570755759),(1052,8892380082308417642658),(1054,72542928631195542101860405),(1059,16711606425),(1060,3449141),(1063,3547445),(1064,3449143),(1066,3383611),(1067,1116993324109987880),(1069,1711436584656052269),(1070,100063880609846),(1071,13825851550),(1072,16644489343),(1073,17047683254),(1074,8301926641564237709462),(1078,1153058409375342745),(1079,1135043461243666541),(1080,30528513220554930210021401),(1081,30226023524740091458338844),(1082,106389051217824414873919509),(1084,136903828127828),(1085,9445818462457674080461),(1087,3449161),(1088,3481929),(1089,3514697),(1090,13490380969),(1091,138554573168797),(1093,11363577188362316185625),(1094,16174735529),(1095,12214853732),(1099,123709958037711),(1100,3449173),(1102,26599504284292136235868180),(1103,16711606441),(1104,1085496718383489200),(1105,58337681405927365620785305),(1107,981901275388715101),(1109,8892199939422498898084),(1110,2892123),(1113,127556839129246),(1114,3514721),(1115,11584848046354197815322),(1117,109413085233310),(1118,1715930838636208164),(1119,2924885),(1122,4612100382582213353508),(1123,3416427),(1125,3481963),(1126,1058458075168858268),(1127,3187055),(1128,75264487572959441022066772),(1129,4056932568687735245241479412228150),(1130,17181958303),(1133,3481969),(1134,113262651236539),(1135,1139516821147672730),(1136,1860038329325281306),(1137,5192893616666457123424463413010607),(1138,30528513220560428238020649),(1139,13134568226422339772457),(1140,8892389111500992372895),(1141,9150512907099087233144),(1142,9150665994297548857451),(1143,132506923384988),(1144,15772237997),(1146,100065961246871),(1147,9298212978621948969053),(1152,3383679),(1153,41875225666782005251897739189076607032),(1155,93091900251240875556249641),(1156,94909827262544455701856282),(1157,9150593988936487600278),(1158,132504641593502),(1159,1085496715363246236),(1161,127248740574240971621597269),(1162,4612194980717128228937),(1163,9187334326103434567733),(1164,109413689254046),(1165,732891939054790170753278222374),(1166,76776087785529172307804286),(1167,130307698933963),(1168,18776927656597554358921924727409786884),(1170,9371999915327724838936),(1171,34156213169750182262906953),(1173,7464421968192137669240746486276137),(1174,15570690219),(1175,8892389111500925165755),(1177,1589821251902939156),(1179,1116998272918429749),(1180,76776087826070363704721534),(1181,9372026982009962094644),(1182,140754602696879),(1183,4612167960768899620909),(1184,15571026118),(1186,4612172440176251281428),(1188,37783101282013821784203305),(1190,13134550210372683980836),(1192,15571026115),(1193,2810166152813518415152918791677866819080388649),(1195,140204444467393),(1197,37783101295547712759570500),(1199,4612172460519766843466),(1201,37222805972195599452026996823521927188),(1203,4612172457220829257748),(1205,1117015866313211993),(1206,1080963974650896493),(1207,13288988843),(1209,76776087785511577974014078),(1215,7140002459411470432600196339433524),(1217,38387564218865824685367337),(1221,14020088508101865988149),(1223,4543811937764574092231921590517896),(1225,17181958369),(1227,108864470442135),(1229,17114800353),(1231,9408974497960619925628),(1233,104465887043753),(1235,122060287893705),(1237,106390158035981836895903769),(1238,140201558532283),(1239,140754602803387),(1241,129205368479919),(1243,84628386424216047893815318),(1245,842274297670394025),(1247,29319919527918514207105049),(1251,72846488539933674329956520),(1265,127555631071383),(1278,16711901371),(1279,2810190654473408137149631704939270068878712873),(1280,37782510914144219571716121),(1284,136902083248192),(1302,13356014728647979868234),(1303,9445818463007631278266),(1304,106389051208818865893277727),(1305,136905304703060),(1306,309514329630160983305084117017),(1308,17181958331),(1309,163145237663909266684146422120775796431394098423275561),(1311,2810232852477831613026180840259886213025824865),(1369,139654687866964),(1370,9371927890719908044893),(1371,614074481177551579073395228692),(1372,118760544854169),(1373,1144028117692047546),(1374,140204712665263),(1375,139654687866932),(1376,14462598659850004201478),(1377,1582191371073917402547305542893572),(1378,732894659137884303668652851236),(1379,1058448729051619482),(1380,1116998264529788969),(1381,1711436585125814325),(1382,14020088508101866037301),(1383,58033051441885882312204330),(1384,1058465773025509546),(1385,15533302540930449915957),(1386,4612172458870365184074),(1387,54405831342273760881811497),(1388,8043645209528924586047),(1391,13134644787616005333065),(1392,9298240000213807407177),(1393,14899789913),(1394,3481957),(1395,539805937576382758785601699930),(1396,77380144830929270830645416),(1397,17114292383),(1398,8264952076524132671509),(1399,64080447956958929583538303),(1400,140204713058526),(1401,4612100382582213353492),(1402,140204444623070),(1403,3383659),(1404,1139534415615500477),(1405,1711436584656314445),(1406,13355951676603929239594),(1407,1535779156154605642),(1408,106663500832919),(1410,13134550210373489336356),(1411,11363757331797856657444),(1413,122060287500441),(1414,986394981894971547),(1416,17780270328602092265278209970992627716),(1417,140204713124027),(1418,841869957139629289039084060778),(1419,3416405),(1420,9335137998565172584641),(1421,136905304703000),(1422,136355549610089),(1423,59157542425965668668418956558481399861),(1424,100617462030486),(1425,16174669993),(1426,5111721881337973624267111188856956),(1427,841866934382241268115551289397),(1428,113262986780830),(1429,869299193969549462),(1430,1148524020402397338),(1431,3416445),(1432,1589839394046124092),(1433,14899765398),(1434,841863307161880392237333520437),(1435,123709957791897),(1437,14020390286112150356027),(1438,6490787066965084969836955658838069),(1439,4612100383681926307882),(1440,77380107905920324603486367),(1441,3416421),(1442,873803341943267476),(1443,123709756735638),(1444,3416373),(1445,1715923141249425434),(1446,1008926177526521949),(1447,67706044436820298564018201),(1448,1900745),(1449,17181958351),(1450,114856808354489731648561244),(1452,881477387238222785781984559157),(1453,869297544769233046),(1454,3121493),(1456,67704458093397199984959529),(1457,15570755747),(1458,130304208838818),(1460,13490380953),(1461,628949711138946845868563333205),(1464,103366643802266),(1465,819754096348921913),(1466,1622055),(1468,9445818463005818871979),(1469,9445818463005818880169),(1470,16174882982),(1471,9445818456959310561487),(1472,117111277166742),(1473,99136086627477145067790406),(1478,131954818482281),(1479,1974473),(1480,1144024264971460649),(1481,114855037223830736052527196),(1483,96718677692073663307112473),(1484,1900739),(1485,1900751),(1486,113813078073507),(1487,15570690211),(1488,8560158545546440941704),(1489,14228742341),(1490,3187019),(1491,11363649259700249501721),(1492,14093884489946221781051),(1493,32644723700696387932299305),(1494,32644834507272614469509145),(1495,562164749229097569010686127702842412154884),(1497,13134590746069744394313),(1498,196271215050844),(1499,4612194982366664163396),(1500,32644834507274265884696596),(1503,1711436584052072501),(1510,106115624263849),(1512,104465886994582),(1514,123159329726664),(1515,864788446912536744),(1516,104465886945430),(1517,13490503849),(1519,11806208971939237896224),(1520,4612194980716792586308),(1525,13134563722822712729677),(1526,1711436585126076501),(1528,13134568226422340034633),(1530,14899912905),(1532,111225344855152483302449200),(1533,111225344864161882050404425),(1534,77380144848956865627381960),(1535,15571083455),(1537,140204712902849),(1538,13289054371),(1539,106389051217824415880568857),(1541,12544240884268300673097),(1542,17114734817),(1544,4612122914324849532953),(1545,106389051217826615239647257),(1546,1891580569146892341),(1551,1013416031312617608),(1552,30528513220557679190515753),(1553,9187383865151929393300),(1554,106389641527148872808964169),(1555,11363577186163292930073),(1557,15772237933),(1558,13134568226422339837993),(1559,117111277412505),(1561,8892393616749081665711),(1564,3121505),(1569,16174620838),(1570,1711436584052023349),(1573,4612181473217049231402),(1574,864793391560163391),(1575,4612100396326712680473),(1577,1711436585461702748),(1578,102762421323924269040869396),(1579,1715922041469313092),(1581,37783101282031965873807433),(1582,16711491750),(1583,111225344855152482161532969),(1586,15570641059),(1587,932356736383549611),(1588,119860459299015),(1589,3023169),(1595,257522057127387094765193830441),(1596,257522056942901639629588832297),(1597,12544240887017348177993),(1598,140754602647727),(1600,106115154305177),(1601,138550679953532),(1602,1153058407294771353),(1603,9371950397727291424942),(1606,111225344864161881848815657),(1607,104465954169001),(1608,3121521),(1609,37783101322573159686864956),(1610,9445602264933326889115),(1611,8892375602350102421680),(1613,37783101322570960462118960),(1615,1058450378654703779),(1616,954869236425367636),(1618,1711436585126076507),(1619,855787295844130979),(1620,116560313409685),(1621,8634085152667758051421),(1622,1058450378654703791),(1623,1541621601013594069809542570573828),(1624,77379554359468630784475293),(1626,123709890928812),(1627,1711436585461702716),(1628,11363757330148387692569),(1629,1711436584387518493),(1630,122059751022794),(1631,112162871140533),(1632,77380144799411771899748512),(1633,122608164495519),(1634,864793395117137981),(1635,65289410679062857581273236),(1636,129758144454863),(1637,1695910),(1639,96717644530288698296016921),(1640,954870333856481429),(1641,1062978718501462174),(1643,13355951676603929239626),(1644,72846082657525255842046111),(1648,457394001761455872600189615078820624539673),(1649,9445818463007429632169),(1654,2292152470062705267505270049783812),(1658,14832672962),(1659,9150593986731625611357),(1660,11363649248705535975465),(1661,819754099503210553),(1662,1116998272919437369),(1667,21103076649220553042591711637287256068),(1668,1008921229187940551),(1672,104465954168985),(1673,106115624263833),(1674,13288988841),(1675,12544200349672429494301),(1677,122060287697049),(1678,122060086370457),(1680,6198790602642570936341),(1681,12544222869869589602329),(1684,13134536690777708634148),(1685,309517654766546325379436159044),(1686,29319845709401078253256729),(1689,1116958681842655269),(1690,107598382910851808959569961),(1691,111225344864159682825822285),(1692,812120101089506725772176728089),(1694,1900583),(1700,7822284278442500808763),(1701,8855491103255029473344),(1703,254427431837355166972089606210977398781048151655628804),(1705,633897843965326329546490314912),(1707,27808540860932401333182484),(1709,111225787599531549674766384),(1710,7822284278447064383545),(1711,104465886945433),(1713,9298240000219713241181),(1714,12544200349672429494291),(1715,11363577187812560371741),(1716,1715930838636208196),(1717,77380144848956864553558189),(1720,309514329630070912962005499929),(1724,93091900179183281316896793),(1725,10920940896787183771655),(1726,13289054383),(1727,6490965342422546231178928872407093),(1730,812120101089475198925517692953),(1731,12765583799854018551837),(1733,96718751479049958145302553),(1736,96718751551107552183230505),(1737,16711925961),(1738,2040009),(1739,29319587364915352709799961),(1741,11363577188362316226585),(1742,17181958379),(1744,14056855885013754445856),(1746,999899733798666390),(1747,104465954169007),(1748,533617251951746088415985527143536703905817),(1749,1878069771674411100),(1750,50516667710399487297460785818942865416),(1753,14020088508102268952661),(1754,11363577184513220182041),(1755,13134590746069744132137),(1756,96718234826099057001693231),(1758,1116961435118608493),(1759,111225787599531549473415248),(1760,16710926420),(1765,7969853728537095381128),(1766,15532721495754548740121),(1767,11363464596172608577555),(1768,1121496923871936648),(1769,127557174673566),(1771,17114456254),(1773,1711436584655953965),(1774,1711436585126027349),(1778,14020088508102268690485),(1780,15532644956004581548073),(1781,104466155413658),(1782,12544222869319833788441),(1783,8322482276),(1787,13134644789265474297892),(1788,16783227622449898147299546207893897220),(1790,2535568624824790168057856701931545),(1792,869297544769233062),(1794,309515538334565629152750641193),(1796,96716463925156082222358553),(1799,139101912670395),(1800,9408956483562110443640),(1801,13577312604388730855503),(1802,12544348970109601751060),(1805,1711436583985127484),(1807,140203907358903),(1808,1646758),(1809,129758144192687),(1810,112163139592379),(1813,9150395774467387613225),(1815,869299194237984938),(1816,1139516821349032106),(1820,75263934175139728844816520),(1825,117572721930475793989894150),(1827,13356014728647979868202),(1828,13134536690777708732457),(1829,77380144830938067863404720),(1831,864791194214801465),(1832,19647332235249631598346276),(1837,37782916828106974120386619),(1838,96718677547956825762471984),(1839,1148547110146531482),(1841,140202632241335),(1842,68009198652322638539915417),(1845,176480005750844),(1846,37782916652445147639250992),(1847,1121523865665151129),(1849,127556839202974),(1850,1878069771338784859),(1851,123709756465305),(1852,594281343638898662748470952072),(1853,106115422937241),(1854,1080969476504428716),(1855,999907981746692263),(1856,122059079803063),(1857,67103537305263849730162838),(1859,343044507260271390135932491307052562858156),(1863,9445854489604351402137),(1864,1121528813467279513),(1867,140204444229815),(1868,1441187618913452049),(1869,11584848044704527540250),(1870,954876382378442836),(1871,140204444623038),(1875,140204713058494),(1876,9445854494552153727129),(1879,140203504656559),(1880,9298240007367345021140),(1881,7084405511049885106344),(1886,8560081976655522889765),(1887,127557174812830),(1888,111225344864161332093001769),(1890,762638771867976949219611312224),(1891,114857251076368393546211388),(1892,113261980008599),(1894,109963377631304),(1895,11363577185613537116185),(1896,76170148956027783652507772),(1902,76774611865835098239860862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475458 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1c1c286e30fed 0x288c17b8af30916 0x3044d58577113e 0x1d0405488f70ae2) (w 0x249431b87090e16 0x2a843c187431276 0x2d52245c7030e7e 0x2a8447b8b150072)) (q (w 0x22bc44c8b2f0e82 0x18dc3a1848b1162 0x98a245c7030e7e 0x11520ccc3c10332) (w 0x162c3b344558e06 0x352c2c2c7b90aef 0x2a840628455189e 0x1c0c2458a890e7e))) (q (q (w 0x1d040548783124a 0x122c2c58a8888ab 0x212476745fd8e06 0x288c3b681d911f2) (w 0x1d9c19388090ab6 0x2a8406287b90bfa 0x122c54489250e7e 0x11543a080a90e06)) (q (w 0x352a245c7831276 0x2a8422a848b08fe 0x1e0c49d87030e7e 0x23418589f088ab) (w 0xe40b4880903d6 0x30422a85cd14fa 0x249439f8aa11276 0x1d0405487030f06)))) (q (q (q (w 0x19ec38184510e86 0x1d0451a8a708153 0x29fc58d80fd02d2 0x11464cd8a8b001e) (w 0x1e5c5ef8605019d 0xee41dd88130fbe 0x13ac47988ff075e 0x6945df80bd118a)) (q (w 0x114452784f506fe 0x24c44b88a2505ee 0x2a2c2e48b1b1362 0x28340078a7f1336) (w 0x2aa43a1873f154e 0x28ca067ca9d0152 0x33c74b8a4f1822 0x1cfc5538743141a))) (q (q (w 0x2c6c554899b1516 0x181432340cf8152 0x10241d7871b0f2e 0x98e1bf81a504c6) (w 0x23f447f88b50fbe 0x282c5268bbf060e 0x282418382628773 0x226445a87df1bda)) (q (w 0x314c47c88fd11fe 0x98e06785c90772 0xeee4cd8b5112fd 0x98c1dd8dab115d) (w 0x33c06280f90772 0x28fc4ea42638b92 0x20245c68035022e 0x1d043ae81ff06ee))))) (q (q (q (q (w 0x157c06280cf0cfe 0x217c26f83e90ab2 0x28e4007846d08ca 0x31433e8aeb04c6) (w 0x3c65583b884c7 0x2a821dcc9d51512 0x266c3a183b90e7e 0xee606780a91546)) (q (w 0x32ac131848102cd 0x27c4505873f1542 0xee4423833f066e 0x3c4cd8a7d1512) (w 0x33c0548aa3149a 0x50c2a48a188773 0x50e0b483b113c2 0x27ac34c8a3b12a5))) (q (q (w 0xcfc6ca826314b2 0x33c368800f066e 0x31ac2d342638772 0x1b4415384350802) (w 0x53421984d88777 0x4a4092892110aa 0x23cc35c823d02e6 0xdc427585b111f6)) (q (w 0x172428e8de5159e 0x27ac4f389e113be 0xeec4888985128e 0x98c0b48cc50286) (w 0x3654423870505e2 0x266c0078337067e 0x50e1dc80cf0da2 0x50c5038b6113d9)))) (q (q (q (w 0x266c19b833f019e 0x27dc09e8a988287 0x50c5478a651422 0xcfc19b83b9019e) (w 0x27fa09ec99b1b2a 0x290c4f286d10d32 0x266c09e8a531492 0xcdc1dc80cf001e)) (q (w 0x2a44b98d95067e 0x4f639f8337067e 0x24e20a1c0c11771 0x1d04054873f03d2) (w 0x276c6f68a74829b 0x1db45418a8f1422 0x230457287dd11f6 0x12646c94263866a))) (q (q (w 0xec51f84650b1e 0x31402483411046 0x202413183b9019e 0x3c4cd87410e86) (w 0xee09e873f029a 0x37f219bc07f1b25 0x29d44e68a450852 0x1db434443bb861e)) (q (w 0x2c5c44c88af11f2 0x4459a83ba8803 0xec19b87b30802 0xee4067880904c6) (w 0x3c3a08335027a 0x1d0c0a6899b0e7e 0x1d6c3c7891c8077 0x2a42c585590e7e)))))) (q (q (q (q (q (w 0x3654062867d0e82 0x1e5c0c78ebe827b 0x53633e846d0ac6 0x4458a8b1f0775) (w 0x2024131840115ce 0x263c08c4011866a 0x24640ff80350022 0x53431a877f0bba)) (q (w 0x1d04067800f1336 0x1d0c33e8d950cfe 0x31409e863b0e7e 0x52c04140118076) (w 0x2a8c52a8a67155e 0x365439f863b0022 0x463a080cf0152 0x1d9c33e85590f1d))) (q (q (w 0x1cfc054891d0f4a 0x161406287410022 0xee00880c516a2 0x28ac509887113f1) (w 0x156c53389dd14ee 0xcc4054899b0e82 0xcf41938d950676 0x1172041c0110076)) (q (w 0x25244e140c58842 0x1c1c38280c513a6 0x5a436c86ad0d22 0x2b9c39f80fd0236) (w 0x2a402c830f0b6e 0x2e3419882f1019e 0xcf41938d950676 0x1d0404180110076)))) (q (q (q (w 0x1e445ff878e8023 0x50a02cc7a50077 0x52c50940838aea 0x14c41f88ae88153) (w 0xd72062c6a90f6a 0xa6433f40cf828e 0xd208dc35d0316 0x5ac3348e390922)) (q (w 0x864139806b02de 0xcf40da841b082e 0x33d466c413d9cde 0x124195845f093a) (w 0x31429885a10cce 0xf52062c6a30b36 0x1d0c054414381d6 0x2a142e6876d11f2))) (q (q (w 0x1d0436e8a770072 0x1720a3cd9514ce 0x1d0c31d80a911f2 0x1d040b48d9514ce) (w 0x2a6c0ee86dd028e 0x167c3a18edc8153 0x381452a41479b2a 0x2abc5338edd1cde)) (q (w 0x36543a18a770e7e 0x2a6c34e876705e2 0x2aa43da81470c76 0x2a63a089f90152) (w 0x51e0b4837515e5 0x284a0b5c14b11f1 0x299c2b6874303ea 0x18ac0408a9b1522))))) (q (q (q (q (w 0x2e4429d80a90e7e 0x29da040cab313f2 0x1cfc3a08aaf1402 0x2a454889dd0616) (w 0x2a6c3a18a1303b2 0x1b742df416f93f2 0x2aa4557862b0d1a 0x5bc2d0873f0e82)) (q (w 0x2a6c3a18a130152 0x133a040c08113f2 0x1cfc55787410c56 0x284c054808114aa) (w 0x2064fc8a9b0e86 0x2a63738bb50889 0xba20b7c58d0a09 0x217a074cda701d2))) (q (q (w 0x3b4177820702de 0x776305824082df 0x7d628a86070c85 0x2d1a0ffce2310bd) (w 0x227c04042418afa 0xbdc0a34263801e 0xe453b89dd0182 0x3c509873f155e)) (q (w 0x1d043a1812d0b26 0x28ac04085c50d56 0x299a131c00f04c6 0x162c54889150b1e) (w 0x1a94096873f155e 0x2aa40408a9b14ee 0x98e3a0800f04c6 0x1f44c2889f1319)))) (q (q (q (w 0x89c4ca432b8616 0x1a9444f8e6f131a 0x260443981d9130a 0xdd416582cf0656) (w 0x14c048804f00a2 0x89e038806f00da 0x39bc3d186dd1675 0x1dca195c6a51d22)) (q (w 0x26544c68e390892 0x241c67c82f105ea 0x2cbc162832b130a 0x26044d4859f1692) (w 0x26d411380b10182 0x2d242e989a5007a 0x338a113cb2f188a 0x1d044da43318d42))) (q (q (w 0x89c4ce8337807a 0xee6362804c844f 0xedc366872f046e 0xeee40c8b2f1596) (w 0x1da420bc3351889 0x287444f89ea8843 0xdd44e7807d1b36 0x262c53f442994d2)) (q (w 0x10a4737869d14f6 0x3702214cb49165e 0x1e8c02e8e1b0dba 0x10ce1ba8e6f0d3a) (w 0x10d65978e1b14d9 0x262c33d869d0aed 0x10a43dc8375086a 0x34842474445965e))))))) (q (q (q (q (q (q (w 0xb2c58382c5120e 0xcec21a844986ea 0x10a4219844505e2 0x10845a48b2f06ea) (w 0x10e46224421965e 0xeec59787690842 0x279419589c88843 0xbc416589070182)) (q (w 0x1a743da858b0ece 0x2914525898b149e 0x1da416283490642 0xeec5a48b2f06ea) (w 0x112406089d28643 0xbc419d833d0596 0x37444f7432b86ea 0x366c0258a21039a))) (q (q (w 0x274c2cd807d1116 0x1ee41ba8e6f0ece 0x274c73b896c80fb 0x1a944f78d9b00ba) (w 0x2cbc1ba807d0d3a 0xc842108b490656 0x2c6c6cd89f280fb 0x15dc1ddc69d0d4a)) (q (w 0xdd4195807d1316 0xc843dc8b49165e 0x112418589e880fb 0x1a747378485139a) (w 0x2cbc162898b14e2 0x29b403e83211692 0x1a74517407d80fa 0x3b1c53887b70657)))) (q (q (q (w 0x1743668a6d1316 0x2cbc1ba87690692 0x28ba210c07d0642 0xd2402e8ec70d9a) (w 0xeec03e83750ed2 0x2d242108b2f1316 0x358c62243bb86ea 0x262c1dd84298ed2)) (q (w 0x10a43db8b2f00fa 0x1f41908b2f1316 0xc843bb8a868643 0x1d04597807d0842) (w 0xc864c58aa880fb 0x77c078855911d1 0x2ac35282630cfa 0x3c6007808103d6))) (q (q (w 0x4b407883211535 0x3c04086a50e82 0x105a078c07d165e 0x3c459787691336) (w 0x1aac0f4876683bf 0x2a1470d8a7683d3 0x1f4597837503be 0x77e3a080f181e2)) (q (w 0xdd43b8803d19ed 0x98e00781df165e 0x992190c03d1501 0x2b0a132c79107be) (w 0x29ea1ddc975126a 0x98a20bca6d0b9a 0x1eac1324263981a 0x1746de8aa484cb))))) (q (q (q (q (w 0xf4597826303be 0x17436e86f284c7 0x1072210cb2f03be 0x2214c42104c6) (w 0x1a4c403883b160a 0x298c3e987f10616 0x22345c78ddb13ea 0x2d0c01e8863152e)) (q (w 0x98c0ef82271032 0x135c214801f0592 0xdd4167877102ae 0x17402686b31692) (w 0x3cc0574001965e 0xc8c10088aa82af 0x22344fa442990c6 0x98c00088631a66))) (q (q (w 0xf40ef8421154a 0x2abc3158bbe8003 0x295456988f90e7e 0x7141124263957e) (w 0x1aac3188743046a 0x71619d87b7057a 0x2a6c0e289151551 0x2abc5338a910102)) (q (w 0x1cfc025826314ee 0x8963a0858f0b26 0x23e40a58b5114cd 0x2452a8aaf177e) (w 0x204355873f0c56 0x2655f8741044a 0x2daa096c6a50259 0x24352873f16a2)))) (q (q (q (w 0x4b45488ab514ee 0x16b2004c081044a 0x1fd4254811f0c16 0x28c154883f174a) (w 0x1d0400440a384c2 0x2043da81e88013 0x5ac565414b8012 0x39bc3a18a551426)) (q (w 0x1a943a08a670012 0xacc4ee416b8102 0x2abc54d86dd02d6 0x284c3a08a7714ce) (w 0x162c0a5416b8e86 0x2439f816b1552 0x2c4611414b8e82 0x22cc51581ad09da))) (q (q (w 0x1abc2e680ab113e 0x386c47c834313ba 0xdfc53b812d150a 0x295439f8aaf157e) (w 0x166c3a080810b32 0x1904004c0090296 0x4b612583628103 0x15120a5c65b0ec5)) (q (w 0xf44da416b8cde 0x85422c8b74835b 0x230c441883308f6 0x1b742218d351182) (w 0x26c44cc89b9133a 0x1a8c39f874103b2 0x23c04a863b0d3a 0x21cc0d686870126)))))) (q (q (q (q (q (w 0x1b40378071009e 0x26d20f4c05100a6 0x2362112c03d0e7e 0x7a433f42359bd2) (w 0x26042d0899884c7 0xc2c3498995136a 0x84410a8305061a 0x8460ec8093011e)) (q (w 0x1b143b58139123d 0x89c4c883630d96 0x98c0f78211105a 0x21cc4c482251372) (w 0x1bc038804f03d2 0x856028805300da 0xe3c4ca830507fd 0x264437e85ff075e))) (q (q (w 0x20b43ed822710d6 0x98e1b380930122 0x8541318d3d0421 0x14c027805110e6) (w 0x7a4038806f00da 0x8564c482251372 0x268470d87411339 0x2cbc01e89b513fa)) (q (w 0x19fc0f78211105a 0x7a411289b906ce 0x9b40f4867f038e 0x14c027805110e6) (w 0x2624038806f00da 0xc1474c4263842a 0x52159c7db10d6 0x1edc5ad830d992a)))) (q (q (q (w 0xf44da89fd064e 0x89c4c883d1072e 0x19fc0f78211105a 0xd0e11289b903d2) (w 0xd0c4ca837f0565 0x7bc0e482090422 0x7a4105867f125a 0x8544c482251372)) (q (w 0x8d20f4c9a904c6 0x13c439868d0dba 0x14c036806f00e2 0x26240f489b100a2) (w 0x1a3439282251372 0x7a44d888730dba 0x14c027809500a2 0x24c038806f00da))) (q (q (w 0x6b43a182251372 0x8463a181ac83d3 0x1b4029804f0db5 0x3a6210ac07100de) (w 0x8961bf83051cd6 0x38544c880391341 0x40c4068b17044e 0x26644ce80c10aea)) (q (w 0x39bc06287411302 0x89e34e808f0122 0xc2c4c688471301 0x36dc4d4423585ea) (w 0x4439088d90c02 0x25411382639362 0x8944ca820b0126 0x7a43fb8215046a))))) (q (q (q (q (w 0x14c037804f00da 0x98a113c05100e2 0x1b43fb8093012a 0x1c4029806f009e) (w 0x1db2049c1e900a2 0x3042e981031006 0x36544c0899d061e 0x1a743db886d0e82)) (q (w 0x8d411389a50126 0x24410a8225132a 0x13c03687f7011e 0x144038805300de) (w 0x13e0f482111312 0x13c028c73f1371 0x4d4035404f835a 0x1b62f9809a80a7))) (q (q (w 0xcdc4ce89151351 0x26f44cd89a51362 0x2662037c03d136a 0x2614352806f16a2) (w 0x1be01e89b5009e 0x1bc038c7a10075 0x26d402789850d4a 0x26d402889bd007a)) (q (w 0x1d444c64051807a 0x26d40278985113e 0x5fa027c051007a 0x1d6c0a640518efe) (w 0x2882037c77f1b3a 0x1a94037408f91a6 0xf543e0406f8156 0x1cfc2c980eb0ece)))) (q (q (q (w 0x24e5c9876c8123 0x24c21c8acd082d 0x24604888ba812b 0x2efc0b489fd1699) (w 0x1d0431d8b2f03be 0x23bc4508c688137 0x2bc08c80c90442 0x3ac2b1818d030e)) (q (w 0x2e6445d8593010e 0xcfc33f81fb0122 0x21e03780ab0d4a 0x2bc0588377028d) (w 0x18ec39f8bff031a 0x2c9a048c7410e86 0x23fc44c87df1cba 0xebc36683c511f2))) (q (q (w 0x59429981950e66 0xa7405780dd00ce 0x1dac5fe41039c96 0x1d6c081812f11de) (w 0xcd43f180910ac6 0x1d0c10e87410c76 0x1cfc58083d516a2 0xd3474186028123)) (q (w 0x18b40e78b0d07e6 0x2c041ea80910072 0x1bc352867f03f6 0x217c44f87410e7e) (w 0x2c457940918156 0x2c9466280af0aaa 0x2c0410e8039161a 0xaac06087108207)))))))) (q (q (q (q (q (q (q (w 0x24c47e8573116a 0x4be18783350fc6 0x155446282c31d79 0x2c9466281fb03c2) (w 0x2ac09780390206 0x12c10e863b0012 0x1d0420e86a516a2 0x227c037873f0e86)) (q (w 0x354c3ae8e788207 0xf54580818303f6 0x24408186230b16 0x11b45a8885f0096) (w 0x21c05586a508d6 0x2a2a043c6a50cfa 0x19f2048c74106aa 0x1b7408541038d4a))) (q (q (w 0x1d0439f8a751b82 0x1d441508a1e8217 0x23c514412f8216 0x23e19a830f0ea2) (w 0x295c6e086dd04cd 0x273453a8a6b14d2 0x1cfc3a08091011e 0x162c3dc8d52811f)) (q (w 0x23c0d78623028f 0x51e0d78146811f 0x11ac58081fb18b9 0x40c23680ab10be) (w 0x2bc25b816c829b 0x7ec58685c30b7a 0x18b40a3814d0cfe 0x11b442f81c5011e)))) (q (q (q (w 0x2ac025810308d6 0x1d0439f806f0012 0x1a945a88087113e 0x10f444484a8811f) (w 0x256452e85a90faa 0x151c227856d14b2 0x23cc2b988991026 0x131c641877111f2)) (q (w 0x9b41d5806b1942 0x32445185ff06ce 0x1c2433f81fb0442 0x5c419a86b30e16) (w 0x1c4c097804f0162 0x158c08c81150c0a 0xcd442f80eb0356 0x19f412c846b08da))) (q (q (w 0x39bc2c987b70122 0x1a945a8808f10da 0x227c3a180090156 0xcec39f806f0e82) (w 0x1cfc5404087810e 0x4c425a806a811f 0x246129824b0276 0x1a7c39d82930f21)) (q (w 0x3ae01e89748193 0x1dfa081c61f166d 0x4be3c8878f0eaa 0x252a0a3c751129d) (w 0x5364b4835b0e86 0x251a0a3c89f028d 0x25e44aa8147029a 0x1eb43dc897d12e2))))) (q (q (q (q (w 0x25620a6c99b0f6a 0x23ec46d8bf91b2a 0x1f040078961194a 0x5344b283fd054e) (w 0x1a344bc86dd0e2a 0x1d044ae416592d2 0x21f45978bed02db 0x5344b2857b0066)) (q (w 0x25644bc89690dba 0x1e943a8897c8067 0xcc4a18847129e 0x1a340b289551b2a) (w 0x24540b6403392d2 0x25e40a6896512d2 0x5b65a8895882cb 0xcc4a386a502ca))) (q (q (w 0x6c404d882c8067 0x252c0a68031005a 0x1edc4aa89690e86 0x26c349816c8137) (w 0x251a04dc9690d3a 0x1e844be809b028e 0x1cfc4bc803312e2 0x26e3528e8e8067)) (q (w 0x1d045a18b0512b9 0x51e6bd81d9105a 0x26c4a382f50d26 0x164c3a1894f1296) (w 0x36544ac8969108e 0x39244ae409b8066 0x5364168b430e82 0x1d0c4a5830b028d)))) (q (q (q (w 0x25a4349809b1286 0x51e4a38d9512b2 0x1a2c4b0877d12c9 0x1340f580110b16) (w 0x21c3b3897112f2 0x1a9419d81c50e7e 0x12c4ac8969028e 0xce0198d950136)) (q (w 0x15d422180c109b5 0x252c3a0821d12ba 0xb40178743113e 0x250c6ca895912d2) (w 0x6c2017c0330136 0xc4016894b029a 0x36544ac89690d26 0xcc4aa802f128e))) (q (q (w 0xc5a016c0eb0e86 0xa3c134402f836a 0xce2c885608063 0xafa04dc3d306c1) (w 0x19d2075c7390132 0x51e54c8a7508a6 0x51c0a6c04d0ed9 0x1fa20a3cb43165e)) (q (w 0x13c3f54165809e 0x15e027805682db 0x1f4a0b8c04f0fe1 0x13c03b417f809e) (w 0x13c3f74077805a 0x13c3ea4187805a 0xb43fa418d805a 0x13c3fc4195809e)))))) (q (q (q (q (q (w 0x13c56041ab805a 0xb43e241ad805a 0x73e01687cc8363 0x1f42002c02d0009) (w 0xb467641df805a 0x7a602785de83c3 0x7ae027802d1a0d 0x7ee027802d1a9d)) (q (w 0x145a108c04f0ba1 0x13c0134215809e 0x13c0124027805a 0x13c5d74025805a) (w 0x13c3f9421d805a 0xb40ad4221805a 0x13c721415b809e 0x13c4144225805a))) (q (q (w 0x13c4904227805a 0x13c0214235805a 0x9660278cae8087 0x5da131c02d0f9d) (w 0x90a0bbc02d009e 0x542121c02d009e 0x13c6fc4151805a 0xb41464267805a)) (q (w 0xb421d4269809e 0x13c1b5428d809e 0x13c01687c88557 0x13c0168b108567) (w 0xb4027832e8587 0xcbe02786ea862f 0x28a19bc04f0775 0x592016c02d009e)))) (q (q (q (w 0x6c40b2404f832a 0xcee1be85b48147 0x33ec4fa8e2b144d 0xd0e4768a9e867f) (w 0x2a7c50582f91445 0xd3665f8b7085f3 0x354a1a1c0110685 0x189a1aac56108da)) (q (w 0xdae3a989ef0926 0x217a1ddc19d0469 0x2ba1e2cb9b106e 0x8e416143ff85c6) (w 0xe843ab44218476 0x361c45681a08867 0x142c28682fc8343 0x1e3c3c883d71c22))) (q (q (w 0x1a6436784e4886b 0x291c3ec8c148873 0x227c50e443b8182 0x31541fd8a58888b) (w 0xfee0608a7b1132 0x29fc35587b719c5 0x29ec3b686cd0dba 0x10ec1fd88f91506)) (q (w 0x11121fdc73f1506 0x10ee4cd80090ea2 0xfee1fd857114f2 0xfec222c7431409) (w 0x11263a9808e87f7 0x245452c44519506 0x10ec53c8a7b02f2 0x29ea22ac4491506))))) (q (q (q (q (w 0x226421d8a7918f6 0x1d0c5028bbf11f2 0x115453f87b7148e 0x296222ac4491506) (w 0x3aa222ac45502f2 0x112429d85b30b26 0x11546428a590876 0xfee43c83fb139e)) (q (w 0xcd222ac7510011 0xfee3a083fb0876 0xfea21dc4af0011 0x365452c43fb8e7e) (w 0x211c4e7863b0c7e 0x12bc1fd89eb14f6 0x6b222ec8790012 0xc253447b8e12))) (q (q (w 0x59441a8ba5047e 0x132c1c3829f09e2 0x314c65b8d5b1b7e 0x23ec46b8afd145a) (w 0x22e45728b4315ee 0xb043818db7127e 0x241fd89eb1246 0x29ec2248a830692)) (q (w 0x1a4c0628a588007 0xa7e1fd89eb14f6 0x29a47378db5139d 0x29ec0ec87410d3a) (w 0x213c23fc3fb13d6 0x29fc14f857f1186 0x27ac22e8a790006 0x29ec2248a8307f6)))) (q (q (q (w 0x12045658a468903 0xa7c2bf8ae511f6 0x27ac53d800314fe 0x2a0c22e8a7907f6) (w 0x18ec224845714fa 0x1b741538e6c8007 0xf44186839688af 0x10ec186c32716b6)) (q (w 0x29fc1ad8a470f72 0x29e41fd89eb14f6 0x28142248a8308ba 0x1a7439a44818e86) (w 0xd7412582e1090b 0x13ec07542e18f6a 0xf941f1885f0a56 0x291c20786cd05c2))) (q (q (w 0xc2248a83061a 0x27ac53d8743140a 0x120414f87b507f6 0xb8621d845d14f2) (w 0x1ee4001869d10f5 0xb84712845d14f2 0xb0436e856e8877 0x1124541843b14fe)) (q (w 0x29ec3a18a0503b2 0xb841b383fb13d6 0xeb40b08ac68877 0x12bc24282731d66) (w 0xa7c20786cd05c2 0x28141ad8a7f0f6a 0x29ec22e8a790e86 0x291c00183fb13d6))))))) (q (q (q (q (q (q (w 0x112454180090876 0x14ac3f680ea8007 0xc1f283e310be 0x1ed414f840f0d9a) (w 0x291c257835b14fe 0x1d0c50282e10876 0x27ac53d84491506 0x117453c800907f6)) (q (w 0x1b741e7898a8007 0x27ac53d82c101d7 0x1144001816907f6 0x39220b0c743140a) (w 0x3144258a5915ca 0xfec4f58a7b08fe 0x29a453f845d14f2 0x31622281610e82))) (q (q (w 0x3944366829d0909 0x28140ec840f060a 0x291c56c836f0e86 0x23c3da8a83018a) (w 0x29ec3a9816114fe 0x29e400483fb13d6 0xe001816908ba 0xc160829f14fd)) (q (w 0xe1fd845d14f2 0x1d600187a100e9 0x7640228741114d 0x1a745744045860a) (w 0x5a463e89af0a0e 0x266c53c8af5008a 0x1cfc54180030f42 0x281403a8a4714f6)))) (q (q (q (w 0x1161fd89eb0e86 0x291c02284d314fd 0x1d61fd89eb14f6 0x1d2047c50b05f9) (w 0x2872062c00301fa 0x5a44a482f51d2e 0xfec4f58a7b018a 0xc03a804514fe)) (q (w 0xc84001c451088a 0x8c41388232808b 0x118c294849a80eb 0x24ac5fd89e6818b) (w 0x2ec06180a282c3 0x8ce48988b08463 0x1a143cb87930ab9 0x11e455086cd08b2))) (q (q (w 0x236c4408bb318be 0x186c229889b15ca 0x190c30288471532 0x2b8410586990466) (w 0x15b40078335154e 0x29944cd8a8f14ea 0x2a8400889268467 0x8cc4fb806f1532)) (q (w 0x2a3c5538a6514ea 0x267a119c7411336 0x255c3c880fd011e 0x2ecc5c18aa108b2) (w 0x186c44d8ae51102 0xcd453a856d1532 0x8cc52987a50e82 0x29944cd8a8f001e))))) (q (q (q (q (w 0x1bc4fb408f954e 0x22045d98d391542 0x186c229889b15ca 0x2b84007833514ea) (w 0x266c54789db0af6 0x29940478a990d16 0x1542047c741154e 0x19fc2f58e4b043e)) (q (w 0x1a7401d421f9736 0x23e04782338f42 0xa542a7429f8d46 0xa7c5a8808e8583) (w 0x1f1a047ca29092a 0xa7e28682eb0326 0x592170c0571125 0x1d0c7684225844a))) (q (q (w 0x1d04105808f108e 0xbd444f89f685eb 0x4ec1af408f811e 0x23e6ca808e85eb) (w 0x23a182c61f134d 0x266c22a43218e7e 0xf3e38c89e6875b 0x2d3452d8c5b150d)) (q (w 0xfee007853b061e 0x14ec543844f17c1 0x35a221dc5cd14b6 0x113c3458acd0dba) (w 0x296c29d8a07150e 0x211c50f44459492 0x8cc224c0090ea2 0x11163a184451516)))) (q (q (q (w 0x114629d89630005 0x21343ee844f0a89 0x2bb422880391d8a 0x1d0c5038445061e) (w 0x2d3a187c53b1492 0x12c4e88a5b038a 0x287c44f8b4e888b 0x274452d80090ea2)) (q (w 0xc3c2228a8b07f6 0xfec3a18a0687f7 0xfec007844887f7 0x111421d8002888b) (w 0x1a74436443b9516 0xc3c1fd843b0f6e 0x2efc50b430f9b2a 0x309419743fb93f6))) (q (q (w 0xfea21dca5d1252 0x242e987510e86 0x3b3463d889911f2 0x365400485d3111e) (w 0x1da415043fb861e 0x72436342a18012 0x1ccc1488bd50412 0x53436680870cfe)) (q (w 0x11163db869d0eda 0x1d4450c8c7b1441 0xa8422288f91132 0x241fd8d950ba6) (w 0x24043c542a1861e 0x10ec66389d287f7 0x226445780311bda 0x57445288210826)))))) (q (q (q (q (q (w 0x32a400a875b0b56 0xe5c1868917023a 0x9f41938b5b07a2 0x1db43a180930d1e) (w 0x1dc41c283671976 0x18242e9814d0d66 0x1ddc0b480390006 0x2420e853b0c76)) (q (w 0x14ec6ca8b34802b 0x23e444c863b108e 0xc3c15080150ba6 0x24e42382a0802b) (w 0x1a740498b511669 0x14ec3bb88f91132 0x18ec00a830f0ba6 0x1d74193821e8127))) (q (q (w 0x2d4407a83e505d2 0x24c0b482a1078a 0x31da00ac0150d3a 0x245452140938d26) (w 0x30920aeca4f1496 0x19ca10fc5d31662 0x11f43bf4025804a 0x1a1c026816084fb)) (q (w 0x1a94008814d1922 0x8cc2918ad10f46 0xf7c14c82971d7e 0x164c0288089010a) (w 0x3c18785d31b2a 0x13433b42a1802a 0x18145688917043e 0x24b43d18b8d1732)))) (q (q (q (w 0x1e943ac80ab0f2e 0x1e446eb80511d3e 0x3c001830f0b26 0x18ec3a182a1002a) (w 0x236c0b040ab9b2a 0x53420088fb080e 0x1da42e9804d171a 0x24542bc41618022)) (q (w 0x18ec2f6815d107a 0x3654119830f0e86 0x58210fc0150156 0xc187821f1b3a) (w 0x2ac6ca8233001e 0x58600a8695002a 0x5742a082ed0af1 0x138c2e987690802))) (q (q (w 0x16411987430a76 0x1a94037804d1b2a 0x54007830f02c2 0x13e43eb40158156) (w 0x7c2a3405989e2 0x21c0e540ab8046 0x110c349867082bb 0xd9c18680ee82c3)) (q (w 0x31145df8e1b02d2 0x3be00185cd1b2a 0x5a41b380390619 0x18ec29d8c450ee2) (w 0x37c08882e88397 0x1b3402680ff1992 0x5a4078808d101a 0xc9c0e584170072))))) (q (q (q (q (w 0x3c631d80c10a76 0x31346c8825f065d 0x13401c86b302d2 0x2efc56580030bb6) (w 0x24a40048a4b0912 0x23e4135886910b2 0x14ec00a899b0c76 0x1ee40788aee81ff)) (q (w 0x266c00488f901fe 0xfc29d8229002a 0x274c1858d9514ba 0x5a2078c9ef0c76) (w 0x385400180391af2 0x30407888991092 0x14ec4e9822913de 0xf3a078c63b1b2a))) (q (q (w 0x365444c88491b36 0xe40b4837501e2 0xcaa07fc63b0a76 0x19ec366804d0f6a) (w 0x266c004898b00ba 0xe40b4863b002a 0x3fc47c41cb8a76 0x270207fc0f10396)) (q (w 0x180407f89cb1c92 0x18ec6ca81cb11f2 0x34a44e540ff81e2 0xe1413341cb83b2) (w 0x6416882cd00c6 0x72c060830b0a8e 0x212405583cf03b2 0x2bba00cc6011132)))) (q (q (q (w 0x1b7441e87b501de 0x173400c88f91bba 0x2407880ff0006 0x365429d80151336) (w 0x227c4e240198c76 0x266c00480c10ea2 0x18e00c863b002a 0x272436e865d13ad)) (q (w 0x226447c84891bba 0x365400a86c90a8e 0x57400185cd0c76 0x2ae031853b0032) (w 0x3b32077c0870099 0x3bc4b38575113e 0x266c00480630156 0x5740018d95002a))) (q (q (w 0x259a031c53b0032 0x274c11480c101de 0x640ae800300c6 0x6631d8d950a76) (w 0x266c004889f111d 0x1d442c14063802a 0x21c44f8ecd0157 0x377447c86011b2a)) (q (w 0x3a443d180630dba 0x14ec0ae80030032 0x18e00a899b0012 0x542cf832d00f1) (w 0xd9409e40ef8032 0x25bc59487b90b3e 0x32a430f855f10be 0x2d0471c83550232))))))))) (q (q (q (q (q (q (q (q (w 0xd42cf87b9036a 0x3b3430080aa81e3 0xa5c04a8ad111f2 0xfcc1fc85230072) (w 0x246e586ff04ba 0xd42cf863b1336 0x18c07880ef0f46 0x14ec00a8d950032)) (q (w 0x2ac00440958ed2 0x19dc07780190f46 0x18046ca8063171a 0x544cd876f11f2) (w 0x10ac3a88d7e8157 0x1f7c05589b302d2 0x3c404a876f11fe 0x18ec00c806301de))) (q (q (w 0x243b4853b1b2a 0xee207fc0151336 0x25448b80ff0d9a 0x187c3af40ff8c76) (w 0x331402680aa8233 0x3654078881b069e 0x18c0f287690a76 0x46442f80ff052a)) (q (w 0x4f600a80190286 0x5a421585cd167d 0x45c5a383770006 0x8dc14a813d014a) (w 0x1da4078809501fe 0x167c31d899b0a76 0x3bc6ca8063006a 0x640a1811910be)))) (q (q (q (w 0x9045684003802a 0x245c0ac80ab173e 0x1d844a88ebf125a 0x46442f8003067a) (w 0x243d180ef0286 0x642cf863b1336 0x2340b44003802a 0x1b3408980b106ee)) (q (w 0xfc414885630caa 0x217c33f82f101ce 0x39bc3b389411d7e 0x14ec3b4869d1736) (w 0x18c01a859f0c76 0x50c00187b51b2a 0x1ce2001c0150032 0xa00ac6c517ae))) (q (q (w 0xaf419c40038e86 0x18e37c87fe8033 0x1a044a880f30ac9 0x86a046c4650d3e) (w 0x23200ec01d0042 0xc42e408d8b12 0x2563a087531436 0x289a052c0030641)) (q (w 0x1922055c095007a 0x3c02240e783c2 0x39e43a80e681df 0x1f0a078c1bf03e5) (w 0xb1c3b740ff8c4a 0x265c43241138ce6 0x1b9c0b64117980a 0x12c46338052827b))))) (q (q (q (q (w 0x944125809110be 0x1e0432c86f480a7 0xaba048c7bb00c6 0x1eec58c84330e62) (w 0x1cac65841438a5e 0x1eec04881430dea 0x199420887388287 0xe842fc852f0dee)) (q (w 0x10ca0a1c7bb0286 0x1cda0acc7bb1982 0x2b120aec7350ca6 0xac1a341bf83b2) (w 0x3d42b4402b819a 0x72e2368682819b 0x1ea40af893d0efd 0x61e0c388a882bf))) (q (q (w 0x332c0f2c1111799 0x53c16541f38402 0x86e55e877e829f 0x246210fc57d1701) (w 0xfd408683ff0276 0x11ac0aa8d1105de 0x4360768d1b0ad2 0x1c7a09dc16d0a41)) (q (w 0x128405141558e0e 0x2455640a3894a 0x9060b48a3c8453 0x10240ea837b009d) (w 0x100a0eac23505e6 0x29b212ec19d0782 0xcd45df425f891e 0x3d46e683d511f2)))) (q (q (q (w 0x1a7442389cd078a 0xe431d835b14e2 0xc6e0848f13d2 0x1d0c44f873f011e) (w 0x329425d8c2a84d7 0x29ac4168b2f028e 0x1a4c08c8217066a 0x295c74e830b007e)) (q (w 0x365407a80f3139a 0x23c0018045108e 0x369c70081ef040a 0x123c1938b5b07a2) (w 0x227c4f48dc10e86 0xc1358a450c76 0x1d0401c873f011e 0x51e3a880948233))) (q (q (w 0x25210bc0090232 0xd82135c119075a 0x97a148c2c10aba 0xdfc17988c500de) (w 0xcd408c80951406 0xc10b8a450072 0x1d0c3a0873f011e 0x388c48f86ca84bf)) (q (w 0x3f410b42a184a2 0x295a07ec26b04be 0x29b4345825f9b2a 0x25422a824714e2) (w 0x1df412f42478232 0x8cc0088a710da2 0x91c10b899b14d6 0x3f45378039008a)))))) (q (q (q (q (q (w 0xe4589808e8073 0x29408c809508aa 0x14141e240398e82 0x1ed42c587670682) (w 0x364453880f90d3a 0x266c004807d10ce 0x29144f487431406 0xc3a0803902d2)) (q (w 0xcb40a340f98642 0x3e44e6859f0ece 0x364453887b50d3a 0x1d0c501807d10ce) (w 0xc3a08a4513d2 0x5a44cd80090642 0x227c04a407d8072 0x1f44cd80090ea2))) (q (q (w 0xc3a08a6a80fb 0x3e639f807d011e 0xe40b48d491205 0x3f6047800300fa) (w 0x46635e84210d75 0x357210bc1a30775 0x3f604780fd0006 0x2024001877d14ad)) (q (w 0x1532119c011011e 0x41db884710ce 0x2543a08a03148a 0x1d0c01c81690ea2) (w 0x2439f808f0006 0x1a74038824780fa 0x7b642481ec80e3 0x1cfc047800311a1)))) (q (q (q (w 0x97e0388039113e 0x21a2084c27d0211 0x59c4f441ed83da 0xc2e48a711406) (w 0xec4038874301f2 0x97c04a803902d2 0xc08587a282cf 0x1cfc047833501fa)) (q (w 0x1f4007806f0022 0x1d046ca825f00e2 0x1be12f809508aa 0x27244f288711495) (w 0x365404a8a451486 0x1bc12f83c30e82 0x7b459e40fd8e86 0x5a407e83b10d36))) (q (q (w 0x25403880f900fa 0xf0c29f87410072 0x1f63a1806f04be 0x1c407c873f0465) (w 0x3c02287411b2a 0xc0b38a4481f3 0x3e46ce8799011e 0x2e343a0800f008a)) (q (w 0x91c0378d9500e2 0x1be038807d0f46 0x1d046ca80a514ad 0x1f610d8c0280e3) (w 0x2960378327028d 0x123c4f4830b1189 0x12c4e681c504ae 0x5a41ba807108de))))) (q (q (q (q (w 0x29b434e87670072 0x1edc5018009014a 0x1cfc047800300de 0x1a7401d886d0e82) (w 0x2d6201dc06f0f6e 0x23e40088601010e 0x1b74345805d0e3a 0x235c53880291b82)) (q (w 0x18ec04780010006 0x11bc01c81690e7e 0x4601d874100e2 0x1a2c075889f13d1) (w 0x5a43a88dc1012a 0x266c00480710072 0xc840018a711406 0x1d0c01d87410022))) (q (q (w 0x4a409280a28007 0xc49a8a3d153e 0x4600183cc8013 0xc3c880ff0f2d) (w 0x1b1402986c28053 0x2a7c6258a968073 0x398a01dc0031556 0x1e9c3bd406f84fa)) (q (w 0x289c0458a5080e3 0x2b42043c0031c9e 0xa5c34286cb085a 0x1e3c0c986250f8e) (w 0xfc6d6408b801e 0x1bb43cd812e811f 0xf40af8a50812b 0x1e3465640a38006)))) (q (q (q (w 0xa846e940a58efe 0x28e439380f99736 0x276207ec00f15d6 0x2a345558a3d1ae2) (w 0x1e7c33f40ff8006 0x3f46ce8727123e 0x283a07ec00f0de2 0x31ec67c8a730e92)) (q (w 0x20c447c88991092 0x28f467b8a6313ea 0xf45468aab152e 0x28c0078b7d1886) (w 0x2560018095181a 0x8243bf8e7f0f2d 0x1a4634867d0d42 0x2540e382950392))) (q (q (w 0x3f436186c5001e 0x398c41c868480d3 0x2bac3bf88bb01f2 0x3c03482851c46) (w 0x1e542d6406981fa 0x1b1c08e8771093e 0x2941288e5f06ce 0x3e00780450efe)) (q (w 0x190a019c4610065 0x39d44af88af0992 0x388c00a40958dce 0x19c432186cd0a22) (w 0x226c58b8ae5115e 0x135422186931816 0xff41bf836f0482 0x27d45c78a630ba6))))))) (q (q (q (q (q (q (w 0xc0348863111a 0x28c0bd87708147 0x29cc2e98b8f14c6 0xc05640a38006) (w 0xe44758006814b 0x283c366892f0606 0x112c5df876d0482 0x225444c885511f2)) (q (w 0x1e245c78a63014a 0x11430285d310c6 0xc03482290c12 0x1a41fe87bf0146) (w 0xc5468aab14e6 0x15b45c78a62800f 0xc5468a73000e 0xc5e88862800f))) (q (q (w 0x29600186b08147 0x2762056c003152d 0xc53940f98006 0x42e00185a281fb) (w 0x1f0a097c00314c5 0xc55541478006 0x5a6001874a82cf 0x1ef20bdc0030f7d)) (q (w 0xc55241c58006 0x7260018a26838f 0x2a7a0f6c0030689 0xc528421b8006) (w 0x91e00189348467 0x27d212bc0031519 0xc1a3425f8006 0x9f6001896a84d7)))) (q (q (q (w 0x88a14ac0031591 0xc42b42238006 0xa860018908852f 0x218a157c003126d) (w 0xc43042c78006 0xb36001843e8597 0x3842168c0030779 0xc34b42ed8006)) (q (w 0xc0e00188ea85e7 0x1d32186c00310dd 0xc1f0430f8006 0xc9e001848c8643) (w 0x2ada00bc003002d 0xc2a9432b8006 0x28600180a0865b 0x2c7207bc00301ed))) (q (q (w 0xc19b432f8006 0xcde001890a866b 0x10d219cc0030851 0xc259433d8006) (w 0xcfe001833e8683 0xbe21a2c00319f9 0xc01542f98006 0x3b419482ea8007)) (q (w 0xae59b848303fa 0xe8c03a8e7d191d 0x170c02240758402 0x11c353807483fb) (w 0x1d601e825e808f 0x8ca1a3c1850815 0x1de407e434f807a 0xd865b980ac86ab))))) (q (q (q (q (w 0x14a1b2c03d048d 0x1624182405384a6 0xdde19487e4860b 0x1e21bfc5c718f5) (w 0xc6c40f40798b1a 0x31634f80c4870b 0x99a019c6330065 0x8c14642678046)) (q (w 0x7e00f82308047 0x662118c6d31a55 0x1a340754199860e 0x90e346824281d7) (w 0xaca146c70315ad 0x1a4c63c42b38cf2 0x7600e80428747 0xb2021c5d70129))) (q (q (w 0x12dc02240218042 0x25625f8044805b 0x1121d6c6290089 0x178402243b9897a) (w 0xef62f180448777 0x1121e6c5e50089 0x185c02243cf8bce 0xf8630c804487ab)) (q (w 0x1121f8c61d0089 0x17bc02243f38c5a 0x4fe09f804487eb 0x11209cc1390089) (w 0x17c402241338266 0xffe2f4804487f3 0x11209bc1370089 0x2c3402241418282)))) (q (q (q (w 0x101e2de80448803 0x112204c5bb0089 0x169426040458b82 0x10462d284c48817) (w 0x225a009c5a50025 0xa1401c44178c3e 0x8601087248073 0xa6604b82991015)) (q (w 0x72a182c30510bd 0x97a0e5c6a10402 0xbee17f81c905f6 0xbfe1da812706a5) (w 0x1e740ba808b0f21 0x2bac26f885e8117 0x1076310841702eb 0xdaa1a7c36f069d))) (q (q (w 0x1b7452580ad062a 0x3dc008834f061e 0xb7c16b80cb0376 0x1a143a4826d0402) (w 0x12ec5ce825500c2 0x217c73183af0a12 0x22c28986250052 0x1b14361806904ca)) (q (w 0x1dfc17940618d9a 0x18603080690e8e 0x81c1f6824f014d 0x1b341e186c500c2) (w 0x184026801080c3 0x71c36780ac80c3 0x1d1c03040a78436 0x12e432140618786)))))) (q (q (q (q (q (w 0x2645be8511025e 0x1e6c5a9877f0f8e 0x1e3c46a80ef0b8e 0x1e6c12b86cd0f22) (w 0xc34053879b104a 0x23543e38b7c8377 0x15b45a9812f0f22 0x29c3cd82570376)) (q (w 0x1d1407e41bb861a 0x6ee18681bb049f 0x6b212ac7510391 0xd441ab82ab024e) (w 0xaae446825e84db 0x1f2c15782df852a 0x68c0ce804e85e7 0x676127830c809f))) (q (q (w 0x6e20d1c5d50a59 0x19c6af82e901ea 0x1ec41d781450836 0x3e2033c323057a) (w 0x1ec419841458616 0x151c3378d668373 0xc5606188991092 0x7340ec833904bd)) (q (w 0x97c049812e8647 0x3e4198c37716d2 0x21343ee8d230673 0xdae1fd8844869f) (w 0xfb607c837704bd 0x95c1198d9719f2 0xbac10280ae8837 0x2c400f80ed083e)))) (q (q (q (w 0x222c16782f101f2 0xdac20d83230592 0x1a4c33a401f8452 0x2da41338319025e) (w 0x5fc07c80bb10a6 0x359c164888b059e 0x212420d83fd0646 0x47415088590c02)) (q (w 0xb641a48247003e 0x2be5b4812e803f 0x97c17882bd00bd 0xcc407c8ba7184e) (w 0xc8c3c085c5069e 0xd9c1b482330f62 0x1b5412b86cd003e 0x8f435b82c70dae))) (q (q (w 0xab41858212803f 0x2104335825f03ee 0x8442a28067104e 0x21341a787db0fba) (w 0xcb4060888b1096 0x1b3c12b824701f2 0x8cc16c853b0dae 0xb1c1918d13076e)) (q (w 0xd2c1d7823d0476 0x8a400f83b70466 0xfcc07a8336803f 0x18fc097869f078a) (w 0x19c12f8d1301f2 0x8cc1d7853b04ae 0x22946c3405f876e 0x2bfa033c5c7062a))))) (q (q (q (q (w 0x3e40338ded0586 0xf2c02f85c70662 0x1b5c12b82470792 0xc9c442825e80cf) (w 0xcb40608545174e 0x4ba05dc53b01f2 0xddc5b4825f1a52 0x2ee20d80bb0646)) (q (w 0xfec45c8895108a 0xb1c11480670452 0x191c049813a82ff 0x1e0412f81730b8a) (w 0x5b43d881b9035a 0xd9c1b483730466 0x215445a835106ae 0x1c341238845109a))) (q (q (w 0x171419840938e1e 0x2e9c1b380f90f02 0x4ba09dc85506a2 0x22e469481f7971e) (w 0x6e412f81d90276 0x19c049841b0f62 0x1b5436782570d9a 0x8a400f817f0dae)) (q (w 0x24cc609401f858e 0xeb442f40678b8e 0x148c079409387e6 0x80455d80f505aa) (w 0x4ee4d18b210d42 0x7c0bfc7470f95 0xc3405381bb033a 0x127c0fe401f8436)))) (q (q (q (w 0xab61ab86c1023a 0x17e1e3805f0391 0x1be457182f31aad 0x1ac261850308da) (w 0x7f419a83f5083e 0xa8408e8121080e 0x5b40a480c306e6 0x8ec11e81ad0422)) (q (w 0xd2412b821b048e 0xdcc11241218f96 0x23240908351055a 0x1f2c10d824710b2) (w 0x212405d82c68243 0x17c09086011132 0x183c30687470f96 0x95c00f86050c12))) (q (q (w 0x29c18686d70daa 0x67410d81bb0452 0xcdc06f89b6803f 0x17e29d825701f2) (w 0x2ee12b856d03ed 0x309a090c7b10721 0x526060830702d6 0x97a0b5c13f06bd)) (q (w 0x2e3c09781b90746 0x1f2c05d81210b8a 0x6e619882c68243 0x3b404983e30145) (w 0xb9a051c2c7021a 0x2c8c1f1820704d6 0x2c5c5a48148844b 0x894049805f101a)))))))) (q (q (q (q (q (q (w 0x8cc16380a301f2 0x6ec36687cb0242 0x2ec186801f0482 0xc343a380a7033a) (w 0x3e4060817e8243 0x150c09782c716d2 0xc5a0a4c5c706fe 0x237c119878b077e)) (q (w 0xb1c35a84a3023a 0x204c45785a90b56 0x52444a8b171202 0x182412086d7048e) (w 0x52612b85c70452 0x15b40978b69058d 0x95c0908149065a 0x67429d821b0376))) (q (q (w 0x346a00fc30d003e 0x329c18441218ad6 0xd747008423082a 0x238444a414987a2) (w 0x7e00f80ac833b 0x30bc68e80c701b1 0xb0a06cc2c7064a 0x16a46c3827f024e)) (q (w 0x171c302877f0b56 0x22b432241bb81de 0x304c11942a18b52 0x146416342ad84ae) (w 0x3bc16342cf803e 0x29c167830c85ab 0xb660af82c6859f 0x282173c2f701f1)))) (q (q (q (w 0x30ca17bc56b1616 0x1e02184c3a10a5e 0xf6415b83090ca2 0x1b3418687bb0906) (w 0xc32184c01f059e 0x18c18643158bea 0xc32031c01f0a56 0xd1c0a1431795f2)) (q (w 0x1b341868159036a 0x7c18b8309003e 0xef41e7806a8287 0x1064031811082b3) (w 0xaec16781430f76 0x18e00f830d0ffe 0xc34031865b0121 0x18e0a18309003e))) (q (q (w 0x1eec03187810619 0x18e0a186cd003e 0x10ba048c315003d 0x1a4c6c2414388d6) (w 0x97c15c8b7a8613 0x150444d88810612 0xbdc07c865708b2 0x171459b85050ad2)) (q (w 0x3d4046812f01fa 0x1a8469c825e81eb 0x1cd444085110d0e 0x1504158889b0e72) (w 0x3d407c80a110be 0x2340978017166e 0x1ffc3d780ad0b8a 0x7c366830d01fa))))) (q (q (q (q (w 0x1ce2048c091059e 0x120c18687ff0562 0x244326864f0d9a 0xb5c3e54091803e) (w 0x3e466882e30016 0x104429181030ad2 0x2242418cbd08da 0x9cc138825f01fa)) (q (w 0x1ce4056812f0572 0x1ffc2fc85fb0312 0xc343d785f5079a 0x7c36680910a56) (w 0x1a8415f4091859e 0x14ac39c873304e6 0x43c08340898112 0x111c332865f036e))) (q (q (w 0xafc0428099040e 0x1ebc0488781059e 0x216366801f00c6 0x19940c1818517b1) (w 0x64c0c88bd88133 0x21415a885f0132 0x2443c08089059e 0x1b3400f80630f5e)) (q (w 0x1b3400f87af0e72 0x3e400580ac810b 0xa5461080ac8113 0xe9c3e5888d04be) (w 0x214298852f025e 0x18c3c082cf06ce 0x1b34048801f0f5e 0xa5461081f6810b)))) (q (q (q (w 0x8bc194804a8133 0xa5c18986a1045a 0x1f2c056809904be 0x21413b83a504e6) (w 0x1e041b382cf00c6 0x244366801f0f5e 0x35f442f4063849e 0x18e031830c810b)) (q (w 0xba2048c141080d 0x150207acda71d92 0x41e2e78125033a 0x112031c063014d) (w 0xb420440a78272 0x376c0ed88bc821f 0xee41f08408824b 0x101a0c2c1590307))) (q (q (w 0x1b0a0c4c06b0272 0x1ea467141918772 0x2d0c59781128327 0x6760bc833e8227) (w 0xf5c3cb8eaf0efd 0x1bec443827b0756 0x104c30283ee836f 0xf7c028422d8f2e)) (q (w 0x2fe414e81b7045a 0x23ec47e88db116a 0x1b3428e868f0b92 0x1d140b380ef038e) (w 0x99412b41b78b0e 0x95a0dbc1b704e3 0x71c0b38265122a 0xbc40db835500fa)))))) (q (q (q (w 0xf40978361068a 0x5920cec19d065e 0x91c0ca8335016e 0x9ce30f84d0836f) (w 0x1f2a0cec19d058d 0x35605580d505ce 0x3540ce82d90689 0x9de62b8bec833b)) (q (w 0x1aa006c4830019 0x2b213dc6c3005a 0x17646d042b18dba 0x1c2c23d42b99976) (w 0x362c6800c859f 0x86468a842d0815 0x161c1168dd700a2 0x152c07e829d075e))) (q (w 0x14742e4837f17f2 0x1b0c3628257046e 0x235c45780ef04ca 0x2264097868b0002) (w 0x71c36e805d11f2 0x1463e5824102ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(1,64382458095972447415451797),(2,1842008533760098308),(3,76171219024834237972807745),(4,579412157863798495400436187163),(5,3726625148993387438105),(6,123708883976345),(7,5213210688893809174277936560980060),(8,2064508),(9,734173611150237787),(10,633898146602668145221563695272),(11,116561655300165),(12,77380144799395826833367193),(13,106115422937257),(14,528167417006699324610930960604385333444632),(15,128657893818477),(16,151403794983923315560139193958539291183291247408333066705993793573),(17,118780688330212771570614290),(18,7220805245384278207657705856008210),(19,30528513202539431115063314),(20,9408974516652250480814),(21,123707340431513),(22,129206375243866),(23,8892344074403931758745),(24,131953275003048),(25,140201625723033),(26,13423149193),(27,873798943896756375),(28,129758144192667),(29,9298212921440498843690),(30,121),(32,8744815139666842198179),(33,37782658542160898048065613),(34,120959836307546),(35,72542965632787677529317529),(36,11275534473),(37,13423018121),(38,15704498285),(39,240183944479044117070688296964),(40,190836675097121336149812278693059915466605294378745957),(41,1058457525413044379),(43,1842014031989407748),(44,37783101313563760603553867),(45,53175285961244032673358975059657818141),(46,1711436585125765173),(47,693314130036750355024096796725),(48,140200014356532),(49,15704457325),(51,240188780735828502031989153812),(52,17114734827),(53,13691617436),(54,72846082639509208333557920),(55,17114292407),(56,140203907621047),(57,1648379043718709279),(58,1376296),(59,222656339492894),(60,123707407655065),(61,96718677764131257345040425),(62,17114833089),(63,140202699464873),(64,2080894),(65,32644834507272615811784729),(66,113262986715294),(67,105565331324985),(68,5608350677097131712553),(69,140204713009377),(70,132506252288183),(71,413832541883592602661177053511720081063961),(72,8191345267310241005658),(73,14966702170),(74,129206240960602),(75,100617462005913),(76,596745131802568282687691726889),(77,7121289991997915218074),(78,11476992165),(79,13020446739),(80,116561655562329),(81,139650527338586),(82,131957033337000),(83,990902981246558298),(84,4612154448320146350157),(85,1490998),(86,983140),(87,100615582580808),(93,1085490663552393301),(95,225331686654209989168158941192),(98,1085486271345270920),(99,109414360539319),(100,9445881516149381341359),(101,873797844385079445),(102,122059079737503),(103,927844889882189994),(105,3657463786142335804643263436271428078085144609),(106,100067638968377),(107,954852741670437013),(108,139652272496793),(109,15532626939954590031913),(110,954862087519273109),(113,693273021504083733080027897864),(114,140200082071727),(115,3925084978690034150387713733381479297221566468),(116,927845989192491161),(117,4612194980714577829929),(119,2089050),(120,881502168003897580783451570215),(121,106664910143639),(122,113262449852599),(123,14228324441),(124,10201530392),(126,14228062292),(127,5111721873478479759958513885364280),(129,123708951158937),(130,855785096552456355),(131,28413114464728701760659485),(132,2089143),(133,1008925627771322520),(134,122058341539993),(135,1058467972988379226),(136,113262651236535),(137,126035128867289459990143029),(139,8301926650911160385703),(140,7342504655975492619816148031209476),(141,76775349699573648924786858),(144,122058072858713),(146,4612172464368526991405),(149,856739739850376759401481732117),(150,1058449279075852442),(151,13422755912),(153,87421711769690),(154,873801142919995547),(155,873787398689087578),(156,102814874558554),(157,76775681740965875916644521),(158,118781573954103631476391940),(159,102815008776282),(160,873801142919979098),(161,13557596355),(162,684613117883621417),(163,1157563658807279808),(164,77379886400860857977733303),(165,72846488508415623831093409),(166,208922913775708),(167,11363464596172608643101),(168,435580206971835992657732743745641375956996),(170,111225344855154133039587375),(171,873798943896715412),(172,123709890592858),(173,20771479618803674398715927390476025860),(174,8892393620598513459376),(175,17114734785),(176,13134568224771998818345),(178,1747438439814627332),(179,16912449656),(180,16913170612),(181,855787295844065370),(182,1769956437951479812),(183,1013423178608205977),(184,1823999633479925764),(186,140202632396987),(187,38365678104085097101526777233995870625459228549124),(188,1646761),(189,1157564759124213952),(191,16979525684),(192,123156108107928),(193,1058469622255837274),(194,1058469621383135322),(195,192969525542942),(196,8191345272807799226458),(197,76773873942032803559751850),(198,224855362748446),(200,129758144356442),(201,9408924974860010528937),(202,213860246470686),(204,96718751605150747308843033),(205,309519165960660268824035516457),(206,130304343179321),(208,29319919523416563444326425),(209,12544222867670566150169),(211,10625612834976808796184),(212,10625756950164884652056),(213,217708537167902),(214,215509513912350),(216,1751936541212688388),(219,19940002152909658126813678543464284181),(220,628919785797246933799833083957),(221,7018345139685075994269194891132932),(223,732894659137884303669458182182),(225,1878024136908111907),(226,1157564759124345056),(227,16107110512),(228,12214796342),(229,132505044181161),(231,1787965338231652356),(234,435580206586457830787699883951266627551236),(238,106389051204313617334280223),(239,1823994135250616324),(240,279803768318201326599764410372),(242,113262651170985),(243,130303403532450),(244,237712598388891330329757057028),(245,314460346836157933512206548996),(246,833265998702641304),(249,12953510057),(250,106389641527147773230252111),(251,16174219336),(253,3791264173945116504610920044943353515581014020),(254,122059347935322),(255,1062978718501658782),(257,8670897560632144715934),(260,819750800968704162),(262,1359977),(263,72846377827951733141864608),(264,14499577742232557813764),(266,8519572712786697987845377006862340),(267,279803768207655981692475416580),(269,15704457322),(270,8376907545761727824966402764660740),(271,959375585301512345),(272,71952436469305585431718447393812955140),(273,131954818728121),(274,72844865023779459957121176),(275,225328059175747842285173432324),(276,17046683768),(280,37782879934618828647604292),(281,12885884992),(282,279798025736176287515788148740),(288,12483231802),(289,7220847338065918478249288628666386),(290,129758144094381),(291,983045),(295,16979525716),(298,12214853752),(299,15033368672),(300,188186230592479744849797677060),(301,16174932169),(302,96718751479049958212435999),(303,11275272232),(305,3434452248608184778661538516841414215388512260),(306,17114603713),(307,30528513202534483111411730),(308,4649079464412796272670),(309,864792845361676440),(310,52174044726973498430930992352272400388),(311,1067474620675244219),(312,140200685535328),(313,15101264079),(315,37782916796576830268809284),(317,1062978716219703386),(318,123158725328985),(321,123708011634841),(322,129758144192675),(324,1153054011530477741),(326,54406347864618623631368233),(328,56826413423918640950165658),(330,105556941905961),(331,100616522104872),(332,100617462079641),(335,8228144178216016732310),(336,29319919527921814285664288),(337,96718677547956825762406441),(338,279804977834523939713378164781),(340,11215908654132681343016),(341,132503433052200),(342,871577494586896340705740496921),(343,105565330546741),(344,68727530725485),(345,7971868420187912174622019611230226),(348,37782510954689810357551133),(351,864788446912544936),(352,100067035119783),(353,264946674236686412472698241028),(355,2080950),(357,1491071),(358,864790092891226173),(359,1765480880501809182),(360,1144019870683168831),(361,4612172442925231693850),(362,1491034),(364,16174817462),(367,8892195435269826486325),(368,1517754858818732036),(374,1148531167630712952),(377,1085473075393134649),(378,7158192487895150117023),(380,1053942380443287609),(381,100066832949305),(382,129206173876410),(383,11584965141593844047903),(384,864791195288543289),(385,927846539149631608),(386,123708548432030),(388,812119194395110487953636663321),(391,1966192),(400,13422698601),(401,76775681745433186156322853),(403,109959216537669),(405,56221692002962723429613588),(406,123159530635353),(407,16107765865),(408,453132300218722934764157444149),(411,1008928376549998742),(412,453122325879716822124744581144),(413,96717644530288698027581469),(414,1153061708111552632),(415,100067639099449),(416,16107503721),(417,1080992561953177711),(418,105565331554361),(422,918837140468916378),(428,5192893615759762758713491464781999),(429,4612194980714980483113),(432,100067638542393),(434,5),(440,4612172441275964235802),(443,12282306713),(447,12544240887017281069129),(450,927847638392807574),(452,11363487116369903132708),(458,869297544702107805),(459,869298094726373530),(460,77380144655277889911382176),(462,72846082585455016682127541),(465,30528771542542450570993705),(468,9298217464627847446684),(470,14966972506),(476,129206509461594),(477,123709890928730),(478,123709890863194),(481,1474612),(490,15101321306),(496,123710025097306),(502,100613367332888),(504,123710024704090),(505,14966579290),(506,139103053652058),(508,139103053258842),(511,121510330736730),(512,873787398823305306),(515,122060555894874),(516,122060556288090),(519,37782916828106973918961705),(523,15101239503),(525,51179821572894766950478418837150064693),(526,140202833780923),(531,1896056129751384131),(540,279807698286593493096928288809),(550,16174620835),(555,309519165702284252952962465833),(557,179225227747394),(563,72540161358351517690183740),(577,15101321390),(579,14056905428457476399145),(598,999912930488664259),(622,240188780772721990179609911321),(627,4612194980716792545321),(628,32342603052375556594769997),(629,37782326356634788933599264),(633,1139541013624758459),(637,132506923262125),(639,314470926080948848466913116201),(640,130568047225458517709766726),(642,123709555138719),(649,140202833535135),(655,12396644407632502292552),(657,1597606),(658,139104127639708),(666,107900466575600955592835080),(667,140202632290491),(668,121510263562434),(670,1032473428561960299613580075044),(686,860287595661549730),(695,4612172464368527048740),(703,107599010113662765448470569),(727,7527127369369341255836),(732,37782658542159247035506729),(767,129205301231772),(768,3449189),(786,140202833862830),(791,139103993028781),(798,29319808815912930834153497),(799,30528955996465790372356121),(816,869297544701984918),(832,127556637876387),(839,14020088508101866299483),(882,15101313225),(894,129205368479914),(913,111225861386504544165683241),(916,72846525401904322818277536),(918,810731503931039785),(926,14020088508101866037307),(935,8228067607675428683934),(949,132507057873052),(958,309519166034519324155938824265),(959,17114587310),(995,113262516822174),(997,12080578612),(1003,37783101322573159686963280),(1006,3514709),(1007,3547457),(1008,11806208973589176557600),(1011,309519166034519324153791078441),(1021,1896029738250698771),(1022,1932084926770348099),(1023,139103322218668),(1024,129661279064764051601571908),(1026,9445818462457673760939),(1029,104465887043737),(1031,3449113),(1032,3514649),(1033,3383643),(1035,107598382910851810100584484),(1040,3416411),(1041,16107626601),(1045,127556302397623),(1047,3449129),(1049,3547433),(1060,3449141),(1063,3547445),(1064,3449143),(1066,3383611),(1069,1711436584656052269),(1071,13825851550),(1085,9445818462457674080461),(1087,3449161),(1088,3481929),(1089,3514697),(1090,13490380969),(1091,138554573168797),(1094,16174735529),(1100,3449173),(1102,26599504284292136235868180),(1104,1085496718383489200),(1114,3514721),(1115,11584848046354197815322),(1117,109413085233310),(1119,2924885),(1122,4612100382582213353508),(1123,3416427),(1125,3481963),(1126,1058458075168858268),(1127,3187055),(1130,17181958303),(1133,3481969),(1134,113262651236539),(1135,1139516821147672730),(1137,5192893616666457123424463413010607),(1138,30528513220560428238020649),(1139,13134568226422339772457),(1143,132506923384988),(1144,15772237997),(1146,100065961246871),(1152,3383679),(1155,93091900251240875556249641),(1158,132504641593502),(1159,1085496715363246236),(1162,4612194980717128228937),(1164,109413689254046),(1165,732891939054790170753278222374),(1171,34156213169750182262906953),(1183,4612167960768899620909),(1186,4612172440176251281428),(1188,37783101282013821784203305),(1190,13134550210372683980836),(1197,37783101295547712759570500),(1199,4612172460519766843466),(1203,4612172457220829257748),(1217,38387564218865824685367337),(1225,17181958369),(1227,108864470442135),(1233,104465887043753),(1237,106390158035981836895903769),(1238,140201558532283),(1245,842274297670394025),(1247,29319919527918514207105049),(1251,72846488539933674329956520),(1265,127555631071383),(1304,106389051208818865893277727),(1308,17181958331),(1372,118760544854169),(1373,1144028117692047546),(1379,1058448729051619482),(1382,14020088508101866037301),(1386,4612172458870365184074),(1391,13134644787616005333065),(1394,3481957),(1400,140204713058526),(1401,4612100382582213353492),(1403,3383659),(1405,1711436584656314445),(1406,13355951676603929239594),(1419,3416405),(1424,100617462030486),(1425,16174669993),(1429,869299193969549462),(1430,1148524020402397338),(1431,3416445),(1433,14899765398),(1435,123709957791897),(1441,3416421),(1442,873803341943267476),(1444,3416373),(1445,1715923141249425434),(1448,1900745),(1449,17181958351),(1453,869297544769233046),(1454,3121493),(1457,15570755747),(1458,130304208838818),(1460,13490380953),(1464,103366643802266),(1466,1622055),(1468,9445818463005818871979),(1470,16174882982),(1471,9445818456959310561487),(1479,1974473),(1483,96718677692073663307112473),(1484,1900739),(1486,113813078073507),(1488,8560158545546440941704),(1489,14228742341),(1490,3187019),(1491,11363649259700249501721),(1492,14093884489946221781051),(1493,32644723700696387932299305),(1494,32644834507272614469509145),(1497,13134590746069744394313),(1499,4612194982366664163396),(1503,1711436584052072501),(1514,123159329726664),(1517,13490503849),(1525,13134563722822712729677),(1526,1711436585126076501),(1528,13134568226422340034633),(1530,14899912905),(1532,111225344855152483302449200),(1533,111225344864161882050404425),(1538,13289054371),(1539,106389051217824415880568857),(1542,17114734817),(1545,106389051217826615239647257),(1551,1013416031312617608),(1552,30528513220557679190515753),(1555,11363577186163292930073),(1558,13134568226422339837993),(1564,3121505),(1581,37783101282031965873807433),(1583,111225344855152482161532969),(1586,15570641059),(1600,106115154305177),(1603,9371950397727291424942),(1606,111225344864161881848815657),(1607,104465954169001),(1609,37783101322573159686864956),(1611,8892375602350102421680),(1613,37783101322570960462118960),(1615,1058450378654703779),(1618,1711436585126076507),(1626,123709890928812),(1628,11363757330148387692569),(1631,112162871140533),(1633,122608164495519),(1637,1695910),(1639,96717644530288698296016921),(1640,954870333856481429),(1641,1062978718501462174),(1643,13355951676603929239626),(1644,72846082657525255842046111),(1648,457394001761455872600189615078820624539673),(1660,11363649248705535975465),(1668,1008921229187940551),(1672,104465954168985),(1673,106115624263833),(1675,12544200349672429494301),(1686,29319845709401078253256729),(1691,111225344864159682825822285),(1707,27808540860932401333182484),(1709,111225787599531549674766384),(1714,12544200349672429494291),(1717,77380144848956864553558189),(1726,13289054383),(1733,96718751479049958145302553),(1739,29319587364915352709799961),(1742,17181958379),(1746,999899733798666390),(1748,533617251951746088415985527143536703905817),(1750,50516667710399487297460785818942865416),(1753,14020088508102268952661),(1756,96718234826099057001693231),(1759,111225787599531549473415248),(1767,11363464596172608577555),(1774,1711436585126027349),(1781,104466155413658),(1782,12544222869319833788441),(1783,8322482276),(1787,13134644789265474297892),(1792,869297544769233062),(1796,96716463925156082222358553),(1799,139101912670395),(1801,13577312604388730855503),(1802,12544348970109601751060),(1807,140203907358903),(1808,1646758),(1809,129758144192687),(1810,112163139592379),(1815,869299194237984938),(1816,1139516821349032106),(1827,13356014728647979868202),(1829,77380144830938067863404720),(1837,37782916828106974120386619),(1838,96718677547956825762471984),(1842,68009198652322638539915417),(1849,127556839202974),(1850,1878069771338784859),(1853,106115422937241),(1856,122059079803063),(1859,343044507260271390135932491307052562858156),(1869,11584848044704527540250),(1875,140204713058494),(1879,140203504656559),(1880,9298240007367345021140),(1888,111225344864161332093001769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475458 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10dc11382db06e1 0x19c449f8adf03a6 0xbc402882f91bee 0x354055833f068a) (w 0xb1c0778247033a 0x23e4300812f0d16 0x59c0e386dd00ba 0x2b401e87cb0482)) (q (w 0x5cc2d54051807a 0x96430281950572 0x11044098797107e 0x23cc38387050552) (w 0x1a3c3be8bf9176e 0x99412b851d0b92 0xbe449f811311ae 0x91c19f820b07fa))) (q (q (w 0xf5c077812f0f96 0xc841638051068a 0x59c0e383610dba 0x1814007405d807a) (w 0x95c2e48a390f2e 0x17413280ef02ce 0x6741a2805107ae 0xd12007c2c7007a)) (q (w 0x5e4163800f00fa 0x254361400f867e 0xb1c350819280a3 0xcfc1a2800f033a) (w 0x1444878140801f 0x5ac42f405d8272 0xe2c0c88e2311ba 0x241b683528157)))) (q (q (q (w 0x18c35d82470232 0x102206ac2410436 0xc0c0b741138772 0x1fc5fa41038206) (w 0x5ae30581ac8233 0x1b60da859700d9 0x5be17d83010465 0x8ac0c7829307ed)) (q (w 0x78c0fc810505d6 0x5ce5ce86ca820b 0x112023c329008d 0x1b0a0c7c02d00ba) (w 0x11d43384193896a 0x1b7c5f8419d88ee 0x61e0c3861483c7 0x19242e5816d02d5))) (q (q (w 0x392a027c04f0c96 0x2d4c3bf807f056a 0x1fe3cd8af10d42 0x3a6a0b6c3b31b71) (w 0xdcc0a74127824e 0x3e41bb82ca829f 0x97c3a387cb0106 0xcbc19380ad1306)) (q (w 0x4bc10d80630466 0x8a43a280fd038e 0xf410d41f9807a 0x866292827a8417) (w 0x292115c3f110bd 0x11a433e8223191e 0x4c409a825110be 0x13cc64f835f06ba))))) (q (q (q (q (w 0x45c66541318a4a 0x45e1f1830308da 0xe6c06e819302ad 0x120c1af810d1c1e) (w 0x4c471182850072 0x1d1c1638745022e 0x227206ec1f9007a 0x43607c80c1060e)) (q (w 0x4c63e582c70056 0x4c4050802b058d 0xda4472825e8057 0xac098c2410f96) (w 0x9043a387cb06d2 0xc9c097823301ba 0xf4056874501fa 0x2b4146825e8057))) (q (q (w 0xc3c01e82330436 0x4d624186e481bb 0xa5407c804704bd 0x11e1198307055e) (w 0x4d62328d7d0269 0xae0158193858e 0x7e609f83f1080d 0x14bc43d86a10029)) (q (w 0x13ec3ff87811c1e 0x88e37687af1c46 0x216419380db04bd 0xd44343869f0d42) (w 0x90411b880506d2 0x8cc3d782230d8a 0x1f2c376874501fa 0x345a06dc0ad0e8e)))) (q (q (q (w 0xa5c106422d8b9e 0x40c07c800b0106 0xb1c041c08d025e 0x37bc031874501fa) (w 0xac3a387cb0ed2 0xda404c420d807a 0xf40bf40998466 0x97c1bb810c82ff)) (q (w 0x8cc1b480990886 0x5fc056808d025e 0xac3a280fd058e 0x43601e820d0482) (w 0x1d1c6f780830f95 0x20e03180fd0ed2 0x1f2c12f80990159 0x234050874706ee))) (q (q (w 0x3f416380830482 0x43401e802b0e8a 0x9041db80da8107 0x8a404182330446) (w 0x372015c02b007a 0x249c09788850e8e 0xb1c3a280fd015a 0x71c040821b0686)) (q (w 0x20e01e802b04ae 0x4e42038b710125 0x18bc10c83f90736 0x2da40bb812e8133) (w 0x365c20d80f91092 0x91c04180990482 0x71c01582570466 0x2863a2803d01fa)))))) (q (q (q (q (q (w 0x36e2e389bf0671 0x1d1407e82570142 0xac04087510392 0x1c243c3803d0466) (w 0x1e1401e81c70102 0x286040803d0f96 0x3c14a830707d9 0x2843e5823301bb)) (q (w 0x28601e80ad0e8e 0xddc5b48131025d 0x1f2c1208d9701f2 0x182407e82cb0132) (w 0x264120410d84ae 0x18241198083076e 0xac01e82570102 0x8cc0408745021a))) (q (q (w 0x20c01e80ad0056 0x36c04c410d8e8e 0xb4412080fd04ae 0x1d14086878b1752) (w 0x2b4119802b0102 0x1d1c3e580830142 0x106c16340a1807a 0x8cc0408241076e)) (q (w 0xac04180990f96 0x1d1c056874501fa 0x2844828849007a 0x1d445b481c88107) (w 0xdfc6f6812f01f2 0xac12b80810106 0x1f2c056874501fa 0x241444c803d0e8e)))) (q (q (q (w 0x1b5c47340818142 0x4bc0b0825e8107 0x5a04ccb8f06ee 0x2e9c2a2825f110a) (w 0x2d2404c80f90182 0x2b407e8b43162e 0x24c11282408143 0x8cc07c805f1b16)) (q (w 0x90202fc7cb04ae 0x28c097825f1756 0x219c02f8b6906ee 0x1d1c3e580a1101a) (w 0x3f411482330596 0x2040158745003e 0xac05d803d015a 0x1d1401e80fd0102))) (q (q (w 0x1a0408e8156803f 0x50c34f84650b56 0x10c400b849f1042 0x137415080b1115e) (w 0x8cc0d28067055a 0x17e12b80fd0b8e 0x19e4df81b901f1 0x2b411987470f96)) (q (w 0x7c2e382290c12 0xf412b874501fa 0xfe4053401f8056 0x92c42f806b0772) (w 0x383c1af836307ca 0xfd40c740a1958e 0x286376805d0142 0x7dc4468c2104bd))))) (q (q (q (q (w 0xb7c050824106d2 0x2b416387470f96 0x1d1401e823301fa 0x19a00fc01f0102) (w 0x8a412b86090b8e 0x8cc07e80ad0f96 0xac00f8747007a 0x14d4339401f8e8a)) (q (w 0xdfc45f8bb28057 0x206303816a80cf 0x264a050c79b1471 0xe22051c01f0f3a) (w 0x97a053c1db06f6 0x7bc0f8867f0d4e 0x18c36282370386 0x5e41a040db8d9a))) (q (q (w 0x99c06d8673021b 0x2d245a181c9014e 0x4bc08480ad004e 0x8b41bf8d650a82) (w 0x171c0568233162e 0x97a013c0ef04ae 0x6540d2801d02f2 0x55411a81d5025e)) (q (w 0x18c10d84e900ce 0xa94069401d848e 0x19e22183a30a3a 0x5e40f781bf04bd) (w 0x754033812f1c42 0xa1c1344067848e 0x146c36f8d370e4a 0x1e0c00e86b300ce)))) (q (q (q (w 0x171c0fa81dd015a 0x95c0e380ef01fa 0xdf46ab401d8392 0x43419040678186) (w 0x171c1198067003a 0x71c077825701fa 0x21f445788d70212 0x3f4013882d10ce)) (q (w 0xdfc486812e803b 0x9e0778257162e 0xda412f8c21025d 0x1dfc120807f0192) (w 0x8cc3a383c30142 0x1d1457880fd015a 0x7c01e879b0146 0x9c45786430a22))) (q (q (w 0x3a9c57888d50c0a 0x1d1c1e1801d0f36 0x1d1407e85c7015a 0x3bc051803d04ae) (w 0x424007401d803e 0x7c3a3801d004f 0x7e0ec853c803b 0x7c4168b750425)) (q (w 0x97c1a081d9054e 0x8cc023817908ca 0x71c2b6812f015a 0x2e3c12b80fd0786) (w 0x95c00e856d025e 0x1d14051803d01fa 0x4fc42f401d8e8e 0x7e0498113080e))))))) (q (q (q (q (q (q (w 0x14c09c85250d85 0x741e888df1c62 0x1b140b981e6808f 0x4440744053813a) (w 0x44407a405380a6 0x1fe0f982c680cf 0x301c1674093803a 0x145428040a18e2e)) (q (w 0x286050878b03d6 0x183431c872303f5 0x116c25580a10c1e 0x21dc5d28675087a) (w 0x236c48087dd116a 0x8440b2824115ca 0x2114426884f0baa 0x1b7c37080471096))) (q (q (w 0x18fc31e8c271a5a 0xcb45d680c10616 0x95c0e3824701f2 0x3f40ec86b30452) (w 0x20ac6894047807a 0x740238b69014a 0xf412f80ad0682 0xf43e582c70e8a)) (q (w 0x1f403f40478126 0xeb46d24093803a 0x344a050c2eb0222 0x2ae40768325053e) (w 0x28e2b5832d0242 0x7da060c8411b59 0x52c20c40c38d26 0x4bc60f80888193)))) (q (q (q (w 0x1d1404680fd006a 0x7416c809304be 0x7da01ac03d0f96 0x1f2c049825f0016) (w 0x2b401e824f007a 0x3a9a044c03d01f2 0x34e00e82d907ba 0x171c6898c810141)) (q (w 0x95c3e5833101da 0x224192803d006a 0x3f4056801d05b2 0x7401e808901b2) (w 0x64a01ac74701a6 0x3bc02340898116 0xc2c01a82570c7a 0xf43e5809304be))) (q (q (w 0x2eb409780630112 0x76401a83410016 0x1f2c049825f015a 0x2e01e824f007a) (w 0x2c07c82830039 0x2ba044c2c7007a 0x11c10d83430872 0xb1c114808904ae)) (q (w 0xd40e3809304be 0x2c07c80ad0f96 0x1d1c00e807d007a 0xaf43508ba08017) (w 0xd61ea86e4803b 0x11e20480950121 0x17203ec00b02d1 0x2a202ec1390ed6))))) (q (q (q (q (w 0x2da407c40898bb6 0x24644282c68117 0x31464b82b710bd 0x16540178cd90092) (w 0x1a7c4e3402f8d3e 0x35ac65a40938a62 0x1eec34f802f0a62 0x1eec47184828143)) (q (w 0x6d41cc800c8153 0x342433e400d8f76 0x1b3402687371142 0x25604a86ca815f) (w 0xa2439a828f057d 0x2de400a40c58d8a 0x1b0c062869f17aa 0x56366804d0d8a))) (q (q (w 0x1cea062c19103fd 0xbc0508cb504ea 0x302017c69f0a62 0x1b471240a1807e) (w 0x1ca200cc7bb0032 0x17dc0d9838f0152 0x7f2036c5810ed6 0x1bbc0c740a98772)) (q (w 0x38941af40c187fe 0x2bca060c0c100ba 0x34e1ba85d9017a 0xaca06dc6e90279) (w 0x23e405981db0c02 0x36c3b7832b0ade 0x9041ba824701a6 0x2ce00581670f96)))) (q (q (q (w 0x17446e83ad0151 0x2c38040a98182 0x34e00581468183 0x5ea074c00b02cd) (w 0x2c0e2410d8016 0x4c60058e868243 0x4209ec00b0751 0x2c75840118016)) (q (w 0x51e0058886827f 0xea014c00b0051 0x2c07f403b8016 0x1e005800681ff) (w 0x2e15e86a1015d 0x36407c80b30141 0x1ba4005825f03b2 0x2b438a83fd04ae))) (q (q (w 0x4416812f00fa 0xf407487cb0482 0x2be191856e8143 0x3a412083750142) (w 0xf40568b8f0f96 0x22ec46e82f48143 0xa443428ccb0a46 0xd9c46240b3872e)) (q (w 0xe412f81d90166 0x1b3400582851c46 0x3a42e48b8f015a 0xc8c339400b84ae) (w 0x2c65288f90c02 0x1f2c07480a10152 0xf403e80ad04ae 0x9041ba80ae8017)))))) (q (q (q (q (q (w 0xf43e580ad01d2 0x97c04780f88143 0xff401e888d1cf6 0x210c5c7812f0e2a) (w 0x20cc47d8afb02e2 0x15bc4618ae5070e 0x28416383231bee 0x2c031821b127e)) (q (w 0x1f2c05680e9048e 0x952005c03d04ae 0x2234163408f911a 0x284061825e8143) (w 0x2e01e80ad0016 0x71c4a4807f04bd 0x6c163407f81d2 0x286056807f0482))) (q (q (w 0xd740c080310831 0x9541e88e7b072e 0x97c0ec856f06ce 0x1f2c03f82410142) (w 0x71c36e81210452 0xf407480ad0016 0xd04048832e80ff 0x103a005c00b00fe)) (q (w 0x2b4074825f002a 0x1f2c163888d0466 0x56005810d007a 0x19fc061829704a9) (w 0x8a405680150d0e 0x1a1c5a84015807a 0x39c6df827d00ff 0x1e1c3c483bf03c2)))) (q (q (q (w 0x3e40d28ccf017a 0x2514164837703b6 0x22d43ef825d058e 0x23fc12f884911b6) (w 0xd6c47c88fb11fa 0x540e386dd159a 0x8a40058233059a 0x1f2c05680e9048e)) (q (w 0x82005c03d04ae 0x5628e81e3086e 0x1724709805912bd 0x2fe414380148043) (w 0x236c2e48bb717f6 0x19cc479881311f6 0x1b7434788f90c02 0x5408c812e802b))) (q (q (w 0x236c616825f0042 0x1a3c47c88fb0c02 0x1acc03481c70dba 0xff407480ef0f96) (w 0x251405b81b0802b 0x9641548387107e 0x2fe40f184370e0e 0x71c08c812f17f6)) (q (w 0x24fc1fe824702be 0x97c33880e90436 0x18c33981d3185a 0x180446d87cb002a) (w 0x540a688f911f6 0x3bc2e480ad00fa 0xf412b80e90016 0x1a40698d9c802b))))) (q (q (q (q (w 0x20fc02d81648143 0x1a845cc809f0362 0x6da02dc715089a 0x14745fc82171462) (w 0x16c0e3802102aa 0x4640978adf086e 0x16e412f8af3048e 0x236c46281d303b6)) (q (w 0x1f7c47e88b511f6 0x18c338821b11fe 0x17245df88f90c02 0x284074825701de) (w 0x1f400a8233059a 0x3a400587cb015a 0x4641974015807a 0x1a4054c3410143))) (q (q (w 0x2a60af80a8815f 0x98c10f8459084d 0xb4c19d80ff0012 0x14ec12083b1172e) (w 0x18c12b80e9048e 0x13a004c09f1092 0x13f423984711002 0x22d425287fd0d76)) (q (w 0x128440a812a809f 0x3bc02d81cf00aa 0x1aec14586be80ab 0xd2402a84a5009e) (w 0x27c08481c90012 0x4bc197844d1732 0x76c0e9866d0232 0x16e44628af304be)))) (q (q (q (w 0x1f7c0548233059a 0x23f447f88cb1026 0x53447c88fb11e6 0x1a1c05780630436) (w 0x2b4123807d002a 0x2c07785c90f96 0x2601e825701d2 0x32d415d838d0191)) (q (w 0xf441ae40158f76 0x217c71285ae809f 0x197c0d981af0a5e 0x23a02acb7f0cc6) (w 0x80c079405b807a 0x11ac48c82b705de 0x1414088808510be 0x2b946fb821b04aa))) (q (q (w 0x97c0ec89071096 0x1f2c05680e900b6 0x2420b8581007a 0xd64241405b80fa) (w 0x37aa042c6a1057a 0x1542b18cb511ea 0x16044468019010a 0x6603e841711ba)) (q (w 0x11ac330824d01e5 0xadc6be82070536 0x21646e850510be 0x54711848300a9) (w 0x160420b88dd00da 0x105414e802a802b 0x3407c81ed007e 0x230c42782c906ce)))))))) (q (q (q (q (q (q (q (w 0x54031821b0afe 0xbc0ec812f010a 0x90446e801904be 0x1f42c0841700b6) (w 0xf43e580ad01d2 0x2c8c135400d8012 0x141418180f510be 0x562c084170206)) (q (w 0x97c0178693025d 0x1eec446800d0f76 0xf411480ad00fa 0x572006c2c70012) (w 0x3cc117856316ca 0x1a841bb8c650096 0x217c1038523011a 0x1f42c08505082e))) (q (q (w 0x155c0de80028033 0x157c218822705d6 0x7a433a894d116e 0x215433f8685041e) (w 0x1b9c2e2815315ca 0xa8c462884b108a 0x76467c8bab0d26 0xa740cb801904be)) (q (w 0xedc4338e5d0806 0xb3400a82410002 0x81c291800d0466 0x234282812f10be) (w 0xb1c1148581082e 0x2431b807d0a76 0x2b43e5824701d2 0x60048c0d007a)))) (q (q (q (w 0x1f2001c23d039d 0x1f2c18580f901b2 0x4007888d00ea 0x40078e1f007a) (w 0x3401e82f2801b 0x5143e540018002 0x2d2c3b6400d8e5a 0x60c42f40158b9a)) (q (w 0xf5459b401983f2 0x1db42e68a6a8057 0x94404d402f994a 0x43c0c440558166) (w 0x97a02dc3d502b2 0x3a4075806d83e6 0x86a03ac0ad038e 0xd7411b82511c8e))) (q (q (w 0x15bc45c836715ee 0x97c1a081d9185a 0x217c03a82410036 0x105c36e85050222) (w 0x3a403e80ad0b02 0xf411481c70f96 0x2e163800b0002 0x2e00582650011)) (q (w 0x3c06c800d00d9 0x3601e807d0016 0x2e00680270015 0x2b52006c0d31471) (w 0x17141dd861100b2 0x10c40118557035a 0x19c40cc8cb91b9e 0x21243ef827f01f2))))) (q (q (q (q (w 0x217c05883770c02 0x97c47c88ff03a6 0x15bc0928505128a 0x105c36e835b159a) (w 0x1f400480ad0b02 0x2c16682330f96 0x401e81c701d2 0x4411400f8596)) (q (w 0x8a2007c2cb001e 0x8e01e800f0212 0x6a407880fb05b9 0x18dc159881d104e) (w 0x18044a2835b0012 0x49c1d880a710a2 0xb340b688f310aa 0x23fc3ef87e1029e))) (q (q (w 0x1f2c56688f91092 0x8c0e482d30252 0x2b436e800b0466 0x3bc0748001038e) (w 0x28401e800f0452 0x97c03e800f0452 0x40e380ad06b6 0x3a400582330f96)) (q (w 0x10741144001807a 0x904004807d001e 0x8cc06e803d0002 0x6005803d0f96) (w 0x1d240004009858a 0x3e1dc850e8017 0xe12011c3b51c11 0x96c739845f006e)))) (q (q (q (w 0x434f8b630cfa 0xde1008b7c804f 0x19a02cc0930d89 0x1b6000831b0322) (w 0x8143e380cb1689 0x1d6000880b012e 0x1440998cd3026d 0x924200885e80fb)) (q (w 0x14403e806b048a 0x20ac4f18b2a80a3 0x3a0203ec00116c6 0xf6c48c4085818e) (w 0xc6c1758b2b0ad2 0xfcc066408f8002 0x414079409388ca 0x2c841bb85230096))) (q (q (w 0x25e000831d0402 0x26e03e81f30149 0x7f4204816311dd 0x2861f0822a813f) (w 0x21407984ad0739 0x11b430f8c05011e 0x2042c00100ce 0x2ccc03a40a78276)) (q (w 0xa6455d8c8701da 0xee447840759a22 0x26a057c1850153 0x1d400040b3806a) (w 0x64016834c80eb 0x132022c05d008a 0x2026c6cd00b2 0x2022c159008a)))))) (q (q (q (q (q (w 0xc7c00040598666 0x2f618e8000816f 0x2061c38b0001 0xb5c00040c78726) (w 0x33606880008193 0x2068c39f0001 0xe5400040d98636 0x39e65f800081bb)) (q (w 0x2074c9a30001 0x202c00040eb9642 0x32e065800081e3 0x207acb2d0001) (w 0x2403040fb9c5e 0x605580008013 0x32030ceaf0051 0x94407d400d80d2))) (q (q (w 0x364042406987a6 0xe414280548157 0x4b402240398186 0x2a446e405580ba) (w 0x400c826f02b2 0x31c02a405d80d2 0x33c08d4045808a 0x294063824b0152)) (q (w 0x233202ac03500b6 0x39c1af835d0272 0x2a60cf84ea80b7 0xc12063ce5b0021) (w 0x162405e85051376 0x441c180a8817b 0x441b782fe8153 0x33406880c8819f)))) (q (q (q (w 0x86c036876b00a6 0x223412f86930462 0x95c06c80ad01fa 0x2c5c78017025e) (w 0x9da029c011007a 0x8c410d806d0d9a 0x12c00e825f0d26 0x4bc00b856d00a6)) (q (w 0x3f412b85d3171e 0xf400880ad0016 0x3bc16380d9010a 0x2b404c82c6803b) (w 0x53447c860100c6 0x3bc07e82570ba6 0x74119800b000e 0xb1a025c011007a))) (q (q (w 0x14e42044037806e 0x1245cc84971746 0x181434f8465006e 0x69432585111826) (w 0x22d405d804b01f2 0x3f42e9814d11fa 0x3bc00e8233000e 0x4401e82570016)) (q (w 0x4044468086806f 0x4bc0b0819d04be 0x181419b80df006e 0x3e40d28c130c96) (w 0x203c45a804b0176 0x53447c88fd0c02 0x95c00385d300c6 0x8cc056800b01fa))))) (q (q (q (q (w 0xde008803d003a 0x3bc114802b04a9 0x36a2015c03d006e 0x2a447c80db10fe) (w 0x14420385c50ee2 0x1c5436686e70d8a 0xc4404f802d0772 0x31c00883650d26)) (q (w 0x904349836f076e 0x8a4446804504be 0xf4008863701de 0x29c0e58302808b) (w 0xb82024c03d01d2 0x23ec0718ce110b6 0x230457288111106 0xfc34981610112))) (q (q (w 0x18c024825f0622 0x2b407e8715008a 0x18dc077801d0466 0xf5401580f701f2) (w 0xdc01a8017025e 0xf400883650016 0xc2200ec0ef058e 0x1cc25481a7084a)) (q (w 0x1e2c2d48645103a 0x36c0f58ba5119e 0x24044098881115e 0x2c5c44c8107042a) (w 0x18242b688951136 0x95c277824106fe 0x1c5405580670072 0xff407e801d0b9a)))) (q (q (q (w 0x1ba436986cd01b2 0x2411480ad0dce 0x5c097888d04be 0xd940058063004e) (w 0xaaa015c03d0022 0x2b400580fd02c2 0xde01e86010056 0x23e401b8027025d)) (q (w 0x3f400e85cd0eda 0x4401e802b0016 0x3c408b8074804f 0x36a2015c03d016e) (w 0x2fc44d80db1102 0x3dc188803f0a82 0x742e6871501f2 0x1c31b86e701fa))) (q (q (w 0x2b4349800b00c6 0xac01e801106ca 0x97c026812f002e 0x18c004888d000e) (w 0xf401382330016 0x278c19b40098022 0x3dc340805f0c0a 0x2da4046846501f2)) (q (w 0x9c34f801d0016 0x2d741bf4037807a 0x4407e8257005e 0x121c12f402f807a) (w 0x173403880490eda 0xdc097802f01fa 0x2b400e80270012 0x26008803d0016))))))) (q (q (q (q (q (q (w 0xbc0fb402785b2 0x8cc0038063015a 0xf400e800b004e 0x303400482c6800f) (w 0x261878007800e 0x2b407e801712b5 0x7601e80110012 0x24008803d0561)) (q (w 0x25c05781e4804f 0x2c07e891504ae 0xf4048812f015a 0xbe16380090022) (w 0xde01e830301d1 0x245412b80af058e 0x4bc017800b01fa 0xf400880ad0122))) (q (q (w 0xddc07b402f8012 0x3f4442812f18b6 0xb1c0048011007a 0x2b400580fd0b9a) (w 0xbe01e8011005e 0x32409e80650261 0x99413980590c42 0x15ac07b81cd0162)) (q (w 0x316c40b854704ae 0x4bc1978017122a 0x23e4300889902f2 0x2c07e85cd0eda) (w 0x2b401780ef004e 0x44004803d000e 0x9cc3108174802f 0x245462d82570ad6)))) (q (q (q (w 0x3f42e68179025e 0x3bc05680170016 0x44004803d005e 0x4fc1d68112802f) (w 0x1c06c806d00ce 0x8a401e803504aa 0x22a017c03d0016 0xdbc22b816f0622)) (q (w 0x5c12f8233076e 0x441208229015a 0x9201cc009007a 0x10c0d080b5087a) (w 0x3e430489670a82 0x4d45b482570146 0x173400b834104be 0x377447c88990c02))) (q (q (w 0x4407e80ad0dba 0xb1c003803d0012 0x2c01c802f0482 0xb52012c03d0452) (w 0x3e2017c0070136 0xbc40b7831100f2 0x8cc1db836f08ae 0x5c120825f005e)) (q (w 0x2b4097891504ae 0x24008803d01fa 0xf400580250452 0xd040058025003a) (w 0x7a012c007002e 0x1a4000801f827e 0x6003802500ba 0x24c6be801f0189))))) (q (q (q (q (w 0x54200fc00708ca 0x7c168816f1236 0x317c3858e2103de 0x20bc46d87df191a) (w 0x2fb447c88fb11fe 0x2b436e834104ae 0xa9c07e80250452 0x97c00580010466)) (q (w 0xf41b28009002e 0x6200fc0070022 0x16c1de86fd04a2 0x118c293800e8033) (w 0xf41f183030142 0xb402080c0801f 0x2dc404a86cb0282 0xb60038e2304a2))) (q (q (w 0x92c1298159008d 0xd9c01680a10316 0xebc007816f08ae 0x4119801f0032) (w 0x2b400b825f0016 0xf40048011004a 0x1409180568003 0x12a40e881d71112)) (q (w 0x139c0448673087a 0x3f400a895f0042 0x23e446b86010016 0x1a3c2e486091cea) (w 0x5c1a0825f0d66 0xd9411480ad0dba 0x1c01e80090022 0x95c09a8254800b)))) (q (q (q (w 0xf41148001000a 0x245400580fc8003 0x3e09780ad04ae 0xf400480110002) (w 0x6402e80548033 0x660038025002e 0x316c07b807d0055 0x2b400580fd0b9a)) (q (w 0x5c00080a5025e 0x1c00c800504ae 0xb1c0048011007a 0x32401980d68003) (w 0x9e4176840d0aba 0x181403585ff0f2e 0x1b144af814709c2 0x388417e82c1093e))) (q (q (w 0x8cc19e800b08ca 0x97c08481c90336 0x95c2e48241002e 0x405686dd01de) (w 0x240088007007a 0xb940658114800b 0x10143428c05032e 0xebc231850f0976)) (q (w 0x394014862510be 0x8cc153859d016e 0x144c00b825f04ca 0x66004803d000e) (w 0xc44011816d04d1 0x13dc0e4801901f2 0x1f7c62f807b0a22 0x1f9c47d88ff11b6)))))) (q (q (q (q (q (w 0x994119873d06de 0xd0412f86b3000a 0x1e0c05686dd002e 0xf400482410002) (w 0x3a002c0070022 0x3e0048011007a 0x1f7c03d81090391 0x994119873d11fe)) (q (w 0x97c1208005001e 0xf400080ad002e 0x1d3a002c0090022 0xf5c29b8cc3193e) (w 0x400b80c300d2 0x14084800d000a 0x184002400d8002 0x1c000800d04ca))) (q (q (w 0xd8c0a38012801f 0x3bc16082090d8a 0x115c1b383eb07d2 0xebc00283e702de) (w 0x8cc00b825f001e 0x2b4000800d04ca 0x44004803d000e 0x19fc23180a4801b)) (q (w 0x3c4d6800d0d0a 0x1c00b8001000a 0x26aa002c20b0003 0x56c6d985d31872) (w 0xd444282570682 0x15ac05682290686 0x3b407c846d0ac2 0x36403383ad011e)))) (q (q (q (w 0xd9400480050022 0x36000803d000e 0x3b400680b30215 0xeb4236808f0ac2) (w 0x1c06c80fd00ce 0x18140fe400d807a 0x127c1a98ba9023a 0x23cc233890110aa)) (q (w 0x8cc1db873d06de 0xd0c056800b001a 0x2401e82410452 0x9c0088007000a) (w 0x147c649400d8002 0x22141bc88930682 0x8e425082c3031a 0x184c304812f0476))) (q (q (w 0x8745d986bd19ae 0x23ec47986011196 0x3f42e68ddd11f2 0x364033800b09de) (w 0x3405682290686 0x9c00880090482 0xf40028365000e 0x33c06a400f8002)) (q (w 0x232c42a823d0472 0xdbc47d88f30076 0x3c11983b70e7a 0x9041148343015a) (w 0x1401e8001001a 0x360048011000e 0x4847328cd10191 0x524018809d0282))))) (q (q (q (q (w 0x6c005804f072e 0x8141e880dd0186 0x1c06c800d1c02 0x50c079400f8002) (w 0x10c44658cd7093e 0x17346ee84e711f6 0x814007800b01fa 0x364700825f16b6)) (q (w 0x3411483430036 0x24002803d015a 0x1c00080270022 0xd46d98256801f) (w 0x260c46b8327165e 0x2b411483431d82 0x240088005007a 0x265a009c0070002))) (q (q (w 0x3ac074803708da 0x3c119801304be 0xf4006800b01fa 0x231c1618cd68027) (w 0xefc1e083810706 0x3b0427f8c9b11ae 0xd0c12f8341054e 0x1400480ad0452)) (q (w 0xf4003801106ca 0x2f412b40178002 0x2ecc3c5812f0c12 0x23e447986011202) (w 0xebc00580fd1bba 0x8cc009801701d2 0x8a41a180ad001e 0x24002803d001a)))) (q (q (q (w 0x1c00080270022 0x3e3c1800d858e 0x52009c0ef0019 0xf5c08e87970c0a) (w 0x4c013801101ea 0x4240064017801a 0x20406f82208033 0x89c0dd80150ace)) (q (w 0x164412f808303a2 0x204c47f870702f2 0x10f46fb8beb11e6 0x2ecc0978465176e) (w 0x17340a688f90c02 0xd9400580fd015a 0x3401380110026 0x4004803d000a))) (q (q (w 0x90c5ed825e802b 0x3dc70a81a3016a 0x119444c801501f2 0x23e43008bb3025e) (w 0x3f405685cd029a 0x24002803d0016 0x9c400080130022 0x9b200ac03d001a)) (q (w 0xec40d581290006 0x5411980cf05a6 0x23cc42a87070e0a 0x7245db843d17d6) (w 0x53447c86010032 0x2c07e80ad0b9a 0x440098365000a 0x4004803d004e))))))))) (q (q (q (q (w 0x34c31086e48007 0xc1208a39002e 0x23e43008bb3025e 0x3f405685cd029a) (w 0xf4003800d0016 0x4400080050012 0x2ecc097807f0026 0x17340a688f90c02)) (q (w 0x4c056800b01fa 0x240028011007a 0x182c0ad40038002 0x441b280090026) (w 0x5f41104015800a 0x5428f81871122 0x90410e8e13047a 0x133447f88f308de))) (q (q (w 0xa045db843d0fae 0x356c13088cb15fa 0x37dc00188fb11b6 0x17340a688f90c02) (w 0xf4056800b01fa 0x9c002800f06ca 0x400880130012 0x47c05c87fa801f)) (q (w 0x1dc0b881df01c2 0x1bc11f81c91076 0x3c0e084a30692 0x2bf466b828104c2) (w 0x236c4658df71ab6 0x23ec266843d0c02 0x5343eb8bb711f2 0x2b400580fd0b9a)))) (q (w 0xf41b280130006 0x240028001001a 0x603f80270022 0x4197800b0039) (w 0x13000e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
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
  have good : Claims4 f s2475458 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3403,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u115 Z933 115),Z4051,(R u115 Z933 115),(R u115 Z933 115)⟩,(R Z1609 u64 64),Z2380⟩,⟨⟨(R u71 Z309 71),Z3656,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),Z4137,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1825,(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨Z552,Z3880,Z552,Z552⟩,Z1384,Z1979,(R Z2805 u114 114)⟩,⟨⟨(R u71 Z714 71),Z3979,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1496,(R u107 Z2250 107),(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3479,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z983,(R Z4070 u114 114),Z983,Z983⟩,(R u1 Z1644 1),(R u107 Z2414 107)⟩,⟨⟨(R u1 Z370 1),Z3733,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1172,Z4160,Z1172,Z1172⟩,Z1860,(R u115 Z2680 115)⟩,⟨⟨Z586,Z3918,Z586,Z586⟩,Z1405,Z2034,(R Z2883 u64 64)⟩,⟨⟨Z752,Z3997,Z752,Z752⟩,Z1522,Z2269,Z3295⟩⟩,⟨⟨⟨Z162,Z3546,Z162,Z162⟩,⟨(R Z1027 u5 5),Z4089,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1705,Z2453⟩,⟨⟨Z437,Z3782,Z437,Z437⟩,Z1212,(R Z1900 u69 69),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z625,Z3942,Z625,Z625⟩,Z1422,(R (R Z2138 u41 41) u58 58),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u1 Z798 1),Z4015,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1544,(R (R Z2327 u105 105) u125 125),Z3314⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3610,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1069 6),Z4109,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1777 107),Z2483⟩,⟨⟨Z486,Z3858,Z486,Z486⟩,Z1354,(R u70 Z1941 70),Z2766⟩,⟨⟨(R u70 Z667 70),Z3961,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u122 Z3093 122)⟩,⟨⟨Z872,Z4033,Z872,Z872⟩,Z1570,Z2356,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z945,(R Z4056 u114 114),Z945,Z945⟩,(R Z1613 u64 64),Z2385⟩,⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1124 7),Z4142,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1833,Z2658⟩,⟨⟨Z563,Z3900,Z563,Z563⟩,Z1388,(R u71 Z1997 71),Z2814⟩,⟨⟨(R u71 Z723 71),Z3983,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1506,(R u107 Z2254 107),(R u59 Z3230 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3501,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,Z4075,Z995,Z995⟩,(R u65 Z1670 65),(R u107 Z2419 107)⟩,⟨⟨(R u65 Z396 65),Z3754,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1184,Z4164,Z1184,Z1184⟩,(R Z1875 u5 5),Z2690⟩,⟨⟨Z599,(R Z3925 u114 114),Z599,Z599⟩,Z1409,Z2043,Z2899⟩,⟨⟨Z761,(R Z4001 u114 114),Z761,Z761⟩,Z1531,(R (R Z2297 u41 41) u61 61),Z3299⟩⟩,⟨⟨⟨Z188,Z3566,Z188,Z188⟩,⟨Z1037,Z4094,Z1037,Z1037⟩,Z1720,(R Z2460 u64 64)⟩,⟨⟨Z448,Z3805,Z448,Z448⟩,(R (R Z1291 u25 25) u58 58),(R u6 Z1909 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z633,Z3946,Z633,Z633⟩,Z1428,(R Z2143 u58 58),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u65 Z830 65),Z4019,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1549,Z2332,Z3319⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3616,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u115 Z1784 115),Z2487⟩,⟨⟨Z506,Z3862,Z506,Z506⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1949 70),Z2771⟩,⟨⟨(R u70 Z674 70),(R Z3965 u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1482,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3158⟩,⟨⟨(R Z895 u114 114),Z4037,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1575,Z2360,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3437,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z4061,Z972,Z972⟩,Z1627,Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z4146,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1844,Z2662⟩,⟨⟨Z574,Z3905,Z574,Z574⟩,Z1392,Z2011,(R Z2829 u51 51)⟩,⟨⟨(R u71 Z730 71),Z3987,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,(R u107 Z2258 107),(R (R (R Z3259 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3512,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1001,Z4079,Z1001,Z1001⟩,Z1693,Z2424⟩,⟨⟨Z421,Z3760,Z421,Z421⟩,Z1193,Z1881,(R Z2699 u114 114)⟩,⟨⟨Z609,Z3931,Z609,Z609⟩,Z1414,Z2054,Z2904⟩,⟨⟨Z777,Z4007,Z777,Z777⟩,Z1535,(R (R Z2302 u41 41) u61 61),Z3305⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3575,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1045,Z4099,Z1045,Z1045⟩,(R Z1742 u114 114),Z2465⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,(R Z1295 u58 58),(R u6 Z1921 6),Z2755⟩,⟨⟨(R u6 Z647 6),Z3950,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1450 u25 25) u61 61),(R u122 Z2160 122),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z849,Z4024,Z849,Z849⟩,Z1561,Z2340,Z3325⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3625,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z4119,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1805,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u107 Z513 107),Z3868,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1375,(R u7 Z1962 7),Z2783⟩,⟨⟨Z686,Z3971,Z686,Z686⟩,Z1486,Z2236,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z900,Z4043,Z900,Z900⟩,Z1581,Z2365,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3456,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,Z4065,Z976,Z976⟩,Z1637,Z2410⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3710,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),(R Z4151 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1849,Z2666⟩,⟨⟨Z578,Z3910,Z578,Z578⟩,Z1400,Z2023,Z2865⟩,⟨⟨Z745,Z3991,Z745,Z745⟩,Z1516,Z2264,Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,Z4085,Z1013,Z1013⟩,Z1698,Z2437⟩,⟨⟨Z428,Z3775,Z428,Z428⟩,Z1202,Z1889,Z2716⟩,⟨⟨Z616,Z3936,Z616,Z616⟩,Z1418,Z2062,(R Z2909 u119 119)⟩,⟨⟨Z787,Z4011,Z787,Z787⟩,Z1539,Z2317,Z3309⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3593,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1054 u69 69),Z4104,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1746,Z2473⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,Z1322,Z1926,Z2761⟩,⟨⟨(R u6 Z653 6),Z3955,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,(R u107 Z2201 107),(R u122 Z3089 122)⟩,⟨⟨Z860,Z4029,Z860,Z860⟩,Z1565,Z2345,Z3333⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),Z4132,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1820,(R Z2567 u58 58)⟩,⟨⟨Z527,Z3876,Z527,Z527⟩,Z1379,(R u7 Z1974 7),Z2794⟩,⟨⟨(R u7 Z700 7),Z3975,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1491,Z2240,(R u122 Z3195 122)⟩,⟨⟨Z926,Z4047,Z926,Z926⟩,Z1585,Z2369,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3405,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u115 Z937 115),Z4052,(R u115 Z937 115),(R u115 Z937 115)⟩,(R Z1610 u64 64),Z2381⟩,⟨⟨(R u71 Z310 71),Z3658,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z4138,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1828,(R (R (R u115 Z2645 115) u119 119) u123 123)⟩,⟨⟨Z553,Z3881,Z553,Z553⟩,Z1385,(R u71 Z1988 71),Z2808⟩,⟨⟨(R u71 Z717 71),Z3980,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1497,(R u107 Z2251 107),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3491,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,Z4072,Z986,Z986⟩,(R u1 Z1647 1),(R u107 Z2415 107)⟩,⟨⟨(R u1 Z373 1),Z3735,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1174,Z4161,Z1174,Z1174⟩,Z1866,(R u115 Z2681 115)⟩,⟨⟨Z587,Z3921,Z587,Z587⟩,Z1406,Z2035,(R Z2884 u64 64)⟩,⟨⟨Z755,Z3998,Z755,Z755⟩,Z1523,Z2275,Z3296⟩⟩,⟨⟨⟨Z163,Z3550,Z163,Z163⟩,⟨Z1032,Z4090,Z1032,Z1032⟩,Z1707,(R Z2456 u64 64)⟩,⟨⟨Z440,Z3783,Z440,Z440⟩,Z1213,(R Z1901 u69 69),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3943,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1423,(R (R Z2140 u41 41) u58 58),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4016,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1545,(R (R Z2328 u105 105) u125 125),Z3316⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3611,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1074 6),Z4110,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u115 Z1778 115),Z2484⟩,⟨⟨(R Z500 u43 43),Z3859,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1356,(R u70 Z1944 70),Z2767⟩,⟨⟨(R u70 Z668 70),Z3962,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u122 Z3094 122)⟩,⟨⟨Z873,Z4034,Z873,Z873⟩,Z1571,Z2357,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4058,Z951,Z951⟩,Z1616,Z2386⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3675,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1126 7),Z4143,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1837,Z2659⟩,⟨⟨Z564,Z3901,Z564,Z564⟩,Z1389,(R u71 Z1999 71),Z2815⟩,⟨⟨(R u71 Z726 71),Z3984,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,(R u107 Z2255 107),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3505,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4076,Z998,Z998⟩,(R u65 Z1673 65),(R u107 Z2420 107)⟩,⟨⟨(R u65 Z399 65),Z3756,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1186,Z4165,Z1186,Z1186⟩,(R Z1877 u5 5),Z2691⟩,⟨⟨(R Z601 u5 5),(R Z3926 u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1410,Z2045,Z2901⟩,⟨⟨Z771,(R Z4002 u114 114),Z771,Z771⟩,Z1532,(R (R Z2299 u41 41) u61 61),Z3300⟩⟩,⟨⟨⟨Z189,Z3568,Z189,Z189⟩,⟨Z1039,(R Z4095 u114 114),Z1039,Z1039⟩,Z1721,(R Z2461 u64 64)⟩,⟨⟨Z450,Z3806,Z450,Z450⟩,(R (R Z1292 u25 25) u58 58),(R u6 Z1914 6),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3947,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1430,Z2154,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4020,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1550,Z2333,Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3617,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z4115,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u115 (R u107 Z1786 107) 115),Z2553⟩,⟨⟨(R u107 Z507 107),Z3863,(R u107 Z507 107),(R u107 Z507 107)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1951 70),Z2776⟩,⟨⟨(R u70 Z676 70),(R Z3966 u114 114),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1483,Z2223,Z3178⟩,⟨⟨(R Z896 u114 114),Z4039,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1576,Z2361,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3439,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z4062,Z973,Z973⟩,Z1634,Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3696,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),(R Z4148 u114 114),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,Z2663⟩,⟨⟨Z575,Z3906,Z575,Z575⟩,Z1393,Z2016,(R Z2832 u51 51)⟩,⟨⟨(R u71 Z732 71),Z3988,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,(R u107 Z2259 107),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z4081,Z1002,Z1002⟩,Z1694,(R u107 Z2425 107)⟩,⟨⟨Z424,Z3761,Z424,Z424⟩,Z1194,Z1883,Z2700⟩,⟨⟨Z610,Z3932,Z610,Z610⟩,Z1415,Z2059,(R Z2906 u119 119)⟩,⟨⟨Z781,Z4008,Z781,Z781⟩,Z1536,Z2304,Z3306⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3585,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1048,Z4100,Z1048,Z1048⟩,(R Z1743 u114 114),Z2469⟩,⟨⟨Z463,Z3825,Z463,Z463⟩,(R u122 Z1310 122),(R u6 Z1923 6),Z2758⟩,⟨⟨(R u6 Z648 6),Z3952,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1451 u25 25) u61 61),Z2161,Z3052⟩,⟨⟨Z854,(R Z4025 u114 114),Z854,Z854⟩,Z1562,Z2341,Z3327⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3629,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1097 70),Z4120,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1807,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u107 Z516 107),Z3873,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1376,(R u7 Z1965 7),Z2787⟩,⟨⟨(R u7 Z688 7),Z3972,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,Z2237,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R Z921 u51 51),Z4044,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1582,Z2366,Z3380⟩⟩⟩,⟨⟨⟨⟨Z35,Z3469,Z35,Z35⟩,⟨Z977,Z4066,Z977,Z977⟩,Z1638,Z2411⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3712,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1158 u119 119),(R Z4152 u114 114),(R Z1158 u119 119),(R Z1158 u119 119)⟩,Z1850,Z2667⟩,⟨⟨Z579,Z3912,Z579,Z579⟩,Z1402,Z2025,Z2869⟩,⟨⟨Z746,Z3992,Z746,Z746⟩,Z1517,Z2266,Z3292⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,Z4086,Z1019,Z1019⟩,Z1699,Z2444⟩,⟨⟨Z431,Z3776,Z431,Z431⟩,Z1204,Z1890,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z618,Z3937,Z618,Z618⟩,Z1419,Z2117,(R Z2910 u119 119)⟩,⟨⟨Z789,Z4012,Z789,Z789⟩,Z1540,(R (R Z2323 u105 105) u125 125),Z3310⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3596,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1060 6),Z4105,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1770 u43 43) u51 51),Z2476⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,(R u59 Z1329 59),(R u70 Z1935 70),Z2762⟩,⟨⟨Z656,Z3956,Z656,Z656⟩,Z1468,(R u107 Z2203 107),(R u122 Z3090 122)⟩,⟨⟨Z863,Z4030,Z863,Z863⟩,Z1566,Z2346,Z3335⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3652,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),(R Z4133 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1822,(R u115 Z2630 115)⟩,⟨⟨Z528,Z3877,Z528,Z528⟩,Z1380,(R u7 Z1976 7),(R Z2800 u114 114)⟩,⟨⟨(R u7 Z701 7),Z3976,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1492,Z2241,(R u122 Z3196 122)⟩,⟨⟨(R u115 Z928 115),Z4048,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1586,Z2371,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3410,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u115 Z939 115),Z4054,(R u115 Z939 115),(R u115 Z939 115)⟩,(R Z1611 u64 64),Z2382⟩,⟨⟨(R u71 Z311 71),Z3661,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z4139,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1829,(R (R (R u115 (R Z2646 u113 113) 115) u119 119) u123 123)⟩,⟨⟨Z557,Z3883,Z557,Z557⟩,Z1386,(R u71 Z1991 71),Z2809⟩,⟨⟨(R u71 Z720 71),Z3981,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1499,(R u107 Z2252 107),(R u59 Z3228 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3498,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z988,Z4073,Z988,Z988⟩,(R u1 Z1653 1),Z2416⟩,⟨⟨(R u1 Z379 1),Z3737,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1178,Z4162,Z1178,Z1178⟩,Z1869,(R u115 Z2682 115)⟩,⟨⟨Z590,Z3922,Z590,Z590⟩,Z1407,Z2037,(R Z2885 u64 64)⟩,⟨⟨Z758,Z3999,Z758,Z758⟩,Z1525,Z2276,Z3297⟩⟩,⟨⟨⟨Z164,Z3563,Z164,Z164⟩,⟨Z1034,Z4091,Z1034,Z1034⟩,Z1710,(R Z2458 u64 64)⟩,⟨⟨Z443,Z3801,Z443,Z443⟩,Z1269,(R Z1903 u69 69),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3944,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1425,(R (R Z2141 u41 41) u58 58),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u65 Z821 65),Z4017,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1546,Z2329,Z3317⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3613,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z4111,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u115 (R u107 Z1780 107) 115),Z2485⟩,⟨⟨Z503,Z3860,Z503,Z503⟩,Z1365,(R u70 Z1946 70),Z2768⟩,⟨⟨(R u70 Z670 70),Z3963,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1480 u89 89) u125 125),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3095⟩,⟨⟨Z892,Z4035,Z892,Z892⟩,Z1572,Z2358,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4059,Z952,Z952⟩,Z1620,Z2390⟩,⟨⟨Z315,Z3677,Z315,Z315⟩,⟨(R u7 Z1127 7),Z4144,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1838,Z2660⟩,⟨⟨Z569,Z3902,Z569,Z569⟩,Z1390,(R u71 Z2002 71),Z2820⟩,⟨⟨(R u71 Z727 71),Z3985,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,(R u107 Z2256 107),Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3509,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,Z4077,Z999,Z999⟩,(R u65 Z1679 65),(R u107 Z2421 107)⟩,⟨⟨(R u65 Z405 65),Z3758,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1187,Z4166,Z1187,Z1187⟩,Z1879,Z2692⟩,⟨⟨(R Z602 u5 5),Z3929,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1411,Z2049,Z2902⟩,⟨⟨Z772,Z4005,Z772,Z772⟩,Z1533,(R Z2300 u61 61),Z3302⟩⟩,⟨⟨⟨Z190,Z3569,Z190,Z190⟩,⟨Z1041,Z4097,Z1041,Z1041⟩,Z1724,Z2463⟩,⟨⟨Z451,Z3817,Z451,Z451⟩,(R (R Z1293 u25 25) u58 58),(R u6 Z1918 6),Z2753⟩,⟨⟨(R u6 Z641 6),Z3948,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1431,(R u122 Z2155 122),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z845,Z4021,Z845,Z845⟩,Z1559,Z2335,Z3321⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3619,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),(R Z4116 u114 114),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u115 (R u107 Z1789 107) 115),Z2557⟩,⟨⟨(R u107 Z510 107),Z3864,(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1373 u123 123),Z1952,Z2781⟩,⟨⟨(R u70 Z677 70),Z3969,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1484,Z2234,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z897 u114 114),Z4040,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1578,Z2362,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z974,Z4063,Z974,Z974⟩,Z1635,(R Z2407 u43 43)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3707,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1148 71),(R Z4149 u114 114),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1847,Z2664⟩,⟨⟨Z576,Z3908,Z576,Z576⟩,Z1394,Z2019,Z2859⟩,⟨⟨Z735,Z3989,Z735,Z735⟩,Z1513,Z2260,(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3517,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,Z4082,Z1003,Z1003⟩,Z1695,(R u107 Z2427 107)⟩,⟨⟨Z425,Z3762,Z425,Z425⟩,Z1196,Z1884,Z2703⟩,⟨⟨Z612,Z3933,Z612,Z612⟩,Z1416,Z2060,(R Z2907 u119 119)⟩,⟨⟨Z784,Z4009,Z784,Z784⟩,Z1537,Z2306,Z3307⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3589,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z4101,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1744 u114 114),Z2470⟩,⟨⟨Z468,Z3826,Z468,Z468⟩,(R u122 Z1313 122),(R u6 Z1924 6),Z2759⟩,⟨⟨(R u6 Z650 6),Z3953,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1453 u25 25) u61 61),(R u122 Z2163 122),(R u59 Z3062 59)⟩,⟨⟨Z856,Z4027,Z856,Z856⟩,Z1563,Z2342,Z3328⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3635,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1099 70),Z4121,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1812,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u107 Z519 107),Z3874,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1377,(R u7 Z1967 7),Z2788⟩,⟨⟨(R u7 Z691 7),Z3973,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,Z2238,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z923 u51 51),Z4045,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1583,Z2367,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3470,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z978,Z4068,Z978,Z978⟩,Z1639,Z2412⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3713,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1163,Z4158,Z1163,Z1163⟩,Z1851,(R u115 Z2678 115)⟩,⟨⟨Z580,Z3914,Z580,Z580⟩,Z1403,Z2028,(R Z2880 u64 64)⟩,⟨⟨Z749,Z3993,Z749,Z749⟩,Z1518,Z2267,Z3293⟩⟩,⟨⟨⟨Z141,Z3531,Z141,Z141⟩,⟨Z1022,Z4087,Z1022,Z1022⟩,Z1701,Z2446⟩,⟨⟨Z433,Z3778,Z433,Z433⟩,Z1207,Z1892,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,Z1420,Z2132,Z2911⟩,⟨⟨Z792,Z4013,Z792,Z792⟩,Z1541,(R (R Z2325 u105 105) u125 125),Z3311⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3602,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1063 6),(R Z4106 u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1772 u43 43) u51 51),Z2479⟩,⟨⟨Z473,Z3830,Z473,Z473⟩,(R Z1343 u25 25),(R u70 Z1938 70),Z2764⟩,⟨⟨(R u70 Z661 70),Z3957,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2205 107),(R u122 Z3091 122)⟩,⟨⟨Z866,Z4031,Z866,Z866⟩,Z1567,Z2348,Z3337⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3653,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,Z1823,(R (R (R u115 (R Z2641 u113 113) 115) u119 119) u123 123)⟩,⟨⟨Z550,Z3878,Z550,Z550⟩,Z1381,(R u7 Z1977 7),(R Z2801 u114 114)⟩,⟨⟨(R u7 Z704 7),Z3977,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1493,Z2242,(R u122 Z3197 122)⟩,⟨⟨Z929,Z4049,Z929,Z929⟩,Z1587,Z2377,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u115 Z942 115),Z4055,(R u115 Z942 115),(R u115 Z942 115)⟩,(R Z1612 u64 64),Z2384⟩,⟨⟨(R u71 Z312 71),Z3663,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),(R Z4140 u114 114),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1832,Z2647⟩,⟨⟨Z560,Z3898,Z560,Z560⟩,Z1387,(R u71 Z1993 71),Z2810⟩,⟨⟨(R u71 Z721 71),Z3982,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1500,(R u107 Z2253 107),(R u59 Z3229 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3500,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z992,Z4074,Z992,Z992⟩,(R (R Z1661 u41 41) u49 49),Z2418⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3746,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1181,Z4163,Z1181,Z1181⟩,(R Z1874 u5 5),(R u115 Z2683 115)⟩,⟨⟨Z596,Z3924,Z596,Z596⟩,Z1408,Z2042,Z2896⟩,⟨⟨Z760,Z4000,Z760,Z760⟩,Z1526,Z2278,Z3298⟩⟩,⟨⟨⟨Z187,Z3564,Z187,Z187⟩,⟨Z1035,Z4093,Z1035,Z1035⟩,Z1718,(R Z2459 u64 64)⟩,⟨⟨Z446,Z3803,Z446,Z446⟩,Z1280,Z1905,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z630 u69 69),Z3945,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1427,(R (R Z2142 u41 41) u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u65 Z824 65),Z4018,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1547,Z2330,Z3318⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3615,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1079,Z4112,Z1079,Z1079⟩,(R u107 Z1783 107),Z2486⟩,⟨⟨(R u107 Z504 107),Z3861,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1947 70),Z2770⟩,⟨⟨(R u70 Z673 70),Z3964,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R (R u107 Z2221 107) u123 123),(R Z3103 u123 123)⟩,⟨⟨(R Z894 u114 114),Z4036,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1573,Z2359,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z963,Z4060,Z963,Z963⟩,Z1626,Z2392⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3688,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z4145,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1839,Z2661⟩,⟨⟨Z572,Z3904,Z572,Z572⟩,Z1391,(R Z2005 u119 119),Z2821⟩,⟨⟨(R u71 Z729 71),Z3986,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,(R u107 Z2257 107),(R (R (R Z3258 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3510,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,Z4078,Z1000,Z1000⟩,(R (R Z1687 u105 105) u113 113),Z2422⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3759,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1191,Z4167,Z1191,Z1191⟩,Z1880,Z2693⟩,⟨⟨Z607,Z3930,Z607,Z607⟩,Z1413,Z2051,Z2903⟩,⟨⟨Z775,Z4006,Z775,Z775⟩,Z1534,(R (R Z2301 u41 41) u61 61),Z3304⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3570,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1043,Z4098,Z1043,Z1043⟩,Z1730,Z2464⟩,⟨⟨Z457,Z3818,Z457,Z457⟩,(R (R Z1294 u25 25) u58 58),(R u6 Z1920 6),Z2754⟩,⟨⟨(R u6 Z644 6),Z3949,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1449 u25 25),(R u122 Z2157 122),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z847,Z4023,Z847,Z847⟩,Z1560,Z2336,Z3323⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3620,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z4118,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,Z2560⟩,⟨⟨Z512,Z3866,Z512,Z512⟩,(R (R Z1374 u89 89) u123 123),Z1958,Z2782⟩,⟨⟨(R u70 Z679 70),Z3970,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1485,Z2235,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z898,(R Z4041 u114 114),Z898,Z898⟩,Z1579,Z2363,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z975,Z4064,Z975,Z975⟩,Z1636,(R u107 Z2409 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3708,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1150 71),(R Z4150 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1848,Z2665⟩,⟨⟨Z577,Z3909,Z577,Z577⟩,Z1395,Z2022,Z2862⟩,⟨⟨Z739,Z3990,Z739,Z739⟩,Z1514,Z2262,(R (R (R Z3263 u119 119) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,(R Z4083 u114 114),Z1004,Z1004⟩,Z1696,Z2435⟩,⟨⟨Z427,Z3763,Z427,Z427⟩,Z1198,Z1886,Z2704⟩,⟨⟨Z613,Z3934,Z613,Z613⟩,Z1417,Z2061,(R Z2908 u119 119)⟩,⟨⟨Z786,Z4010,Z786,Z786⟩,Z1538,Z2311,Z3308⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3591,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),Z4102,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1745 u114 114),Z2472⟩,⟨⟨Z469,Z3827,Z469,Z469⟩,(R Z1316 u89 89),(R u6 Z1925 6),Z2760⟩,⟨⟨(R u6 Z651 6),Z3954,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1454 u25 25) u61 61),(R Z2165 u105 105),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z858,Z4028,Z858,Z858⟩,Z1564,Z2343,Z3331⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3644,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),Z4122,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1818,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z521,Z3875,Z521,Z521⟩,Z1378,(R u7 Z1968 7),Z2793⟩,⟨⟨(R u7 Z697 7),Z3974,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1490,Z2239,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z924 u51 51),Z4046,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1584,Z2368,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3472,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z982,Z4069,Z982,Z982⟩,Z1640,(R u107 Z2413 107)⟩,⟨⟨Z368,Z3715,Z368,Z368⟩,⟨Z1170,Z4159,Z1170,Z1170⟩,Z1852,(R u115 Z2679 115)⟩,⟨⟨Z584,Z3916,Z584,Z584⟩,Z1404,Z2033,(R Z2881 u64 64)⟩,⟨⟨Z751,Z3994,Z751,Z751⟩,Z1519,Z2268,Z3294⟩⟩,⟨⟨⟨Z161,Z3545,Z161,Z161⟩,⟨(R Z1025 u5 5),Z4088,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1704,Z2450⟩,⟨⟨Z434,Z3780,Z434,Z434⟩,Z1210,Z1895,(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z622,Z3940,Z622,Z622⟩,Z1421,Z2135,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u1 Z795 1),Z4014,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,(R Z2326 u125 125),Z3313⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3609,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1067 6),Z4108,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u115 Z1775 115),Z2482⟩,⟨⟨Z474,Z3854,Z474,Z474⟩,Z1353,(R u70 Z1940 70),Z2765⟩,⟨⟨(R u70 Z664 70),Z3958,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1477 u89 89) u125 125),(R u107 Z2214 107),(R u122 Z3092 122)⟩,⟨⟨Z868,Z4032,Z868,Z868⟩,Z1569,Z2351,Z3339⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3654,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z4136,Z1110,Z1110⟩,Z1824,(R (R (R u115 (R Z2642 u113 113) 115) u119 119) u123 123)⟩,⟨⟨Z551,Z3879,Z551,Z551⟩,Z1382,(R u7 Z1978 7),(R Z2804 u114 114)⟩,⟨⟨(R u7 Z706 7),Z3978,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1494,Z2243,Z3198⟩,⟨⟨(R u115 Z931 115),Z4050,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1608,Z2379,Z3390⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
