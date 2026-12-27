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
private def s2475908 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3473717) (lf 548899) (lf 548899)) (node (lf 89464347826477860678565896) (lf 138550948364346) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 46734412161093) (lf 122610245099727)) (node (node (lf 1695903) (lf 3408241) (lf 1695903) (lf 1695903)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (lf 5436448843) (lf 136904835670185)) (node (node (lf 84628054252200188107194376) (lf 12482723847) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115288719513) (lf 14832804037) (lf 2039989)) (node (node (lf 10671579287) (lf 105563317338136) (lf 10671579287) (lf 10671579287)) (lf 9298023808193998979228) (lf 1558297154224209946) (lf 3162371))) (node (node (node (lf 565253) (lf 3227973) (lf 565253) (lf 565253)) (node (lf 10994736874783114616866) (lf 123158724870216) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12027628456416746422278) (lf 12986944728738600517664)) (node (node (lf 1234000593027235859) (lf 3391869) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 8855301943827497287824) (lf 15906611405) (lf 59930565189677)) (node (node (lf 1269787) (lf 15704342535) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 53332287348821) (lf 16712016089)) (node (node (lf 87046200935750735069642768) (lf 109962437656616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405487) (lf 53332555767885) (lf 3178765))) (node (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288703013) (lf 119861129461846) (lf 3288703013) (lf 3288703013)) (lf 99135754527523827993837576) (lf 59930430971973)) (node (node (lf 83418980840616371454885892) (lf 12080021509) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 101717107859607) (lf 1827023) (lf 1135039063399170220)) (node (node (lf 981871590655615122) (lf 12214255633) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504365) (lf 53332287234073) (lf 1153060608667254972)) (node (node (lf 93469629776035) (lf 117659824472116) (lf 93469629776035) (lf 93469629776035)) (lf 9371810785588751483038) (lf 123709890928845) (lf 3162391))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 4228243495) (lf 128657893703776) (lf 4228243495) (lf 4228243495)) (lf 1663051) (lf 66527500738633)) (node (node (lf 100615582834835) (lf 15704563818) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 132506252353737) (lf 2089135)) (node (node (lf 12684894365) (lf 819217) (lf 12684894365) (lf 12684894365)) (lf 103916399665325) (lf 136903762026697) (lf 141304358904033)) (node (node (lf 1368103) (lf 12214632502) (lf 1368103) (lf 1368103)) (lf 9445602264933595480224) (lf 69825498701903) (lf 3309861)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 128105521225897) (lf 117660629778496) (lf 128105521225897) (lf 128105521225897)) (lf 97926090784102505085681668) (lf 140202699612319)) (node (node (lf 139273) (lf 3539313) (lf 139273) (lf 139273)) (lf 106114751783085) (lf 5436448837) (lf 199018853261354)) (node (node (lf 119309428007063) (lf 13422362631) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297241) (lf 6376054807) (lf 138555109834932)) (node (node (lf 14966579351) (lf 119856968712216) (lf 14966579351) (lf 14966579351)) (lf 35738356244511) (lf 122060556427466) (lf 3227907))) (node (node (node (lf 1613957) (lf 3424585) (lf 1613957) (lf 1613957)) (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 123710025212113)) (node (node (lf 84672462880915) (lf 3506557) (lf 84672462880915) (lf 84672462880915)) (lf 1387139475112755220) (lf 5436465223) (lf 62129722662989)) (node (node (lf 50031738724379) (lf 16643981319) (lf 50031738724379) (lf 50031738724379)) (lf 1414164371814563866) (lf 53332287348809) (lf 141303956185273)) (node (node (lf 106113677893785) (lf 123156577386536) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372703) (lf 68725987057693) (lf 3293453))) (node (node (node (lf 7379454313395251101828) (lf 3359063) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315234853) (lf 131955757547606) (lf 7315234853) (lf 7315234853)) (lf 110514274869385) (lf 1603338648727093284)) (node (node (lf 117110136316053) (lf 12483338298) (lf 117110136316053) (lf 117110136316053)) (lf 101167352037526) (lf 53331750395977) (lf 16175161519)) (node (node (lf 1946378261) (lf 12885426193) (lf 1946378261) (lf 1946378261)) (lf 68723570860061) (lf 119311441764553) (lf 17249067231)) (node (node (lf 55528894275619) (lf 128654940913716) (lf 55528894275619) (lf 55528894275619)) (lf 35737953509409) (lf 139103322218653) (lf 3424537))) (node (node (node (lf 385041) (lf 3457381) (lf 385041) (lf 385041)) (node (lf 1450159) (lf 139653010145376) (lf 1450159) (lf 1450159)) (lf 12175256455500821782594) (lf 66528037642281)) (node (node (lf 100615985488019) (lf 16912523388) (lf 100615985488019) (lf 100615985488019)) (lf 31339638497305) (lf 8855446076609906933904) (lf 1657386792527921200)) (node (node (lf 14832607389) (lf 16107044881) (lf 14832607389) (lf 14832607389)) (lf 139100906021021) (lf 136904298930329) (lf 141304224686305)) (node (node (lf 100617059377319) (lf 138550679928886) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 69825364451407) (lf 3457321)))) (node (node (node (node (lf 1335443) (lf 3309887) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 117111747322053) (lf 9371954918370892693662)) (node (node (lf 1187977) (lf 3424633) (lf 1187977) (lf 1187977)) (lf 132504104607919) (lf 7315628109) (lf 15772246187)) (node (node (lf 101715631349897) (lf 14362001415) (lf 101715631349897) (lf 101715631349897)) (lf 136901614280873) (lf 119311441649815) (lf 1040471)) (node (node (lf 35736342749209) (lf 131951596797976) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956087) (lf 122060489179290) (lf 3416479))) (node (node (node (lf 581639) (lf 3195211) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 119860995244116) (lf 837765199746654370) (lf 837765199746654370)) (lf 13893165251) (lf 141302345474265)) (node (node (lf 29139004465171) (lf 3441023) (lf 29139004465171) (lf 29139004465171)) (lf 12416622757) (lf 14027448519) (lf 68726792429645)) (node (node (lf 120407194837147) (lf 17046683655) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637210) (lf 66526426882073) (lf 208915598770236)) (node (node (lf 8264866511433774596240) (lf 136350717116456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309487) (lf 123709890977997) (lf 3260687))) (node (node (node (lf 9887797121271134814212) (lf 3391835) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11879686309) (lf 123159932829786) (lf 11879686309) (lf 11879686309)) (lf 128107668906181) (lf 1908903)) (node (node (lf 7822230220957683957892) (lf 14362001413) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953558581) (lf 101553310987325458780586000) (lf 17114734799)) (node (node (lf 6241361941) (lf 14227767313) (lf 6241361941) (lf 6241361941)) (lf 68723839311917) (lf 136904298930391) (lf 140754602934462)) (node (node (lf 55528894341157) (lf 139650057355316) (lf 55528894341157) (lf 55528894341157)) (lf 11806208975238511067168) (lf 9298167940976408625308) (lf 3162395))) (node (node (node (lf 9961593105864873607174) (lf 3391851) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12819226791) (lf 16912449636) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 16175145161)) (node (node (lf 6715326495144419672198) (lf 10200743943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524816023593) (lf 1531274456747122756) (lf 13577312604388730732592)) (node (node (lf 2080595991) (lf 16912449553) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 9150562459341049888920) (lf 141303956250817)) (node (node (lf 12282290339) (lf 116560715481146) (lf 12282290339) (lf 12282290339)) (lf 13624729795) (lf 123710025195727) (lf 3195179)))) (node (node (node (node (lf 1089541) (lf 3440961) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 139650862661696) (lf 58827831877675) (lf 58827831877675)) (lf 954875284410613892) (lf 53332690018337)) (node (node (lf 1204243) (lf 3539321) (lf 1204243) (lf 1204243)) (lf 132504104607913) (lf 14027432133) (lf 68727060930667)) (node (node (lf 7969822190145161576596) (lf 15033171975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614182553) (lf 118761685827734) (lf 1693419987324829752)) (node (node (lf 53328528777241) (lf 98967321215016) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705583) (lf 53332555816989) (lf 3547567))) (node (node (node (lf 1630343) (lf 3211601) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 46731190542357) (lf 1089553) (lf 46731190542357) (lf 46731190542357)) (lf 4228325431) (lf 14966972619) (lf 139104396091565)) (node (node (lf 120407194820755) (lf 11274616849) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 66526426865737) (lf 17249050845)) (node (node (lf 2885984291) (lf 102266661453876) (lf 2885984291) (lf 2885984291)) (lf 140200551866527) (lf 139103053766869) (lf 3424531))) (node (node (node (lf 1286277) (lf 3375457) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 136354072559706) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560226109437932765320) (lf 1908841)) (node (node (lf 47830836387863) (lf 15033475168) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558569) (lf 132505178595529) (lf 1925295)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 106115557187765) (lf 136903762043033) (lf 141304359002305)) (node (node (lf 774711505958748292) (lf 116560447045686) (lf 774711505958748292) (lf 774711505958748292)) (lf 106115557105825) (lf 69825498701915) (lf 3408159))) (node (node (node (lf 1302663) (lf 3539307) (lf 1302663) (lf 1302663)) (node (lf 62125695688745) (lf 138554169589866) (lf 62125695688745) (lf 62125695688745)) (lf 129207314768067) (lf 15638012073)) (node (node (lf 18143619768341) (lf 12080021511) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974313) (lf 12544200349672429617172) (lf 141303419314353)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 9298023808194401697964) (lf 52233044189211) (lf 9482770506747171700928)) (node (node (lf 26940786663461) (lf 12483067962) (lf 26940786663461) (lf 26940786663461)) (lf 55530236715075) (lf 140202833862871) (lf 3309873))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506485) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (lf 55530505183301) (lf 140202699612375)) (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 138555109113976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5167996997) (lf 1117024664621220008)) (node (node (lf 101715094462613) (lf 12483354682) (lf 101715094462613) (lf 101715094462613)) (lf 136902151184567) (lf 14295802005) (lf 2072789)) (node (node (lf 12819095707) (lf 109961363914776) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 122610379350219) (lf 3187075))) (node (node (node (lf 1122437) (lf 3211591) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 13422592072) (lf 102816082665643) (lf 102816082665643)) (lf 12027664485213765386246) (lf 12986944728738600452128)) (node (node (lf 10134659219) (lf 3416479) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 50029859676187) (lf 15704580202) (lf 50029859676187) (lf 50029859676187)) (lf 1414164371881812010) (lf 48934106603593) (lf 16712016057)) (node (node (lf 106113677910169) (lf 116559507521576) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405471) (lf 68725987057749) (lf 3195149))) (node (node (node (lf 110512261243017) (lf 3473749) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094042157) (lf 123159664394326) (lf 4094042157) (lf 4094042157)) (lf 99135754527527676485877768) (lf 59930162274341)) (node (node (lf 99516071190675) (lf 12080685108) (lf 99516071190675) (lf 99516071190675)) (lf 105015642742935) (lf 1712209) (lf 1974507)) (node (node (lf 981886983952629915) (lf 12215001142) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504349) (lf 66526963769369) (lf 2089087)) (node (node (lf 1351717) (lf 119858847760436) (lf 1351717) (lf 1351717)) (lf 9371810785588483047582) (lf 139103322218709) (lf 3211543))) (node (node (node (lf 1679533) (lf 3375461) (lf 1679533) (lf 1679533)) (node (lf 11879702699) (lf 131956428636256) (lf 11879702699) (lf 11879702699)) (lf 58829979623499) (lf 66527500738601)) (node (node (lf 100615985504407) (lf 16107217008) (lf 100615985504407) (lf 100615985504407)) (lf 35737953542185) (lf 8265082710607389065360) (lf 1144046262452601006)) (node (node (lf 14832378013) (lf 1187940) (lf 14832378013) (lf 14832378013)) (lf 103916399665309) (lf 136903762026649) (lf 141304358904001)) (node (node (lf 30239724216359) (lf 128655075131446) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933327044768) (lf 69825498701855) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 119859653066816) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681115943859833552900) (lf 140202699579599)) (node (node (lf 270353) (lf 3252619) (lf 270353) (lf 270353)) (lf 132503030849709) (lf 6241787981) (lf 1630362445917274154)) (node (node (lf 88520954912905) (lf 13422878792) (lf 88520954912905) (lf 88520954912905)) (lf 106115288703129) (lf 12617996333166656798742) (lf 1040505)) (node (node (lf 14966841503) (lf 123155503644696) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 122060556427418) (lf 3293443))) (node (node (node (lf 73735) (lf 3457353) (lf 73735) (lf 73735)) (node (lf 129204361715875) (lf 138551887888456) (lf 129204361715875) (lf 129204361715875)) (lf 13893181639) (lf 123710025179345)) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (lf 1387141674136010772) (lf 6376005711) (lf 62129722662957)) (node (node (lf 50031738740763) (lf 16644104312) (lf 50031738740763) (lf 50031738740763)) (lf 105016045559963) (lf 66526963769431) (lf 1153058409375531192)) (node (node (lf 123708011454621) (lf 11275108392) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117047) (lf 68725718556749) (lf 3326221))) (node (node (node (lf 237585) (lf 3424599) (lf 237585) (lf 237585)) (node (lf 11879686315) (lf 136353804124246) (lf 11879686315) (lf 11879686315)) (lf 114912455614601) (lf 1603340847750348836)) (node (node (lf 6641530511650192507012) (lf 12885991488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552431766) (lf 62127843418185) (lf 2089201)) (node (node (lf 4093878299) (lf 12886089792) (lf 4093878299) (lf 4093878299)) (lf 35738221977645) (lf 136903762043093) (lf 17249067199)) (node (node (lf 29140078370853) (lf 131953475846196) (lf 29140078370853) (lf 29140078370853)) (lf 96716463925156082222497824) (lf 8265136760400524181660) (lf 3473689))) (node (node (node (lf 647185) (lf 3506533) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 15704342628) (lf 11745452199) (lf 11745452199)) (lf 12175328513094859710530) (lf 62129453998121)) (node (node (lf 118208171532435) (lf 17046683653) (lf 118208171532435) (lf 118208171532435)) (lf 66524279119913) (lf 1744981) (lf 13577312604388730732592)) (node (node (lf 1302559) (lf 16107315312) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 136903761928345) (lf 141304224686273)) (node (node (lf 11745435815) (lf 139650191573046) (lf 11745435815) (lf 11745435815)) (lf 5033730115) (lf 69825364451359) (lf 3506473)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 131954281152576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7822338331541218279556) (lf 9371950412022486253726)) (node (node (lf 1319057) (lf 3449251) (lf 1319057) (lf 1319057)) (lf 106114751766697) (lf 14027432139) (lf 129758144315562)) (node (node (lf 119307817394313) (lf 14362402902) (lf 119307817394313) (lf 119307817394313)) (lf 106115288604825) (lf 122609976533143) (lf 1040439)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956079) (lf 1810525) (lf 3449251))) (node (node (node (lf 1122439) (lf 3342667) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438178) (lf 123159530176596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14430036163) (lf 123709622460577)) (node (node (lf 46731190509587) (lf 1089543) (lf 46731190509587) (lf 46731190509587)) (lf 12685058213) (lf 14966989007) (lf 68726792429613)) (node (node (lf 102814874558611) (lf 17046757502) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 53332287332425) (lf 208915598639164)) (node (node (lf 8265006124671624773776) (lf 138549740404776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309471) (lf 139103322218715) (lf 3293455))) (node (node (node (lf 1286289) (lf 3440987) (lf 1286289) (lf 1286289)) (node (lf 12685025453) (lf 14630551642) (lf 12685025453) (lf 12685025453)) (lf 128107132035209) (lf 15637995687)) (node (node (lf 7822230220957885309060) (lf 14362386518) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339772813353) (lf 101553901350691461298487312) (lf 17114734767)) (node (node (lf 6241624093) (lf 14228267092) (lf 6241624093) (lf 6241624093)) (lf 68723839311901) (lf 123709622509721) (lf 141304359002361)) (node (node (lf 88255274378863047984037892) (lf 102266795671606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208974138999439392) (lf 1826911) (lf 3244315))) (node (node (node (lf 1302673) (lf 3441003) (lf 1302673) (lf 1302673)) (node (lf 1433767) (lf 17046683748) (lf 1433767) (lf 1433767)) (lf 129207314784459) (lf 16175145129)) (node (node (lf 7895918115861830975622) (lf 10201653272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023577) (lf 1531274456747122708) (lf 17248952553)) (node (node (lf 6375596055) (lf 16912621692) (lf 6375596055) (lf 6375596055)) (lf 139101174472861) (lf 9150593986187708924056) (lf 141303956119745)) (node (node (lf 12282355879) (lf 117660227125306) (lf 12282355879) (lf 12282355879)) (lf 111063963566275) (lf 140202833862875) (lf 3260715)))) (node (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 58827831894059) (lf 116561655005256) (lf 58827831894059) (lf 58827831894059)) (lf 954875284611965060) (lf 53332689952801)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 7084346957107568115856) (lf 14832771277) (lf 62129722712141)) (node (node (lf 7969822186296669536392) (lf 15033491552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 7084382990303170461848) (lf 999917878962077846) (lf 17249018089)) (node (node (lf 53330676293661) (lf 100066832859176) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705567) (lf 51133398294605) (lf 3383707))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703019) (lf 136353669906516) (lf 3288703019) (lf 3288703019)) (lf 44535120437257) (lf 9445746397716005126304)) (node (node (lf 46732801155093) (lf 1187973) (lf 46732801155093) (lf 46732801155093)) (lf 11437260579666835849238) (lf 1695947) (lf 1135039063399416012)) (node (node (lf 120409073901723) (lf 11275477032) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026805) (lf 48933972287513) (lf 17249050813)) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (lf 140200551833775) (lf 121510733455517) (lf 3522835))) (node (node (node (lf 1417349) (lf 3408225) (lf 1417349) (lf 1417349)) (node (lf 1433647) (lf 138553095848026) (lf 1433647) (lf 1433647)) (lf 8560262138234951729288) (lf 66528037642341)) (node (node (lf 30238650327059) (lf 819205) (lf 30238650327059) (lf 30238650327059)) (lf 35737953558553) (lf 132506252353743) (lf 17114685647)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 106115557187757) (lf 123709622493385) (lf 141304358969585)) (node (node (lf 810740302977712260) (lf 117659958689846) (lf 810740302977712260) (lf 810740302977712260)) (lf 7121298999747529801888) (lf 53332690034719) (lf 3178785))) (node (node (node (lf 1433735) (lf 3342701) (lf 1433735) (lf 1433735)) (node (lf 62126769446959) (lf 139653681234026) (lf 62126769446959) (lf 62126769446959)) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 84628054252200188107210772) (lf 12080701492) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107974297) (lf 121510599237829) (lf 9445818463007429755056)) (node (node (lf 10805829783) (lf 98966247473176) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697948) (lf 52232909840411) (lf 9482770506746634698944)) (node (node (lf 89464347826477860678582308) (lf 128655343566906) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734412128323) (lf 123710025162911) (lf 3375413))))) (node (node (node (node (node (lf 1204357) (lf 3522869) (lf 1204357) (lf 1204357)) (node (lf 101716705222821) (lf 109964048269376) (lf 101716705222821) (lf 101716705222821)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 927837191354318982) (lf 3457393) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 91882494582086001678942224) (lf 139654620758136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6241755211) (lf 1925227)) (node (node (lf 119307280507029) (lf 12885426183) (lf 119307280507029) (lf 119307280507029)) (lf 101717107875993) (lf 990910679573102740) (lf 2072757)) (node (node (lf 14966579355) (lf 116558433779736) (lf 14966579355) (lf 14966579355)) (lf 35738356244535) (lf 122610379350171) (lf 3195139))) (node (node (node (lf 1220741) (lf 3227975) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 128656283091016) (lf 102815948431523) (lf 102815948431523)) (lf 12027664488512300269574) (lf 12986944728738332016672)) (node (node (lf 10403094675) (lf 3441021) (lf 10403094675) (lf 10403094675)) (lf 1387141674337476644) (lf 1695823) (lf 68726792478765)) (node (node (lf 32437539397651) (lf 16107044871) (lf 32437539397651) (lf 32437539397651)) (lf 1414164371881811994) (lf 66526426882133) (lf 16711884985)) (node (node (lf 123705863954585) (lf 117659019165736) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117051) (lf 53332555767837) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3490133) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315267629) (lf 14362116182) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485861384) (lf 1603340847951945796)) (node (node (lf 117108257235091) (lf 12214255621) (lf 117108257235091) (lf 117108257235091)) (lf 104465954168998) (lf 53331750412361) (lf 17114734827)) (node (node (lf 1286173) (lf 12482723857) (lf 1286173) (lf 1286173)) (lf 68723570860085) (lf 66526426767385) (lf 8523604031)) (node (node (lf 29139809902627) (lf 123157382692916) (lf 29139809902627) (lf 29139809902627)) (lf 9371806279240076607646) (lf 123709890928797) (lf 3375385))) (node (node (node (lf 918828892453732484) (lf 3391845) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 57731139051561)) (node (node (lf 118208171548823) (lf 16643981317) (lf 118208171548823) (lf 118208171548823)) (lf 35737953542169) (lf 8855378520966094717072) (lf 1974385)) (node (node (lf 12684861589) (lf 15704342545) (lf 12684861589) (lf 12684861589)) (lf 139100906021045) (lf 136904298930377) (lf 141304358772929)) (node (node (lf 10846928735012479320070) (lf 131953610063926) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 9445602263833815416992) (lf 69825364451415) (lf 3375401)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 123158187999296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 401425) (lf 3375481) (lf 401425) (lf 401425)) (lf 106114751783081) (lf 7315529805) (lf 1630362445917274154)) (node (node (lf 101715094446217) (lf 14227767303) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184565) (lf 122610110881991) (lf 991319)) (node (node (lf 8191210140627843104918) (lf 10201366552) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211759) (lf 999920078253801626) (lf 3326211))) (node (node (node (lf 188423) (lf 3490121) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 139651399532616) (lf 129205167055019) (lf 129205167055019)) (lf 14430052551) (lf 123710025113761)) (node (node (lf 29138736029715) (lf 3359103) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608667668) (lf 12322848423588720623686) (lf 68727060930637)) (node (node (lf 50031738707987) (lf 16912449543) (lf 50031738707987) (lf 50031738707987)) (lf 105015911211163) (lf 53332287348761) (lf 2072701)) (node (node (lf 123708011454617) (lf 128654135607336) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117039) (lf 68725718556701) (lf 3162383))) (node (node (node (lf 368657) (lf 3490135) (lf 368657) (lf 368657)) (node (lf 11611234469) (lf 138552827412566) (lf 11611234469) (lf 11611234469)) (lf 119310502125705) (lf 13134568226422339960868)) (node (node (lf 7822122132367603810436) (lf 13422862408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465886920854) (lf 62128917192781) (lf 1974479)) (node (node (lf 6241361947) (lf 13422362641) (lf 6241361947) (lf 6241361947)) (lf 35738221977629) (lf 119311441764505) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 136351522422836) (lf 55528357437477) (lf 55528357437477)) (lf 11806208975238779568176) (lf 9298167940976811278492) (lf 3490073))) (node (node (node (lf 385055) (lf 3539301) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 16107044964) (lf 12819226795) (lf 12819226795)) (lf 12175328519691929477186) (lf 66527500509225)) (node (node (lf 118209782145171) (lf 17046741118) (lf 118209782145171) (lf 118209782145171)) (lf 66524279119897) (lf 48933972254741) (lf 1657386792527724592)) (node (node (lf 2214846491) (lf 16643981329) (lf 2214846491) (lf 2214846491)) (lf 106115557138589) (lf 8265118743802991411352) (lf 141304224555201)) (node (node (lf 12282306727) (lf 105565599039546) (lf 12282306727) (lf 12282306727)) (lf 13356277955) (lf 105785658228184424395685918) (lf 3522857)))) (node (node (node (node (lf 1597603) (lf 3375425) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034107016) (lf 136352327729216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 918844288368394372) (lf 1843297)) (node (node (lf 1450129) (lf 3473785) (lf 1450129) (lf 1450129)) (lf 132503030833321) (lf 13758980293) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 14630469639) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136902151184553) (lf 122060287959238) (lf 712759)) (node (node (lf 53330676293663) (lf 138548666662936) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 53332555817045) (lf 3482023))) (node (node (node (lf 1237127) (lf 3440975) (lf 1237127) (lf 1237127)) (node (lf 1053944579064430763) (lf 14227898452) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14430101703) (lf 9445746397716005191888)) (node (node (lf 46732801122323) (lf 1106053) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163456660) (lf 1712335) (lf 110016382146554406048989228)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 103366643761306) (lf 66526963769429) (lf 1711436585126035516)) (node (node (lf 1335331) (lf 139649252048936) (lf 1335331) (lf 1335331)) (lf 140200551866551) (lf 123709890977949) (lf 3326223))) (node (node (node (lf 1417361) (lf 3277151) (lf 1417361) (lf 1417361)) (node (lf 12684992677) (lf 128657491050586) (lf 12684992677) (lf 12684992677)) (lf 8560262142083443769540) (lf 1630375)) (node (node (lf 1237015) (lf 14630469637) (lf 1237015) (lf 1237015)) (lf 31339772813337) (lf 101553901350691461164236816) (lf 2089195)) (node (node (lf 85837127663781805736280084) (lf 14362001425) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 136903762043081) (lf 141304359002353)) (node (node (lf 95119098552483) (lf 105565330604086) (lf 95119098552483) (lf 95119098552483)) (lf 141300197744829) (lf 53332690034775) (lf 3277083))) (node (node (node (lf 1433745) (lf 3457387) (lf 1433745) (lf 1433745)) (node (lf 1564847) (lf 131957099724906) (lf 1564847) (lf 1564847)) (lf 120410416439491) (lf 16712016073)) (node (node (lf 7896026205551422750854) (lf 11274616839) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 66524279021593) (lf 1531272257522401300) (lf 16175145137)) (node (node (lf 6375858207) (lf 17046683665) (lf 6375858207) (lf 6375858207)) (lf 139100905971885) (lf 1794139) (lf 141303419248833)) (node (node (lf 6715398561535624495238) (lf 119859250413626) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1613893) (lf 123710025195679) (lf 3309867)))) (node (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (node (lf 58827831861283) (lf 117661166649416) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 53332555735073)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 14832738501) (lf 68726792478821)) (node (node (lf 7969822190145161576584) (lf 819207) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9150449853405433594008) (lf 122060220711062) (lf 17249018073)) (node (node (lf 53330676293657) (lf 102265856147496) (lf 53330676293657) (lf 53330676293657)) (lf 96114251527134608588390430) (lf 68725718605909) (lf 3178761))) (node (node (node (lf 79790579942186610048679940) (lf 3375445) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3020251173) (lf 138552693194836) (lf 3020251173) (lf 3020251173)) (lf 57729796874249) (lf 9445746397715736690848)) (node (node (lf 46732801187861) (lf 10201636888) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091751) (lf 14966972615) (lf 1135039063399415980)) (node (node (lf 120409073868947) (lf 12080021521) (lf 120409073868947) (lf 120409073868947)) (lf 35738222026781) (lf 66526426865689) (lf 141304224522429)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 140200551833759) (lf 139103053766861) (lf 3227925))) (node (node (node (lf 1679493) (lf 3440993) (lf 1679493) (lf 1679493)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769480) (lf 62129454227529)) (node (node (lf 84022336846697872777953286) (lf 1089636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524816023607) (lf 123709085556937) (lf 17114685615)) (node (node (lf 14832345243) (lf 15033171985) (lf 14832345243) (lf 14832345243)) (lf 106115557187741) (lf 136904298930389) (lf 141304358969569)) (node (node (lf 810742502000967812) (lf 119858981978166) (lf 810742502000967812) (lf 810742502000967812)) (lf 9445602264933595545776) (lf 53332690001999) (lf 3211553))) (node (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (node (lf 35737416605737) (lf 136355548954736) (lf 35737416605737) (lf 35737416605737)) (lf 1053962173398221003) (lf 136905372803241)) (node (node (lf 84628054252196339615170568) (lf 12214255623) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297269) (lf 14832836821) (lf 2072825)) (node (node (lf 12819112095) (lf 100065759117336) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401632412) (lf 1558297154291458122) (lf 9482770504547611443392)) (node (node (lf 89464347826474012186542088) (lf 131953878499386) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55530505150531) (lf 140202833862863) (lf 3391797))))) (node (node (node (node (node (lf 1335429) (lf 3408183) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 116561118134336) (lf 128105521160357) (lf 128105521160357)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491191824) (lf 139654889193596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 7315497035) (lf 199018853261386)) (node (node (lf 119307817394327) (lf 12886007872) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297257) (lf 1761367) (lf 1745077)) (node (node (lf 12819095703) (lf 117657945423896) (lf 12819095703) (lf 12819095703)) (lf 35738356244527) (lf 122610245001371) (lf 3219847))) (node (node (node (lf 1351813) (lf 3408201) (lf 1351813) (lf 1351813)) (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 13490512067) (lf 12986944727638820388896)) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476628) (lf 5436465227) (lf 68727060930661)) (node (node (lf 50029725442067) (lf 16107233392) (lf 50029725442067) (lf 50029725442067)) (lf 1414163272302936090) (lf 48934106603545) (lf 141303956185305)) (node (node (lf 123708011454623) (lf 119858042454056) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372719) (lf 68725987057741) (lf 3260685))) (node (node (node (lf 7379382255801213173892) (lf 3539285) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094009381) (lf 128657222615126) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 1603340847951945764)) (node (node (lf 117110136283283) (lf 12214902838) (lf 117110136283283) (lf 117110136283283)) (lf 104465954168982) (lf 62128917192783) (lf 16175161551)) (node (node (lf 2214830107) (lf 12483436602) (lf 2214830107) (lf 2214830107)) (lf 68723570860077) (lf 123709622509781) (lf 210015244501054)) (node (node (lf 55528088969251) (lf 12080414772) (lf 55528088969251) (lf 55528088969251)) (lf 1581121) (lf 139103322218701) (lf 3408153))) (node (node (node (lf 253969) (lf 3424613) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 138553498501216) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 66528037642313)) (node (node (lf 118209782161559) (lf 16644087928) (lf 118209782161559) (lf 118209782161559)) (lf 66524816023605) (lf 8855446076609906966672) (lf 1657386792527921232)) (node (node (lf 14832345237) (lf 15704662122) (lf 14832345237) (lf 14832345237)) (lf 139100906021037) (lf 123709622395033) (lf 141304224751841)) (node (node (lf 11342766243) (lf 136351656640566) (lf 11342766243) (lf 11342766243)) (lf 1597507) (lf 52232909938719) (lf 3408169)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 12885721152) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 117111478853827) (lf 8265145767599913156766)) (node (node (lf 663569) (lf 3408249) (lf 663569) (lf 663569)) (lf 132503030849705) (lf 6241755205) (lf 199018785882154)) (node (node (lf 119309428007061) (lf 14228185172) (lf 119309428007061) (lf 119309428007061)) (lf 101716973658265) (lf 122610110881943) (lf 991287)) (node (node (lf 1318945) (lf 128653061865496) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 120960977551514) (lf 3350935))) (node (node (node (lf 319495) (lf 3162443) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 117661971955796) (lf 129205167022243) (lf 129205167022243)) (lf 118211393151171) (lf 123709890961617)) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (lf 12685090997) (lf 14027448523) (lf 68727060930605)) (node (node (lf 10404368998033204142098) (lf 16912539772) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104466222637226) (lf 66526426882121) (lf 208915598770268)) (node (node (lf 7084274890716363292816) (lf 131952670539816) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117023) (lf 123709890978005) (lf 3211535))) (node (node (node (lf 630801) (lf 3359067) (lf 630801) (lf 630801)) (node (lf 12684992683) (lf 139652339056726) (lf 12684992683) (lf 12684992683)) (lf 128107132035269) (lf 1908935)) (node (node (lf 7822230218758660702340) (lf 14228168788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1515577) (lf 62128917192777) (lf 1974447)) (node (node (lf 2214830101) (lf 13422960712) (lf 2214830101) (lf 2214830101)) (lf 68723839311925) (lf 123709622509769) (lf 17114587327)) (node (node (lf 55528894308389) (lf 138550545711156) (lf 55528894308389) (lf 55528894308389)) (lf 11806208975238779568160) (lf 9298154428528259072156) (lf 3522841))) (node (node (node (lf 647199) (lf 3359083) (lf 647199) (lf 647199)) (node (lf 1433771) (lf 16643981412) (lf 1433771) (lf 1433771)) (lf 120410416455883) (lf 16712081641)) (node (node (lf 118209782210711) (lf 1187975) (lf 118209782210711) (lf 118209782210711)) (lf 35737953443865) (lf 51132995510293) (lf 1657386792259289136)) (node (node (lf 2214846487) (lf 16644186232) (lf 2214846487) (lf 2214846487)) (lf 139101174472885) (lf 9150593986187843240088) (lf 141303956250849)) (node (node (lf 11745419427) (lf 109963645616186) (lf 11745419427) (lf 11745419427)) (lf 13624713411) (lf 123710025195735) (lf 3162411)))) (node (node (node (node (lf 873787397950718084) (lf 3408193) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (lf 954873085387358340) (lf 53332690051153)) (node (node (lf 1712273) (lf 3506553) (lf 1712273) (lf 1712273)) (lf 132504104607917) (lf 14832738507) (lf 62129722712165)) (node (node (lf 7969714099905612644488) (lf 14630838362) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184537) (lf 122060287959190) (lf 2039929)) (node (node (lf 35736342732825) (lf 139648178307096) (lf 35736342732825) (lf 35736342732825)) (lf 69823216705591) (lf 68725987057755) (lf 3514795))) (node (node (node (lf 1368199) (lf 3539279) (lf 1368199) (lf 1368199)) (node (lf 1053944579064422562) (lf 128657088397396) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7896134315035445444742) (lf 8302034753247350751392)) (node (node (lf 29139004497941) (lf 1187845) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 13893198023) (lf 110016824881924623227781164)) (node (node (lf 102815008776339) (lf 10201735192) (lf 102815008776339) (lf 102815008776339)) (lf 104466155389082) (lf 53332287332377) (lf 1711436585126035516)) (node (node (lf 2617548835) (lf 100067638165556) (lf 2617548835) (lf 2617548835)) (lf 140200551866543) (lf 121510733455565) (lf 3391763))) (node (node (node (lf 1679505) (lf 3318163) (lf 1679505) (lf 1679505)) (node (lf 15906218149) (lf 131956025983066) (lf 15906218149) (lf 15906218149)) (lf 7969930299079227113608) (lf 15570878630)) (node (node (lf 47830433718291) (lf 14630821978) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136309) (lf 123709085573321) (lf 1925327)) (node (node (lf 10805813403) (lf 14362484822) (lf 10805813403) (lf 10805813403)) (lf 68723570810909) (lf 119311441666201) (lf 141304359002337)) (node (node (lf 99517145063587) (lf 109963377180726) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728441) (lf 53332690034767) (lf 3490077))) (node (node (node (lf 1695889) (lf 3506539) (lf 1695889) (lf 1695889)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 129207314800843) (lf 16712016041)) (node (node (lf 1253401) (lf 11275395112) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 1531274456545656852) (lf 17248952497)) (node (node (lf 86441664369572614550798358) (lf 17046839422) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100905971869) (lf 52233044189259) (lf 9482770506747171700960)) (node (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (lf 46734143692867) (lf 123710025162959) (lf 3211569)))) (node (node (node (node (lf 303109) (lf 3178821) (lf 303109) (lf 303109)) (node (lf 10994520702001000833058) (lf 119860189937736) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 47834058006599) (lf 12986944728738600517712)) (node (node (lf 1812127763) (lf 3375485) (lf 1812127763) (lf 1812127763)) (lf 8855301943827497320592) (lf 15906480325) (lf 59930565189709)) (node (node (lf 7969822190145161560200) (lf 1106020) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405299277976) (lf 1777753) (lf 17249018041)) (node (node (lf 87045020344130017658339344) (lf 105564391079976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405495) (lf 51133398294557) (lf 3211529))) (node (node (node (lf 79791760533807327459983364) (lf 3391829) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234859) (lf 139652204838996) (lf 7315234859) (lf 7315234859)) (lf 99135754527527676485877828) (lf 9445746396616225063072)) (node (node (lf 83418980732527781374738436) (lf 11275378728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015777091735) (lf 1695943) (lf 1135037413930401964)) (node (node (lf 837756402579759250) (lf 12080783412) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 66526963769417) (lf 16980353213)) (node (node (lf 11476983971) (lf 116560312827956) (lf 11476983971) (lf 11476983971)) (lf 7084410014100092207262) (lf 139103053766813) (lf 3277077))) (node (node (node (lf 1417373) (lf 3490145) (lf 1417373) (lf 1417373)) (node (lf 3288719399) (lf 15033204832) (lf 3288719399) (lf 3288719399)) (lf 8560262142083443753096) (lf 62129454227497)) (node (node (lf 84023517546408279781031942) (lf 15704342533) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524279136297) (lf 132506252353741) (lf 2089167)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 139101174472891) (lf 123709622493337) (lf 141304358969537)) (node (node (lf 810742502202318980) (lf 123157516910646) (lf 810742502202318980) (lf 810742502202318980)) (lf 9445602264933595545760) (lf 69825498701911) (lf 3227941))) (node (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (node (lf 62126769446957) (lf 138554572243056) (lf 62126769446957) (lf 62126769446957)) (lf 1679437) (lf 132506789159081)) (node (node (lf 84628054252200188107210760) (lf 12214919222) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719529) (lf 14564368581) (lf 2040021)) (node (node (lf 14966595743) (lf 102264782405656) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 1558297154291458074) (lf 9482761497348356702400)) (node (node (lf 89464347826477860678582280) (lf 136351925076026) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55531042021443) (lf 140202833862815) (lf 3424565))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ec525852114c9 0x14d42928a429513 0x28bc2958a329517 0x26ea544ca891516) (w 0x2882545c2d705ba 0x2872297c52b0a5e 0x14be2978a430a7e 0x2754546c2f11335)) (q (w 0x2a4617389d4951f 0x195a549c0e70a31 0x1e4c4524a9583ce 0x2a254cc72f152f) (w 0x1c254dc1210156 0x22743d74a9d8f5e 0x2a7e00180710f0a 0x2882550c47507e5))) (q (q (w 0x10b428a4aa3880a 0x2a9e1a78730954b 0xd641984aa98d4e 0x2ab630385889557) (w 0x1443c0889b0f41 0x1a4a558c003155f 0x1e040014ab388f2 0x1e1e3c387a28f03)) (q (w 0x1ebe3d787a380a2 0x19255ac1c30381 0x7445574ab78b7a 0x1e544344aaf8006) (w 0x2aee09e858a9573 0x2af64c580bb1389 0x2afe43288a3111d 0x2b061dc83b70109)))) (q (q (q (w 0x21ba561c2750109 0x2b1e44f8ac5915e 0x2b2634e8aa70d0e 0x195a565c69d0d0d) (w 0x1a22566c1e70cee 0x12fc0424acf8d2e 0x12fc5614ad18dc2 0x20bc44d881e9587)) (q (w 0x2b4e12e821e903f 0xa9256ac4050c91 0x21f43f94ad7868a 0x19d432b47d58faa) (w 0xbf416447f3885a 0xdbe1b783e495b3 0x209256dc5490a31 0x10b432b48259116))) (q (q (w 0x2b7e44a871895bb 0x1104416c7971059 0x10b456d4ae1912e 0x7c00e82a895b7) (w 0x20263cd880895c7 0x1cca572cae31181 0x180c28e4ae78b2e 0x2bae45788ac95d3)) (q (w 0x20fa576cab91001 0x21844014aef9146 0xaa4579c84515e3 0x21a4443884295eb) (w 0x211257bc4f510d3 0xbe416447978f2e 0x228c3fe82a895f3 0xdc61b8806495f7))))) (q (q (q (q (w 0x2bf618a82990425 0x162a402c7991009 0x11e42c84aff8b5e 0x2c0e2a385169603) (w 0x145a582c6050a39 0xb2a583c5470bf2 0xbdc1634b098756 0x2c3645188a09617)) (q (w 0x10cc28e4b0f911e 0x2c4e17f82ca9623 0x2c5630084770b21 0x1cca3cac7950fd1) (w 0xbf416347e9867e 0x2c661b28330962f 0x162a58dc35f0661 0x224c40c4b1d8c06))) (q (q (w 0x226c3e84b1f9122 0x2c863c988908fa3 0x1f32591c42d0a35 0x2c9644b87cd90c2) (w 0x209c593c8a310c9 0x2cae2f785169653 0x205c596c8a30ff9 0x2cc63c9885c965f)) (q (w 0x2be2599c2710109 0xed41984b3583da 0x2ce61cf82c6966f 0x1ffa59dca971081) (w 0xeac5854b3d952e 0x2d0659e8732967f 0x7f43f6c7990fd9 0x4f419b4b439132)))) (q (q (q (w 0x2d1e2168518968b 0x216a5a4c4cf0889 0xc925a5c83f1146 0x1e3c3da4b4d868a) (w 0x199c5a4478f80e2 0x13d23dac0210036 0x21225a4c791107e 0x224c4254849915e)) (q (w 0x2d3e0f682c89097 0xb225a8caef111d 0x221c4154b5383e2 0x2d5642d86209057) (w 0x14625abc6730df5 0xeac3a84b598a9a 0x16fe2df8ab696b7 0x2ade5138665135d))) (q (q (w 0x2d76174803b0201 0x29ca55bcab714d9 0x1bea5afca2d0cca 0x15402b80970d7e) (w 0x257c2a8863c96c3 0x2d8e049809712ae 0x2d96335865d1355 0x2d944d0865f1445)) (q (w 0x127420c4ab7956e 0x15542b28a4296cb 0x297c2a88a4496cf 0x195c36781f496d3) (w 0x2125b5c0150866 0x147436786cd01de 0x104a5b5c43316d6 0xebc5614413893a)))))) (q (q (q (q (q (w 0x10b45144b6d8ea2 0xb125b7ca6f0cba 0xdcc1b84b7185fe 0xdce0f6821286e3) (w 0xce41f24b7385fe 0xdec02f837896eb 0xfbc24a841886f3 0x20be44d882e86f7)) (q (w 0x2ec0e782e90551 0x2de61c5874696ef 0x2ddc5bdcaed0c8d 0x118c5584b7d839e) (w 0x15f4094812d08ce 0x2dfe10c821d0afe 0x19145c0c86909e1 0x253c32e8b83880a))) (q (q (w 0x2d842b2869d12d6 0x1c742e8897312c6 0x2542c986fd0e42 0x13f44a9851f12ce) (w 0x2e1e54c8866970b 0x1a742028b898c8a 0x2e3605d82a69717 0x259c5c5cb8b12c5)) (q (w 0x2e461a78732971f 0x2e125c9c3ab07c5 0x258a5c2c05700a6 0x25aa5c7cb8f0cc2) (w 0x258c5b08b958cb6 0x250a5cbc659012a 0x1c344ab4b999726 0x2e3c4a7854f1737)))) (q (q (q (w 0x254c2e88b8512de 0x15c029859309fa 0x1a743974b8592e6 0x153c5c5894e971f) (w 0x2e6a5c5c70d12ae 0x2e2c2ce895b0bde 0x24c31d896712e6 0x1e025c2cb85012e)) (q (w 0x151c5cd47818f06 0x1e0e5cb8b8512a6 0x2ec5c2caf70c89 0x1a742028b8b8cba) (w 0x258c4a7893712d6 0x15a44a9893f16c2 0x1bfc38087210aca 0x259c04a878312de))) (q (q (w 0x25ba3c1c9730a3e 0x1e0c38e8b618e1a 0x25dc3b2894a972f 0x223c38c870b05e6) (w 0x101432288650f22 0x254c4b1869d0cc2 0x154c2a3894f126e 0x25bc5cb89570a9e)) (q (w 0x147c4b387830e3a 0x1014322478392e6 0x24ea5cec661172f 0x24dc5cfc67905ea) (w 0x255c216855708b2 0x1c64322870d07ea 0x258c28f80970122 0x2e8e38589769743))))) (q (q (q (q (w 0x2e9632d896b0d96 0x219c5ce894f1742 0x22943c88793111e 0x257c2d1872f1142) (w 0x259c4b1869d0f06 0x2ec2794ba192e6 0x147c2b58937174f 0x253c32e8b969753)) (q (w 0x1e4c42088671752 0x1bec4b5872f114a 0x1c04390871d127e 0x1afc34e8ba112de) (w 0x25402b805512c6 0x25cc2d18967012e 0x2dc23c1c78312be 0x2ea61d58ba183da))) (q (q (w 0x252c4a1893b12ee 0xb9c16b82eb0e16 0x7b44a14bab8e32 0x2a644484bad8426) (w 0x253c2a48b9a9533 0x25bc28f8bab0cc2 0x1c1c49f89630dfe 0x2ec61d28ba2975f)) (q (w 0x2ece19782170d11 0xd144a589471762 0x22843988339069e 0x223c3cd879110de) (w 0x24fc34e8baf111a 0x1bfc383896f12c6 0x259c4b9878312a6 0xf843ac8ba28f07)))) (q (q (q (w 0x1bf44b780950126 0x21be38789428f37 0x1c2c4bb888d8756 0x2dcc4374baf92de) (w 0x2eac32c86631276 0x2eba5b9c0950122 0x2b523cdc79b0dfa 0x253c49d8baf839e)) (q (w 0x2ec632c86710ce6 0x24ea3cdc79b0f05 0x2ec0e789370626 0xf8c16782a7054a) (w 0x25404987fd111a 0x1ff65b9888f0f22 0x2e8a3d0c7a100a1 0x1e6c19c873b0ffa))) (q (q (w 0x24fc37e896f0a3e 0x1c0c4a989630e0a 0xb9c38c479b8f06 0x2dce0f682cc8ffb) (w 0x1a5c5ce8abf1755 0x19cc33c896b129e 0x73c49d81ed041e 0x2afe04a80910386)) (q (w 0x24fc37e87fd12dd 0x1d5437d47fd8e0a 0x1a5434b896b1762 0x223c3c888650c8e) (w 0x25dc4a18abf0ffa 0x25c04a870b0e1e 0x1c1449f86fd12de 0x259c4b1870312a6))))))) (q (q (q (q (q (q (w 0x1bf44b78963174a 0xb9c19d82a48ffb 0x1e6c3fe894a90cb 0xf3a3c1c51f0f06) (w 0x2ec27a479b8676 0x2afe05b82a68ffb 0xb9c16b8b991295 0xf425ccc0950126)) (q (w 0xf4a1c7c195071e 0x1c25d8c2470482 0x2ed60cd87af8f5e 0x19123c2c89d0f09) (w 0x25da5dbc6970cb6 0x1a743984bb98e26 0x2ef620284f49777 0x2efe34f84070c89))) (q (q (w 0x1cba5e0c5a509e5 0x1a7439a4bc38b46 0x100e2018644978b 0x82a0fcc1f90799) (w 0x2f1e04a809103da 0x25404883070429 0x2f2e26786f09793 0x219a5e6c4cf0dcd)) (q (w 0x1c444bb4a97952e 0x1e663cc881a979f 0x25ba40dc47b0b21 0x11ec2c44bd18e16) (w 0x2f56388895697a7 0x2eb25ebc1f10cad 0x25404882cf05c2 0x1e4c42084f2975b)))) (q (q (q (w 0x2f665cd896e8f27 0x254048830706e5 0x2f762ea861e97b7 0x254c5efc40509e1) (w 0x2f8e2f9863a97c3 0x18825f2c2810dd1 0x2f7c4b14be7833a 0x2fae0e7864897d3)) (q (w 0x258c1a781cf0559 0x1cca5f6c6fd12e6 0x2cc44484bef8672 0x43c08480a89663) (w 0x255c37e8b608213 0x17442f985ce97e3 0x2f3c02b805317e2 0x17bc2e74bf192ae))) (q (q (w 0x2fc402b80530ba2 0x24dc073811c97e7 0xb741b7894a97eb 0xdbe04a8093059e) (w 0x24416782ed17e9 0xc0408e4bf58126 0x13b43244bf781ce 0x2bb456a44ed8552)) (q (w 0x25ba5fcc1cf054a 0x2fcc5d18bfb8dfa 0x2ff6267861e97e7 0x2ec1544bff8a66) (w 0x300e29b8be69803 0x10b433a855508b9 0x172a602c0970122 0x2fc45f985f90c06))))) (q (q (q (q (w 0x115a5f8c05700a6 0x73c3234bf387ea 0x30260738b58980f 0x24dc073854d0239) (w 0xb3c16e82f31286 0x2e4a605c0930122 0x2e4e04a80930eb2 0x17e430187030b99)) (q (w 0x30365f8805700a6 0x24407383090239 0x2c3442d4c0f8126 0xd3c31087331823) (w 0x305637f896e9827 0x25dc5f88c178e16 0x30144a74c0d981a 0x22b4457887e9833))) (q (q (w 0x22ac40282a4915b 0x1e44450872e9837 0x2fc43868c148f23 0x1cca5f8cc0d12ae) (w 0xc0c1f14c0d868a 0x1d7c04a80930756 0x307e365877e983b 0x191a610cac70d11)) (q (w 0x1ffc1534c238d2e 0x4c09e881a984b 0x30a634c872e984f 0x2d6a42fc86110bd) (w 0x2eb449d4c2b8eb2 0x2cc438c4bad85ea 0x21ba598c19d0c42 0x13f42e54c2d9856)))) (q (q (q (w 0x252a617c05300ae 0x24fa618c93705e6 0xdbe1678b9906de 0x2f3c619c6d50f05) (w 0x1c2c6198976979f 0x211457882a69867 0x2d8c619896e908b 0x30bc30a8631179e)) (q (w 0x1da431e4af197e2 0x30be3ab863c979f 0x10fa5a8cb5109e1 0x1d9c31e443f899e) (w 0x30de4438884986b 0x24432c842d08b9 0x1d744bb4c39812e 0x30ee386871112de))) (q (q (w 0x1c6261ec5450e31 0x2c3e5548545161e 0x25ac4a58937129e 0x1d843b280e7085a) (w 0x1c2c38789771286 0x145428b896f127e 0x25cc4b186ff0e0e 0x14c02b85cd0c7a)) (q (w 0x2fc404b8af10126 0x30fc61d8956987f 0x14c02b85cd0c7a 0x2fc404b8af10126) (w 0x1a743618966987f 0x255c32e8c189883 0x258c3b78c3b12d6 0x1c2c3b089769833)))))) (q (q (q (q (q (w 0x30644b7865b12d6 0x173431e8963187e 0x2bc4049805300ae 0x18f260ccbf1012e) (w 0x2fc404b80931876 0x2bc402980570b9a 0x252c3b28ba2987f 0x306461f89571816)) (q (w 0x14c02b85cd0c7a 0x2fc404b8af10126 0x14a45fe45cd982a 0x173638185cc97fb) (w 0x25da605cb7f0d11 0x173c6178c3517a2 0x15c57885cd0b96 0x2fc404b809300a6))) (q (q (w 0x199c61c894e8b97 0x30b40738c308b9b 0x1c3c28b89771286 0x2bc629a87190e16) (w 0x24dc267819d0c4d 0x30b4073894f1296 0x14544bb8943085a 0x3066385870f0a2e)) (q (w 0x3062616c0a70661 0x2bc4448889310ba 0x16e44af89530a6a 0x172c5f885930b66) (w 0x101427c485d8b9a 0x24ec0eb8bc69123 0xb3c5fa82f5127e 0x1c1c5f0896295e3)))) (q (q (q (w 0x257c3538bcc978f 0x2f1c38485af12c6 0x228c443883f110a 0x2bc438c888f112a) (w 0x10cc4a780170a8a 0x22ec4778593085a 0x21744b985cd0e2e 0x39c49b80ed0a2a)) (q (w 0x21bc5f885cb0a2e 0x10cc078851c8b9b 0x30cc2e6485d8026 0x221607389428b9b) (w 0x1734477c6cb12d5 0x4c053881a8b9b 0x2bc62a48aa49037 0x17364ab85cd1745))) (q (q (w 0x1742414c8931051 0x14c02b8bc78dfe 0x30925f0c5cd12de 0x24ea5fac8a51126) (w 0xab45f681c31792 0x2e4445288930ffe 0x24fc1a780bb05ca 0x24dc4a5871b0e02)) (q (w 0x2d8c4a98c0f0ee6 0x2f8430a85af0aa2 0x25bc2e58bf10b26 0x2d8e4b989570b9a) (w 0x174431e875d1771 0x25c049805300ae 0x17344b78b631286 0x173460a4b6397e2))))) (q (q (q (q (w 0x15442e84b6396c6 0x255c02980570a96 0x2d8e5b185cd12de 0x2d8a3e4c8930f91) (w 0x17362e6896f0dfa 0x191a433c89310cd 0x30ec2e84b63952e 0x15c2e6805309d6)) (q (w 0x1bfc4a94bb98dfa 0x2f1a5dccbb91793 0x24c02980570c7a 0x1bf45dc8bf1012e) (w 0x177c5ff4bb98f06 0x216c36a896b12ee 0x1014278883f1146 0x16e44af89530a52))) (q (q (w 0x17342e585930b66 0x253c4b1866f1772 0x1e44440483f8cea 0x18545e347918dce) (w 0x2f8641f805700a6 0x16bc4a985231705 0x25cc3538be112be 0x258c4b5894f107e)) (q (w 0x164c32c866f0cea 0x210241fc5cb0b9a 0x2cec27848419126 0x10145f0c72f1707) (w 0x25ac4b18bed8d4e 0x254c2c985230d86 0x172c2d989730b5e 0x10625dcc5cd1772)))) (q (q (q (w 0x159422e845f084e 0x15c2d78bb9129e 0x172c04b80911176 0x1bf45e345cb907e) (w 0x172e02980570b96 0xb3241fc2810de1 0x21a43244bb9876a 0x2e4c4a14bc789e2)) (q (w 0xdbe3ac82cf06de 0x1eb25c9c3ef08f5 0x61c28e47ad9136 0x30664958084982b) (w 0x214560860d0ea1 0x30961de87509583 0x73c617c405178d 0x30ce2998bde9863))) (q (q (w 0x30be0e78533185d 0x2842599c0371665 0xb1a61ac9fb067e 0x13c261cc3a901c6) (w 0x62c1e04c3f8a42 0xf5c1ea82c49887 0x171c2e4806487ab 0x17261d98ac287af)) (q (w 0x276a622c1f10599 0x27ca623c70d0e1e 0x312e4e98c498e2a 0x31364ed871113d5) (w 0x31343898715149d 0x313e32f8be4989b 0x1af2628c1ed0589 0x220235dc6bb00c6)))))))) (q (q (q (q (q (q (q (w 0x314e39886bd961a 0x1a043954c558dd2 0x31663538c5498af 0x316e0bc81570361) (w 0x6c262ec22f065d 0xa341ee83e306ba 0x130430685f91582 0x1c3c51d4ac18ea2)) (q (w 0x31863898a3e98bf 0x228645188a10e61 0x1cba631c71513b1 0x6fc1974c658b2e) (w 0x2940ac80d098cf 0x1a042b5872a98d3 0x2086445882098d7 0x1e1e02887870fed))) (q (q (w 0x165c61442838506 0x1e163c280028fef 0x2e844ec875f18c1 0x314e62986e698db) (w 0x2b042ac86770e55 0x31b418a890f12a6 0x31b619c8c549583 0x2e844ec8ac118c1)) (q (w 0x31be38a8a2e9583 0x2b065d089d91582 0x1bea638c17f07c5 0x165c51846338c66) (w 0x31d634c873098e7 0x1ea602888570f51 0x31de05b8357054d 0x16a62d483570e65)))) (q (q (q (w 0x110c22283e90815 0x27645608c5e8817 0x17e43a84ac19742 0x1eb63d6807098bf) (w 0x18ea63cc227065d 0x6141984c7b89be 0x2286450888e98fb 0x21c263fc15707bd)) (q (w 0x224c3ff48719146 0x3206021811e8fff 0x320e216854f08a9 0x1bea43ac88710e9) (w 0x6b42b84887896a 0x3182642c63b0c6a 0x2b041cf89d9074a 0x318603183809583))) (q (q (w 0xf3a643c1690ba2 0xdea644c19d05ca 0x12545c9437b8052 0x31a60128c689727) (w 0x76a62dc09318b5 0x9c0ec41db804e 0x77601381dc83b3 0x105220dc0290835)) (q (w 0xa420c44158052 0x6ce04981b28833 0xa7a0efc02703bd 0x94069429f812a) (w 0x3d601a80f481a7 0x3ca0fac03703e9 0xd407840f3806a 0x2b0e01c8ac281e3))))) (q (q (q (q (w 0x2b4a0d8c0930361 0xcc0234ad38476 0x1160198044808f 0xa820d7c093035d) (w 0x25414d42a1812a 0xa7604a829c8537 0x332068c02501a1 0x9406740cd804a)) (q (w 0x32e01280ca819f 0x139a272c09709c9 0x25c27144e7812e 0x126019804889c7) (w 0x10da20bc029082d 0x25c27444378072 0x2d960148b6489d3 0x104a5edc67717b5))) (q (q (w 0x156460744138052 0x10600d8040981f 0x134a26ac08f09a9 0x6c01e44d3811e) (w 0xfe00d803e807b 0x1022268c08f09a1 0xc421044098042 0x108e01884228843)) (q (w 0x792212c0310849 0xb406e41e5805e 0x37e01680de81bb 0x3020e9c01f03a5) (w 0x7405f40c1803a 0x68604581a0817f 0xa120cfc08b033d 0x2341434285811a)))) (q (q (q (w 0x2b4601c8ad0850f 0x2e623dac53f0f69 0xc0461c4b99859e 0x172601c85c89873) (w 0x2db2635c31918d5 0x3c42e4b6d8072 0x2dae0078b6a90bb 0xa5fcc66517f1)) (q (w 0x1e2c00147898f12 0xe3c680028f17 0x1423c6c7a700a1 0x1eac02847a58f4a) (w 0x1e9e3d8807080a3 0x282038c7b300e1 0x1ee405047ab8f76 0x2863db80a08f63))) (q (q (w 0x5da0aac7d702a9 0x20d425641778fb2 0x12b641b84ac8f67 0x5523dbc8611099) (w 0x20743e7415590c2 0x1eee40e880e8f73 0x213a3d5c81d0f55 0x228c40547cf915e)) (q (w 0x1f6645188508faf 0x1ec2050c8a30141 0x226c3e047b19126 0x1fbe44d87ee8f83) (w 0x20c23f8c89d0fe1 0x222c3de480b913a 0x1f7e44587de8f7b 0x1e323c4c88b0f11)))))) (q (q (q (q (q (w 0x21f43d3478d90fa 0x1e2e42b878a8f4f 0xa038c85700e1 0x204c02840039026) (w 0xd601a801680a3 0x5a03ec07d002d 0xdc00b40338066 0xe601c8016806f)) (q (w 0x5a03cc079002d 0x245c00b407b80f6 0x204e4818016901f 0x5a40ec8f7002d) (w 0x23cc00b4831923e 0x20de47d8016906b 0x5a426c90b002d 0x24cc00b484f9246))) (q (q (w 0x215e495801690a3 0x5a430c91b002d 0x23fc00b487d925e 0x224e48380169117) (w 0x5a44dc90f002d 0x249c00b489d9226 0x2e0058084802f 0x212006c00d0109)) (q (w 0x22d4042400f801e 0x1060158040810b 0xfa01ec02b0079 0x224020403f8056) (w 0xf6044803c8083 0x11a01fc089007d 0x8c02240478046 0x1260118048808b)))) (q (q (q (w 0x212019c0230065 0xe7c58d40859176 0x203e46b880e9147 0x2072409c8c91025) (w 0x2374418481d917e 0x20d645e88349063 0x213241bc8c3106d 0x2384427484d919a)) (q (w 0x21464768850909f 0x218242bc8e710ad 0x23a443e486191b2 0x222e463888a90fb) (w 0x226a449c8cb1125 0x234c44e489b919e 0x5e4718016913b 0x22be0ce82ef07a5))) (q (q (w 0xa9245ac47907e5 0x2b5a45dc2e3039e 0xc244db48d7839e 0x18409f48e992f6) (w 0x23de59e873091e7 0x23ee1a286a711ae 0x2994525852d1325 0x203c2cb886091ff)) (q (w 0x2184295889c9207 0x14ac2a18986920f 0x242e07682c68a57 0x14ac52185311315) (w 0x1a643538a6a8a57 0x1260488048921f 0x244e32f866914dd 0x115a47fc52b11fd))))) (q (q (q (q (w 0x15045144917881e 0x260a48dca651326 0x262a48fca210a86 0x246c48f853f0a8a) (w 0x247e0c480f29237 0x248e03e80790c21 0x29b2493c07f0c21 0x243e4878a750d3a)) (q (w 0x29ca495c71313a5 0x61409f492f8c8a 0x29ec34e8a729267 0x2752497c92f1637) (w 0x2952645c38b072e 0x1462646ca610b2e 0xfca647c039006a 0x702648c4bd0972))) (q (q (w 0x26d2649c26f04e6 0x80264aca730cc6 0x27aa64bc2f50076 0x1a744f04c998e1e) (w 0x1c3c4454c9b93c6 0x131c3d74c9d90ae 0x197c5094c9f899a 0xcfc1e64ca1933e)) (q (w 0x18340074ca3870a 0x165c52c4ca58c16 0x175452e4ca794ca 0x2902654ca69149e) (w 0x290a655c5d90bbe 0x32a46558a510bca 0x32ae19d88ba9953 0x32b64cc82d71335)))) (q (q (q (w 0x32b416f82eb136d 0x267c17589ba995b 0xbc41738998995f 0x21044294caf995e) (w 0x32ce36a8a469963 0x28cc51885d5145d 0x270c2ea89c0996b 0x168420384f0996f)) (q (w 0x32ee3888a449973 0x1c445174cbd94e6 0x2702660ca3f197f 0x2b146054cc38e22) (w 0x344074c0b8f9e 0x256e4ad800f0016 0x297c52285d514a5 0x331e2678442998b))) (q (q (w 0x1eba664c12d1561 0x1bba665c39b0732 0xb8c1e64ccd84f2 0x14a450d4ccf8502) (w 0x148c5104cd18a42 0x13c2668ccd11466 0x133c5124cd39696 0x72c1524cd594ea)) (q (w 0xb1a66cc34119af 0x33761808cdb81ce 0x187a66fc2810799 0x70c43244c98992) (w 0x338e261861e99c3 0x3396055833b054d 0x1534673c0e70a2d 0x33ae0738ada99d3))))))) (q (q (q (q (q (q (w 0x25e2676c3e90849 0x14dc5d34cef8176 0x133c2a0861e99e3 0x33d65ff899099e7) (w 0x132267bc66515a9 0x2bd467844c98b42 0x10145374cf98176 0x33f61758cd899f7)) (q (w 0x16862d285a10f45 0x111267fc1cf0c99 0x121c3474d018076 0x2c01b44878d12) (w 0x2f41534d03801e 0xa9a683c3431a0b 0x2ec6448d09965e 0x1b9c13c8c9e9a17))) (q (q (w 0xe2c5074d0d8dd2 0x4bc3ea82209a1f 0x24dc60789568fab 0xfec2784c0f9286) (w 0x168420384f887f7 0x13e63d68a9d0f42 0x34460f884351a05 0x340a5a3c557168d)) (q (w 0x34440f8851d0c02 0x34560738b469a27 0x29ca68bc84509e5 0xe144f54d19839e) (w 0x32ac5394d1b9432 0x342e19d8d0a9a3b 0x2f7c5ae861d0889 0x2ec29b803b080a)))) (q (q (q (w 0x1f343cb88011056 0x27c06f461d9006 0x347e2d08cf0813f 0xfee3d083fb0f09) (w 0x2a72690c0b90201 0x13ca1fdc7ad07f6 0x2f41554d23816a 0x349e073811a9a4b)) (q (w 0x2072694c00d10ad 0x34545114d2b801a 0x34b64c689e1148a 0x20da639c5a318e5) (w 0x24fc005800f001a 0xcfc0ce83ce9a5f 0xc8a699c38b1a63 0x34d61a38731047e))) (q (q (w 0xaa255fc343157d 0x331c4844d37838a 0x1112663c0310056 0x33b601d844319da) (w 0x32e0ac80a50195 0xbc0fe81cf1239 0x122c3104d398056 0x6142c7448b8c4a)) (q (w 0x34f632d89aa9a77 0x15fa69fc03b0881 0x1a6c3734d418252 0xcec644469b8996) (w 0x35026a2c38b1a87 0x10cc42b4d418b32 0x34ee69d85889a8f 0x35261f684470829))))) (q (q (q (q (w 0x333a258c4b109cd 0x352e1c58ccf8676 0x2a9242cc7cf10b1 0xb946854d4d8aaa) (w 0x327e0478c9e9a9f 0x35466068c110c3d 0x30326a9c2e91719 0x133c4d04d55967a)) (q (w 0x35663538a5e9aaf 0x102e3d288210815 0x20860cd81510c41 0x12561f784950829) (w 0x356e177819d07a1 0x30fa6aecc110e5d 0x1abc3984d5f87ea 0x33b26b0c3470d5f))) (q (q (w 0x153c5524ced8a82 0x337e19d8cde9ac7 0x359617582e31429 0x19122cdc59b09e1) (w 0x1aa467f4d678d2e 0xd0c6924d69880e 0x1344028883a9a4b 0x7f412f82869ad7)) (q (w 0x25c31e42878402 0x154c5fb4d6d8126 0x2fc431f4bf7835a 0x2fc66b68093012e) (w 0x18ea6b6c8670c8d 0x35be04980970b9a 0x35c6047808d0ddd 0x35ce2fd85f71a05)))) (q (q (q (w 0x308a6bac2e91801 0x35e632f8d77839e 0xf325c6c2e51719 0x1eec4554d7b84f6) (w 0x227c3e7857c8f77 0x35fe3538a6e9afb 0xa726c0c6a70dcd 0x1bfc51a4d8384a6)) (q (w 0x6e411e82209b0b 0x361e2028a708443 0xd26c4c1ad023d 0xa926c5c00d001e) (w 0x36361a782e50ffe 0x8426c7c0ad054d 0x3c26c8c1ed060e 0x1d9462f4d938302))) (q (q (w 0xd142ce8d169b2b 0x366617e82c49b2f 0x366e1aa86b30e61 0x192557c1c9155d) (w 0x162c2c88169092e 0x3400588609b3b 0x120c2044d9f92be 0x36861da832e8813)) (q (w 0x313a6d1c17f035d 0x2202456cb79115a 0x369e6278da5964e 0x35b26d4c65f0c8a) (w 0x19a43774dab839e 0x93c19b4dad8502 0x149c5d34daf8662 0x36ce270863e9b63)))))) (q (q (q (q (q (w 0x13d26dac4e108b9 0x149c05d8db7908a 0x36ee29387fc9b73 0x1926dec59519e1) (w 0x117a1bbc37506ee 0x17c35f4dbf8cf6 0x74432346bf80c2 0x370e38a88d29b83)) (q (w 0x4546e2c17f0365 0x37260c183be9b8f 0x4526e5c715118d 0x9401181a301c6) (w 0x373e25c858e9b9b 0x2ac26e8c71111a5 0x23326e9c40707fe 0x19f433d881d17f2))) (q (q (w 0x37560048007000a 0x18826ebc6a7002d 0x6745d38dd99696 0x117a6eec5211bb7) (w 0x8c02e845b0962 0x5ec0d944b18052 0x23b26efc11f0236 0x10145c24de18e26)) (q (w 0x37566ea88dc970b 0xa9a6f1c8a50e61 0xd3c5fc48f791ee 0x162c6c98b2a9bcb) (w 0x10b422d4de78bde 0x8c6934de98aaa 0x36ac40e4deb804a 0x2a9c45286771bdb)))) (q (q (q (w 0x1dbc46580170d4e 0x2400380050ee6 0x19d44264def8cb2 0x854132829e9be3) (w 0x16c01180270422 0x73c30e82a89be7 0x37d638988c68c3b 0x7d632b86cf03e9)) (q (w 0x37de36986d10109 0x22726fcc70b10ad 0x1c344694dfb9bd6 0x37fe38688569bfb) (w 0x23b2700c5ff0109 0x1c3c42b4e038e16 0x2ff62ea8bfc9c0b 0x145a703c5f30ea1))) (q (q (w 0x9a414e4e098aae 0x164c2c489029c17 0x38360048007000a 0xcba707c6df0109) (w 0x1b847074e1186be 0x365e05d8d969c1f 0x1d7c3a8860d1b85 0x10407e4e13875e)) (q (w 0x164434883369c2b 0x384c70246918276 0x2400380051c1e 0x15a46c44e13918e) (w 0x940118d889c2f 0x38662d5872e9b13 0x20d446684051b71 0x15442b4856511a6))))) (q (q (q (q (w 0x386e0048007000a 0x117a6c4c3171b11 0xa401184e10a9e 0x1abe1aa86ae9c3b) (w 0x1caa70fc1cf19ed 0x3622710c7710cf6 0x2ec30e4d898ad2 0x231c7098de08c3b)) (q (w 0x224629d88909c27 0x3872711c6a70e6d 0x213471188e30cf6 0x2400380051122) (w 0x1ffc3cb88a511ba 0xb4405d82a71006 0x1bf443e834f118e 0x232c00280070012))) (q (q (w 0x379c4074e259c26 0x164c37e887d0b3a 0x154437f88cf1c4a 0x3dc0048007000a) (w 0x149c4228ba69bcf 0x379c6e148458176 0x14dc68b4ba7918e 0xd3c6f3c0bb0b46)) (q (w 0x389e37f889a9c4b 0x236437e887d1c4a 0x240038005174e 0x231c70988cb05a2) (w 0x38a61c08330974f 0x22fa0dbc1b71561 0x151c2824e2b8422 0x3812716c029004a)))) (q (q (q (w 0x240038005174e 0xe143cd4ba7918e 0xd34682479b85a2 0x38be13a83c29a0b) (w 0x8c0d280e5022d 0x22f47078553004a 0x1c6e5889d174e 0x37d447680050012)) (q (w 0x37d63d187c29b97 0x3782702c5591c09 0x145a6f0c8c71c1e 0x153408b8e319b8a) (w 0x38ce02c80250046 0x1647098dcb1c61 0x3940118025022e 0x38146f08ba7117a))) (q (q (w 0x231c0048007000a 0x30325d3cba7117a 0x9041e64dcb8b46 0x335e1a58cd69bc3) (w 0x381614084cf0ddd 0x2e9e4638ba71b85 0x1cca6e1c59d09e5 0x1c044734e138b3a)) (q (w 0x38062fe8e009c63 0x230c463870f1c61 0x1a9c5ce48c7974e 0x12a625484d2974f) (w 0x986130825f0799 0x232419d81f910c9 0x39c18f41f9876a 0x38c646382c5059a))))))))) (q (q (q (q (q (q (q (q (w 0x784718838303f1 0x1440e8717118e 0x2cb44658009000e 0xa8c44c8799111e) (w 0xc040d683da83f3 0x38d658688169c63 0x38e61e68e378e62 0x38ee140834f18a9)) (q (w 0x41c07985510361 0x67405d80fa9c7b 0x390603f80f29c7f 0x390e1dd83bd0109) (w 0x391607385531655 0xc04723c0e71671 0x392e133829e9c93 0x1622726c2c30a39))) (q (q (w 0x392c1054e4f8982 0x380a728c1ed18a2 0x39564638e538756 0x23b472bc3ab18a1) (w 0x22fc72cc8c70e16 0x1c34073889c9cb7 0xb1c40e82f5117a 0x24003800518a2)) (q (w 0x224a72ec8c7059e 0x1c00282f11ca6 0x397e72e88c70012 0x99c3398e59053d) (w 0x22fc0f6820b0422 0x8c0138e5d1cbe 0x396616788c700b6 0x9c6c8c6771b21)))) (q (q (q (w 0x231a72ec8c70046 0x21272fc2cf18a2 0x397c45f4e618982 0x1c0441b883505d2) (w 0xeac00380050012 0x37347074e5f918e 0x396447388c71cbe 0x397445f4dcd859e)) (q (w 0x373446582e31cbf 0x39644738701106e 0x373600380050012 0x2274731c5591bd5) (w 0x2400380050e22 0x396447382cf118e 0x397a6e6cdcd11da 0x20dc6e6883505d2))) (q (q (w 0x1472c88e70e02 0x231a6e6c009000e 0x37ac6fe4e599cc6 0x5f41634e63918e) (w 0x231c02c81070366 0x398c2a68dfc820f 0x23b42c98b1c9cc7 0xc841c587e9027e)) (q (w 0x2e4258ec059000a 0x21423b86011c1a 0x2c74409832f045a 0x1e645dd8c89109e) (w 0x144478899161a 0x236446e8009000e 0x314445f4b1d869e 0x237446387190cc6))))) (q (q (q (q (w 0x240c5c84e0d9b9a 0x1643968381163a 0x2441b88cb00b6 0x223c5868007000a) (w 0x2c763aa87509207 0x240c732c70310f9 0x227407788351c1a 0x1c3838e630e1a)) (q (w 0x240e46380050012 0x1c6432c86631c55 0xd3c64488191642 0xe0c161870310fa) (w 0x231c01180271206 0x20dc4658dcd11ba 0x1c73188350e0e 0x240e46c8009000a))) (q (q (w 0x1c6433181ed117d 0xd3c64488191642 0xb241c1870310fa 0x373446e88c7058e) (w 0x140048707106e 0x232c46c8903000e 0x1c42b8e63106a 0x215a481c009000a)) (q (w 0x2400280071bfa 0x398e36588e29c57 0x1c64385865b11da 0x2e444528b211ccf) (w 0x38b42c985c310fa 0x373442b89031c56 0x2438388371196 0x1bfc46e8007000a)))) (q (q (q (w 0x396471288349207 0x232c6e68711113a 0x1c0441b8903119e 0x38ae00380050012) (w 0x16401280231bbd 0x38b637e887c9bbf 0x1c00280091c56 0x39a67128e2c9c57)) (q (w 0x240c46788cb1b9a 0x140048701106e 0x37dc4714e6b800e 0x30fc42088a51c46) (w 0x1bf443e834f0b46 0x233408a840501c6 0x377c2b5810711a6 0x23b473588bd1cb2))) (q (q (w 0x9401186151c56 0x237448188cf1196 0x243808837118e 0x3802083c007000a) (w 0xed4162875104e6 0x39746f648d3918e 0x143538aa9114a 0x377e46e8009000e)) (q (w 0x19646ef8dd511c5 0x1c0441b834f0e56 0x386c00380050012 0x1c0441b834f11ba) (w 0x236400380050012 0x232c48188cf020e 0x197c40e4dd59b9a 0x37bc00b8df31bbe)))))) (q (q (q (q (q (w 0x232c46e8dd50ede 0x140048701106e 0x38b408388d9000e 0x41e0048007000a) (w 0x16c01180271ca1 0x380a6eac6e5118e 0x204c0f082c5076a 0x73c1408cab03f6)) (q (w 0x232c4638dd5103a 0x1e544478b2d11ba 0x215c32c8719112a 0x240038005020e) (w 0x2ebc46e4dd59b9a 0x37b4338884c9bdb 0x19640048007000a 0x37bc33988be9bdf))) (q (q (w 0x240c4678dd511c6 0x196438c888f164e 0x1c002810710ae 0x23b26eacdcd0012) (w 0x2eec427870b0daa 0x2374382887d1bdf 0x375446182b50672 0x223c5868027004a)) (q (w 0x41c42b86590e32 0x2400380051b9a 0x234e3b088d29bab 0x2fba700c0e30109) (w 0x236444785a3161a 0x231c1da88d31c1a 0x41c42b8903119e 0x14003800910fa)))) (q (q (q (w 0x1408388571c06 0x3ea469c009000e 0x38fc41a4bef833a 0x1c00280d501ce) (w 0x37e270dc8c70012 0x1c0028009020e 0x1d440c48df69c47 0x23b41da8755058e)) (q (w 0x234e46388d31c46 0x1c00281071bfd 0x7b41084df78012 0x223c5938ded117e) (w 0x8c01386610e32 0x233c6e688dd118e 0x1408388571206 0x37b66ea8009000e))) (q (q (w 0x231c1d983b10109 0x225c3e68e1a9c47 0x37344638e0d058e 0x215c48188cf1196) (w 0x240038005020e 0x136421484589c37 0x387446c8e1b1c46 0x37dc44e8ded109a)) (q (w 0x9c46982b5106e 0x8c0048007000a 0x234e6ea8029004a 0x136422c84291bf9) (w 0x41c42b80290046 0x37540048007000a 0xad4382837c89b3 0x16c02c8025004e))))) (q (q (q (q (w 0x380c72188c686fb 0x14004810710ae 0x380445e4df7800e 0xa9c45f80bb03d2) (w 0xb144478b2d1956 0x13646fb8e0d058e 0x37344638ded109a 0x215c46e8903119e)) (q (w 0xdf441b833b020e 0x232c00380050012 0x36b21bec8d31192 0x8c21684590986) (w 0x1c00280170052 0x225461b8dfd0012 0x373446e865b0e32 0xdf400b8df3103a))) (q (q (w 0x1408388571baa 0x13664658009000e 0x230c3828ba710f9 0x2c9c26c88cd1bda) (w 0x5c32d8719111e 0x233c083885706fa 0x2400380051206 0x20da083cdcd11ba)) (q (w 0x1a9c43e8705175e 0x23740048007000a 0x1c644478b27173a 0xdf66e688dd0cc2) (w 0x226c3838c07106d 0x1c644478b2706fa 0x237433080171b9a 0x13660048007000a)))) (q (q (q (w 0x3992464c3f90c91 0xdf444d84d90d4e 0x240038005002e 0x2fac46e437d91ba) (w 0x234e2a68dea89b3 0x221c1f1817b0109 0x7840f981fb04ee 0x1dac72a82c7058a)) (q (w 0x1b0c470869d10fa 0x2400380050d2a 0x73c4668661118e 0x41c0e7864711ba) (w 0x22543ca888f164e 0x373446e86610e32 0x37ba042c8cd06fa 0x1c1415a887d0672))) (q (q (w 0x1401380851186 0x2c340128009000e 0x23343308719111e 0x41c72d8dcd11ba) (w 0xf8c0bd8e3c804f 0x16602c80050e56 0x1362042c5a317d9 0x2f1a13bc8431572)) (q (w 0x20740e786650b46 0x21f438088371cba 0x1400380090dfa 0x1bfc467837d880a) (w 0x9dc27a44d991ba 0x23646c488350176 0x1bfc467840509b2 0x20dc72e881d0cca))))))) (q (q (q (q (q (q (w 0x1401388e70e02 0x41c46e8009000e 0x387c72f4027919a 0x20dc37f88cf11ba) (w 0x2400280070e02 0x233c20280bb15ee 0x23346c488350dfe 0x140048701106e)) (q (w 0x237213bc8dd000e 0x9dc71388d906fa 0x41c0048007000a 0x234c4634277919a) (w 0x136632882c486fb 0x1be43bb476b918e 0x1daa37cc3df07b6 0x215c08388c71ca6))) (q (q (w 0x24003800504ee 0x9cc7304027804e 0x231c1d58c2b058a 0x9dc0c482c684ef) (w 0x9de46383ab1856 0x9dc47686fd1bf1 0x24003800510fa 0x15546e84277820e)) (q (w 0x146fc8e210ed7 0x9c0838009000e 0x1dcc3b584b091a7 0xb140f9829d00b2) (w 0x23ec409839f1672 0x239c3808675106e 0x207446980170e16 0x16c0048007000a)))) (q (q (q (w 0x9c0838dcd118e 0x37e202cc27711ba 0x1c00280591cba 0xeac26c40598012) (w 0x41c463805911da 0x1b7c273845880b7 0xa4011805d0caa 0x383a02ec7630eca)) (q (w 0x16c02e87510312 0x23b41d582c7058a 0x41c463802700b2 0xd5c05b82ac804f) (w 0x16e07782cc80b3 0x225402ecc37189d 0x9de383889a820f 0x2400380050b46))) (q (q (w 0x13664528b908963 0x1dae5c88d8d1149 0xab2469c6050a2d 0x3852470c34b03a2) (w 0x1e8c3c0879f01ae 0x22e445980190f42 0x6742a788d881af 0x104216810108b6)) (q (w 0x35c3cf8679113a 0x10141ff87a3109a 0x34140e48b49080e 0x640028b2d0552) (w 0xa40118009000e 0x22fc05d88dd1172 0x22ce36588ec81af 0x215c6e68e6711b9))))) (q (q (q (q (w 0x144638027060e 0x35a481c009000e 0x240c44788970f9a 0x37a206bcdcd117e) (w 0x22fe33a80290046 0x2374140865f0ddd 0x138473488d89693 0x117c2618b4911c6)) (q (w 0x2bec44080290046 0x1c202884d0cea 0x7dc18f8009000a 0xf1c01382a301ee) (w 0x23746e680d7039e 0x7dc18f87250176 0xf1c01382a301ee 0x2bdc70f4afb81ae))) (q (q (w 0x2bec27a4baf880a 0x35c0e78af50176 0x35e05d88dd1b9a 0x130c2708b49002d) (w 0x21342b2867508be 0x9f44578baf11b2 0x223c481881d063e 0x20045968c37102e)) (q (w 0xf1c06b834b11c2 0x8c0048007000a 0x3dc0138dcd0052 0x35e05d88dd0546) (w 0x1c644478b2d16ed 0x215c40e8663115f 0x35c449830305fe 0x231c0048007000a)))) (q (q (q (w 0x35e46e80271b9a 0x1a7447186c3109d 0x1c481c8dd0d4e 0x191c57ac0050012) (w 0x1c644478b27039e 0x237417f881d0cc6 0x9c463830310ae 0x37340048007000a)) (q (w 0x1c00288931cca 0x1406b889b0012 0x1c6257dc009000e 0x197c6d54b498cb6) (w 0x239c72e881d17d7 0x2400380051692 0x34165908dcd11ba 0x1bfc42b870b1165))) (q (q (w 0x1c0028d0511c6 0x2a9a459caf50012 0x399457a88b3114a 0x2bd60c080f29167) (w 0x35c44d88b315f5 0x35e0028009000e 0x22ce06b87051185 0x2bee35983510e61)) (q (w 0xbdc46588b310fa 0x198c38c888f161a 0x215c46e82f9103a 0x231c06b88c305fa) (w 0x240038005004e 0x1b0c4714d059b9a 0x2eec42787310d4e 0x198c38c888f161a)))))) (q (q (q (q (q (w 0x215c46e82f9103a 0x35c4618dcd05fa 0x1443e8027118e 0x11026c4c009000e) (w 0x12a601d8d010952 0x1c004890310f9 0x2c9c5ce4903800a 0x20743318719111e)) (q (w 0xbf442b88dd05f2 0x2401388c71b9a 0x1c1c4678005000e 0x36b648180d71186) (w 0x135646e8c4f09a9 0x20743318a990e31 0xbf442b88dd05f2 0x21f401388c71b9a))) (q (q (w 0x230c00280070012 0x37f254cc90301ae 0x20fc47186711c3a 0x23643d1883909aa) (w 0x213454c84b10b56 0x1c1c46789031b5a 0x6443e8d8906a6 0x30dc17b88cb1172)) (q (w 0x20743318719112a 0xbf442b88dd05f2 0x9c46380d71186 0x37340048007000a) (w 0x37f200cc8b31a0a 0x1e5414081fb03f2 0x37343318719112a 0xc04465830910ae)))) (q (q (q (w 0x20dc182881d039e 0x9c00c88bd05f6 0x2400388dd118e 0x215c7018e63000a) (w 0x9c00c88bd0612 0x231c0048007000a 0x9e37f88e68033 0x38ca06bcd5515ad)) (q (w 0x22f41be80e70602 0x1bfc42b89070a86 0x24003800511b2 0x151446641f9918e) (w 0x17e46748af1106a 0x1c2c476870d113a 0x6444d81f9118e 0x9c00280070012))) (q (q (w 0x2400380051136 0x213445f889c804f 0xc2441a853b0a4e 0x231c0048007000a) (w 0x377a0fcc0270032 0x1dbc46580170cbe 0x2400380050ee6 0x37ec45e437d91ba)) (q (w 0x1c002853b0a46 0x37c428f88c70012 0x1bf443e837d0e56 0x24003800503f2) (w 0x7e601380190a3e 0x22f444e83091cb1 0x1c00285370a42 0x397a1bec8c70012))))) (q (q (q (q (w 0x641be88d903f2 0x18b422b41f9804e 0x39c08b842d0a36 0x213445e88d9113a) (w 0x14e429e85350a4a 0x1401381f910ae 0x940118009000e 0x6428f88c70052)) (q (w 0x22f4693889c804f 0x215c467853d0a4a 0x1c00287010e0e 0x231c01280230012) (w 0x9c46180190a3e 0x20d429e82768047 0x8c17e82fb10ae 0x1400c80271186))) (q (q (w 0x164638009000e 0x3882003c67d0e55 0x2ec5d740098aca 0x8e0e482a88033) (w 0x9617f839f18a1 0x9e0e681c71561 0xa6270867108b1 0x7e620383ff155d)) (q (w 0x187a13bc34f0e6d 0x1c2c428437d8bbe 0x58c0d844b190ae 0x18b60ad813e89ab) (w 0xcca39bcdff1139 0x2f8a459c16902ba 0x10245cc0970126 0x23840808d1f0f3e)))) (q (q (q (w 0x192020c0bb033a 0x142df4065800a 0xdc600283708b7f 0xe21ebc00507ad) (w 0x146474039800a 0xde0028036917b 0xd203ec00500f9 0x1403c4035800a)) (q (w 0x22fe002892280f3 0x344a03dc00500f5 0x1468148c3800a 0x232e0028d10918f) (w 0x35ca466c0051b15 0x141bb48cf800a 0x160028d9c86ef 0x2e5246cc27f0f5d))) (q (q (w 0x114420948dd8d96 0x1d4448f82cc8827 0x66c2d2862091c3 0x3c005883491c7) (w 0x13ca473c937001a 0x2f447188ed9696 0x373c2c548e38a42 0x14443d86b49207)) (q (w 0x241e21380388d6b 0x248e27087750c7d 0x34005800f1115 0xebc3a84a999286) (w 0x2a64558c60d155f 0x2d2e3ac86df0dc2 0x274c5cac217066d 0x227c43a8c0b0d12)))))))) (q (q (q (q (q (q (q (w 0x279434c872f114e 0x165c36a86cb13c6 0x6142ff89dd13be 0x23143a885d30c12) (w 0x2f8e1d788fd1282 0x233a201c6b10805 0x5428a86570d9e 0x17dc3678a98991f)) (q (w 0x2d9456d8af10312 0x153c2708c83191e 0x320e4a18671085a 0x17ec31b817b0a35) (w 0x320c36786cd1532 0x320e270842d0a9e 0x1b8a5cbc697172d 0x323e13a83c50102))) (q (q (w 0x340e1b0836300c9 0x332682c22f0d25 0x1a5c3434d118026 0xd961b2832e9a27) (w 0x19940e78b7b1955 0x76410183da96f7 0xcbc19881bf02ae 0xe7c17b82b5058a)) (q (w 0x5645554d1f80be 0x3d268fc39f1a3e 0x349e08f811d0146 0x34bc6aac34f11ed) (w 0x47408b830f0156 0x24403a807300ee 0xc141094d738126 0x362604a809103da)))) (q (q (q (w 0x362e1f183a506fd 0x35be4ab85f91add 0x19126cec55117e1 0x133c20286e71b4a) (w 0x373609e858e9b5b 0x30a26e7c65d172d 0x38d41e74dd18b46 0x377e2ce872e9bab)) (q (w 0x2e226f4c69917c1 0x17cc4ad4b898d4e 0x1dc2d1859d12be 0xa9a6f5c07500e6) (w 0x1ac43974ded869e 0x37c634e86469bdf 0x2f2a0c9c1930c41 0x1d5c5d143c98792))) (q (q (w 0x2e8c3868d6e9be7 0x11e42c44df797f6 0x1d9c6f9896e9bf3 0x12ac3734df39bee) (w 0x37de1a883cc8957 0x2e8a6fdc33f0e61 0x2e9c4b54dfd9ade 0x2e8c6f989730ec2)) (q (w 0x198438c888f164e 0x24c31b854f129e 0x37f42e68957012e 0x17e45d14ba78a7a) (w 0x35ba5d3c957174e 0xbcc4a58ba30eca 0x2e8e49b8963174e 0x30144a7853b17d9))))) (q (q (q (q (w 0x25cc6ce876f12d6 0x256c2ce89631be6 0x25bc2a886370bde 0x1dc4ab85cd1746) (w 0x25c049807500e6 0x2e8e49b8df312e6 0x2e8a5d3c0bb0559 0x1c445d14d9d9876)) (q (w 0x2fa62938be89bfb 0x48419c8b37128d 0x22942bf8e130fd2 0x2fa441e88410f9e) (w 0x252c2e98deb12b6 0x307431d88b9129e 0x25bc4a185cb0aca 0x37f44bb870d0e2a))) (q (q (w 0x1cc03b8d9d17e2 0x25cc04b809300ea 0x172e5d189371be6 0x2fc46b7856916c1) (w 0x17e431b48b98b96 0x25c04989570b9a 0x2d864ab85530b9b 0x2d8246cc27b11b1)) (q (w 0x22e62e588b91876 0x47c08e80a301a1 0x28e049809100a6 0x2fc43898c3b181d) (w 0x25dc2e580f70ad2 0x22e44bb8bd11172 0x22e62d687328b97 0x2fc42ae854717b1)))) (q (q (q (w 0x4fa5b0c5cb12a6 0x151c2e64ba38022 0x30ec2e5895312ae 0x305c4a945cd92ee) (w 0x172e5b085cd0b96 0x2eb2142c7870509 0x31044b545cd973e 0xc2407947878d4e)) (q (w 0x2e7e1728e2496c3 0x2f7a5ecc1df0381 0x1c0449f4be98b2a 0x1e8c3cf803e97e3) (w 0x24dc675894e981f 0x14d42a1853f12a6 0x106260bc5cb12be 0x33ae22e8c3b87da))) (q (q (w 0x35be2e58c3312bd 0x35bc4a78c0517a9 0x168c39788a51082 0x257c37e89730f0e) (w 0x2f465e88bc90b96 0x1c3c4ab8c0512dd 0xfd422f4bd58e2a 0x35be2a18b48980b)) (q (w 0xb1417e8d771a5d 0x219c3cc8d5b0706 0x1a5c37488831112 0xa0432f86d512ce) (w 0x30745ed894b1276 0x257c03a807300ee 0x25dc365896b0b96 0x10b45cd488997a2)))))) (q (q (q (q (q (w 0x1e0c5f98bb697b7 0x25c04886d512ce 0x2f444bb86cb12d6 0x35bc4478b2717b6) (w 0x1b2c4b5888912de 0x172c4af8bd112ee 0x1736444896f0b9a 0xbcc49d8e571295)) (q (w 0x25ca444c2cf05ea 0xeac5b84bdb8e0a 0x1e1c37e897297e7 0x25dc32e88ee983b) (w 0x2ae456f4d9d97a2 0x1e343df80c095bf 0x37ce38389529bd7 0x37f65e886cb12ed))) (q (q (w 0x30f444a8c370dcd 0x133c6ce8bad1bff 0x25cc35385cb12be 0x250a700cdfd12d6) (w 0x2f444bb870f1752 0x10e46fe8e010d06 0xbcc6ff4e018e2e 0x1a9c700894b1bff)) (q (w 0x25ac2678d9d12e6 0x38062e5895f1bfa 0x25ac2678d9d1bfd 0x37fe2e5895f1bfa) (w 0x1a5c701c6d512cd 0x37f44b58dff1c1b 0x25da6ffcbd112ee 0x30dc3738bd11c1a)))) (q (q (q (w 0x252c1b78c3d112a 0x2f444bb8e011bfe 0x37f44b584cf1b3a 0x2fec1b7c5cb12be) (w 0x10142d18b8897f7 0x2fec4b98bc91bff 0x37f44b5836f12de 0xdbe2e5895f1b3a)) (q (w 0x25da5e4cbd51285 0x253a5eacbd10daa 0x23ba5e4c36f1792 0x23be5e889771aee) (w 0x198c3838d2f15be 0x173444481ed1276 0x150c5ea89671792 0x1cc03b86ff12de))) (q (q (w 0x25dc2e5895f00ea 0x17361b7894f17a2 0x21b4444c80516ed 0x17344a9866311de) (w 0x1e0c675845e91df 0x25c04880570cea 0x19143c18c0480af 0x35bc34b888f164e)) (q (w 0x1b2c4b587838cb6 0xbb4477893b0cf2 0x2444b3805712de 0x25dc2e5895f012e) (w 0x17341b7894f17a2 0x15e5e889770daa 0x1e0c4b348ef97e2 0x2eb436586d512d6))))) (q (q (q (q (w 0x172c4af80970122 0xdbc4a78bd112ee 0x1cba04bc8ef12de 0x254c2d187838d4e) (w 0x35bc4478b0d0b9a 0x24ec17a867112d6 0xdbc4a780970cf2 0x172c4af88ef12de)) (q (w 0x15e02b893f17b6 0x13c204bc68108bd 0x73c01e879f0b42 0x11145ce86ab15aa) (w 0x22545938aef1056 0x34bc2028bab111e 0x1dc381870512a6 0x21c03a8073116e))) (q (q (w 0x37f44b584cf00ae 0x25bc2e5895f0a7e 0x32040648952807b 0x257c049851f0a6a) (w 0x2e6a043c30f0b96 0x24c048811f0aae 0x2d3a048c057126e 0x15c49b80a3020a)) (q (w 0x1c14048886f0e06 0x244182886e8123 0x380a048c057126e 0x2d244478b271aee) (w 0x2f444bb8b990a6a 0x37f44b585cb12be 0x1dc03a80731a5e 0x24449d870312a6)))) (q (q (q (w 0x25bc01e894f0e0a 0x14c6c583e4807b 0x24604a809300aa 0x244064c30110dd) (w 0x2f444bb8057126e 0xd3c6d58de28123 0x255c4428d72820b 0x1c64386851f0e1e)) (q (w 0x41449d8057126e 0x2444a5834f1142 0x1cc03b8d2f1732 0x1e1c5e8897700ea) (w 0x168c6f9409192e6 0x2c342e5895f0e5e 0x17363c3836f911e 0x257c29f8087129d))) (q (q (w 0x173438c40878b96 0x21e02b8937010e 0x7b42e6c0e70591 0x24dc386895710df) (w 0x21c16e894300ae 0x21e02b8937061e 0x172c4af85351be5 0xbc41b78718861f)) (q (w 0x1e1c4a580871276 0x22341f14087861e 0x25cc04880870616 0x25dc04a8093007a) (w 0x25bc02b893717a2 0x25bc5e8897711ba 0x21e5d2896e807b 0x41438c836f127d))))))) (q (q (q (q (q (q (w 0x362460b893b05e2 0x1c3c386894312ae 0x25bc02b89371882 0xf43b1894b010e) (w 0x25aa048cbd112ee 0x25cc048803d0de6 0x39c59f409192d6 0x1c3c386894312ae)) (q (w 0x15c49b8bd112ee 0x244372877f12de 0xf6a187c03d0b96 0x154029837f111a) (w 0x2f444bb80950126 0x244372877f12de 0x14e187803d0b96 0x1c344a18e4712ad))) (q (q (w 0x15c49b80530e1e 0x244372877f12de 0x1dfc064803d0b96 0x24dc2e580910dca) (w 0x14e01e896f00ae 0xb1a02ac1bd03b1 0xf45e889770e96 0x250c386895701ce)) (q (w 0x15c49b896f0e1e 0x251c0f08bb88123 0x2cb43ca886503f6 0x223c44a81cf0502) (w 0xc1438c8d2f1276 0x1dc04882cf05f6 0x25ac043807500e6 0x14c3ac894b0eaa)))) (q (q (q (w 0x305c5e88977007a 0x250c386895701ce 0x15c49b896f0e1e 0xf2029cc1d007b) (w 0x1c0401e40878dfa 0x254c042894e8123 0x257c28f85630ad6 0xf402b89370b96)) (q (w 0x73c32f8b628127 0xc644a5893b04ee 0x254c05185a3062e 0x15c49b85cb12be) (w 0x1cc0488d2f00a6 0xf4049807700ea 0x1bfc043897312d6 0x2f444bb86cb007a))) (q (q (w 0x2ac3e68100807b 0x15e1a2873080a7 0x306a039c4371529 0xb541534075869e) (w 0xd1447b40778176 0x2463358bcc810f 0x24e07382fb0591 0x80204ac3b50589)) (q (w 0x187a051c03b05de 0x2ed2064c5d90b2e 0xb44152430f832a 0x30fa2e5c34f06df) (w 0x1ee442346f38b46 0xf601e89628f0f 0x2a1c442c7111499 0x22865a88718911b))))) (q (q (q (q (w 0x2cca45bc00d118d 0x1c344d848dd807a 0x23be1848305134a 0x279a49bc1ed1361) (w 0xb3249dc9e90dfa 0x2b4432a893f8312 0x2b424a1c03d0ea2 0xfd422d8943077a)) (q (w 0x2ebc3cb8a2b09ea 0x149c5bb80bb1006 0x273c4d98995008a 0x1c8c1848a71147a) (w 0xbf438f83070e4a 0x1c5449d86ff0dfa 0x264a17ec03d0e1a 0x10145fc8db911de))) (q (q (w 0x251e167870d0a0e 0x296419d85951089 0x2994198858b13fe 0x1d2439c873b0302) (w 0xef44a182cd0eae 0x264c50a865715a2 0x24dc47782ff0cf2 0x28ec16785071362)) (q (w 0x1c3438289cd0e06 0x244c6bb473b807a 0x200453b8a7d1572 0x264c5bb86d50d96) (w 0x27343818a3b14de 0xcbc4ff49438e0a 0xa9465582170672 0x21b45628805159e)))) (q (q (q (w 0x29f44898d7710c6 0x73c36a86cb14ee 0x1b5453b494b94de 0x253e4008ab91aee) (w 0x1c34382894b1399 0x51c3558c0e92a7 0x191c6b48201064a 0x1e5440488170796)) (q (w 0x2cb448982811572 0x32ac53e88010ff6 0xed44ff86cb0676 0xc0450a89530706) (w 0x1cec0e7894301ee 0x23944b682cf0872 0x27343818a3b14de 0x252a0a3c70d0e0a))) (q (q (w 0xcec1e5c9ff076a 0xb3c4a18301142a 0x3ca39dc705139a 0xcc41668181185a) (w 0xcec4ff8943876a 0x24dc47782ff142a 0x251c19c873b1362 0x28ec4e681471452)) (q (w 0x2a0c381870514de 0x1c5449d850705fa 0xb946dc41478e1a 0x38436f88cc85fb) (w 0x285419d82fd1326 0xef41d583bb13fe 0x24dc62882c9012a 0x51c38a893b1362)))))) (q (q (q (q (w 0x29bc2028705139a 0x1c3454187031476 0x32ac1e542fd807a 0x1c144e68a151aca) (w 0x1b7c46343cb94de 0xeac162873b83e2 0x264c1e58c390dc2 0x2b54436880516ee)) (q (w 0x24ec17e81cf0cca 0x28ec53781470e2a 0x2a0c38289cd0e06 0x1cea17ec03d0e1a) (w 0x30ac16382c50312 0xf2e01e86e10756 0x252a39dc0a715e9 0x273416289371aca))) (q (q (w 0x2a0c1e58a150e0a 0x1c3438a893b028e 0x252e36f88dc928f 0x244c4a74953877a) (w 0x195a4a7ca6f1956 0x26c433c895795a2 0x254c3658a7d129e 0x251c1de83b513fe)) (q (w 0xbf451483cb142a 0x24ec5418705139a 0xf40a3870d0e2a 0x7b433b895685fb) (w 0x237432b43cb807a 0x251e01e86df15a2 0xb8c5fc8a2b0cea 0x280419d83cb1366)))) (q (q (w 0x26521e5c3bd076a 0x38c34b865f16fa 0x1b2c4638a7914fe 0x7c44d986df0daa) (w 0xb1c1628c5103e6 0x273c37f8a3d14e2 0x231e01e86fd0e02 0x231c1d583cb142d)) (w 0x1c045388a3d139e 0x51c17e86ff0dfa 0x51e38a870d1276 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089733908562725355524),(2,8191340760960827867280),(3,9445854494552153850025),(4,9187564039926101582008),(5,927837191354343568),(6,927837191689978000),(7,927848737300267152),(11,1080970574069645424),(12,30528623955072463600427033),(17,11363649243757330849812),(18,106115422937257),(19,16783045073334918462869202503613857796),(20,8892344063958369992840),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,145),(31,145140366901257),(32,2084424434117214354401449467701789864547487597385570451460),(34,92369178460297),(35,109961364504713),(36,13423149193),(40,15089778950057228369924),(41,129662791679750500115488776),(42,94569476980901),(43,1711436585125765173),(44,93091900048575592447320089),(45,968378385771577503),(46,15680241428791418167337),(50,112161730035856),(56,14942214005766452543494),(57,70125593671963527242653859),(58,14056981969857986076708),(59,11363577188362450542617),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,37783101282034714652876873),(67,4612172439626495467540),(72,13577312604388260913193),(73,968374537346662553),(74,1148520721666203814),(75,75263602201309745218134152),(79,10256777044239291998231),(80,1878015339741216787),(81,732891938021772498227228344345),(95,10182981046451145187346),(96,10182981059645553156114),(100,106390158162085375443140688),(101,98966449619093),(102,954848893111279762),(103,954862087250813074),(104,954862087519248530),(105,954862087519273109),(107,4612100382032457539620),(110,10256632915856673923090),(111,10256777044239291965458),(120,819742003801809042),(121,963857191877664914),(122,963870386419851410),(130,37782916828106973918961705),(131,13909353997715301212201),(132,977382834300985491),(163,17113776215),(170,129660688624812113319378964),(187,125731753507048062728749078),(201,106389051217826615440695321),(207,10625612834976808796184),(208,10625756950164884652056),(215,864779649745649816),(216,1008894837821505688),(217,1008911880453079196),(219,12629004707941053651874026557576101892),(233,10773348923201055662114),(236,94569275629730),(237,98967322140834),(238,98967590576290),(239,98967590600869),(242,1324087980348203042),(250,8892375587505420173474),(252,16783227622452618341074143565794295812),(272,1342130966160039973),(304,11806208974138999431207),(315,14020088505352482988085),(321,1541621601013594069809542570573828),(322,2271818057305997054198241195851780),(323,50516667710399487297460785818942865416),(333,864788446912544936),(334,1080961229026328744),(335,1080969475564880044),(336,1080969475564880040),(391,16118471665027722502496899308154044420),(434,1139515171880214698),(439,11363487116369903132708),(440,1139522868864327824),(441,8560118013149794607240),(443,1139522868595826832),(444,1135012671898730676),(445,14228742341),(446,106390158035981836896362576),(455,96717644530285399425548319),(484,7464206541237527701206335371026465),(490,1157531219791372454),(491,1139534415615328400),(509,254426609642326730393683722865885989214686525366779908),(513,13134644787616005333065),(516,11953868503369007013954),(517,29961943340161403395828418473295736410162019237892),(521,8597178153177540239554),(522,112163609419970),(523,116561655931074),(524,116561924366530),(525,116561924391109),(528,1468216364308684866),(529,1468220762355195970),(530,1468220762757849154),(539,963883583378350274),(543,812122821762973238486863757380),(579,199018785906730),(581,12986944728738331992096),(586,13624737989),(596,457394001761455872600189615078820624539673),(597,13577312604388730855503),(598,15938410262035792740422),(600,1144050657814397074),(612,106389051217824416216490057),(616,12396644407632502292552),(617,12396716473473078771788),(618,1008927823371681944),(620,1891580569146892341),(625,1008921229322191048),(626,1080978823360118984),(627,1080987069898670284),(628,1080987069898670280),(630,7221300421399992418324907028815908),(636,254427431837355166972089606210977398781048151655628804),(661,1008923974476701785),(663,1008923977697927257),(717,12544195846072802320452),(720,118780540864369113610452996),(724,1711436584387518493),(735,1139532216457855120),(740,896321341758038160),(741,11363757335096324431908),(742,968375087236694169),(782,2109620691987296771846894547968025),(790,851282594758877330),(793,633898146602654643770208157857),(840,8670969634170040967327),(845,13577312603838974894153),(855,1711436585461260333),(858,2271899778577775211282198008299524),(861,138554573168874),(862,3121521),(863,138554371817629),(889,12544348973408069525572),(892,42208100647479886865194521586801508512),(923,1117010368352501906),(925,117658147291287),(949,4612100385330790957081),(960,14351864145614343290884),(961,1711436585461653596),(962,14499438098204019703812),(963,2793753),(964,14647012050793696116740),(965,14942159955973048942596),(966,14794631044877875544068),(967,15089787958356128956422),(968,4612194984565888745552),(969,1896066026564132884),(970,3481897),(971,3514709),(972,3547457),(973,11806208973589176557600),(976,14315015698961427202052),(977,14499483139698522718212),(978,14610163604140780027908),(979,14794640053176776130566),(980,14942204997467551956996),(981,1950072933779144723),(982,14351918195407746891782),(983,1582216129875072045039775274549252),(984,1896029738250698771),(985,15495688404266763501638),(986,12101609110037294817285),(987,3514711),(988,3547417),(989,3121467),(990,3252501),(992,3186967),(996,3449113),(998,3514649),(999,3383643),(1000,3186971),(1002,17614096474918247351157474233877225490),(1003,3416379),(1004,3416411),(1007,3252517),(1012,1711436584052072507),(1014,3547433),(1015,3186987),(1016,3219755),(1017,136903627710630),(1019,14020088508102268952667),(1022,12544182333623511719961),(1023,3449141),(1026,3547445),(1028,3383611),(1029,3219787),(1031,981891382267494490),(1033,873800593164091450),(1037,70730351788226115544473747),(1038,873790697559441448),(1039,2711877),(1040,106389051217824414873919509),(1042,3252551),(1044,3449161),(1045,3481929),(1046,3514697),(1047,3187019),(1048,106663500726372),(1050,873787398353469464),(1051,873797294629208116),(1055,111225344855152482161532969),(1056,3449173),(1058,27808503967444253914079257),(1060,3383639),(1061,3449175),(1062,900826588974825544),(1063,1053948976305422442),(1064,1144020968852832382),(1067,1116999371088609400),(1068,2892123),(1070,8191322749861524390040),(1071,3514721),(1072,1008912980031717472),(1074,11363739320698083385380),(1075,3449189),(1076,2924885),(1079,968375087236718745),(1080,3416427),(1082,3481963),(1086,1135013769598091388),(1090,138552827437180),(1091,9445818463007429746864),(1092,15975335278127637405721),(1093,873798394140835894),(1094,139654889914492),(1096,102762421323924269040869396),(1097,873803891698974784),(1101,954869784503271508),(1102,963876983758012502),(1104,36573843380489414056116280),(1105,1139516821147672730),(1110,314470926117842338263599636521),(1111,2454429084098647435457914175037465),(1113,995399983804268701),(1114,1058466322244468931),(1115,927837191958413456),(1116,1711436583582269469),(1117,11363649248705603084329),(1118,972895730032459922),(1119,76775054691294352141205650),(1121,542282723722092895856640573584),(1124,13134550210372683980836),(1125,64987105432682055070892176),(1126,7600842271575050961040),(1127,68010305569549354142023824),(1129,986407080079646870),(1131,93091900251240875556249641),(1132,18776927656597554358921924727409786884),(1134,113262516822174),(1136,633902377031177381451582865554),(1137,240188780772717486579781115933),(1139,927837191354384408),(1140,9187311813598091051032),(1142,1589821251902939156),(1143,963872037365030952),(1145,923340188796805266),(1147,4612172440176251281428),(1149,37783101282013821784203305),(1151,1117015867252736089),(1153,120960977592474),(1155,110514274582674),(1157,968378385838825619),(1159,131957099831405),(1161,136347026006057),(1163,65289853509024612403929224),(1165,1117015866313211993),(1167,1004420374849577106),(1169,72846082657525255842046112),(1171,9371954918370892693679),(1173,102266796236858),(1175,107603769945603031427776580),(1177,1004404981955256466),(1179,1116993324109987880),(1181,100063880609846),(1183,1004407182790541471),(1185,77076917053675704140742808),(1187,140203303362718),(1189,140200551702686),(1193,140200551833767),(1197,981897980142665818),(1348,1117015867253227609),(1349,864790092622274615),(1350,6715371514092491055158),(1351,7084369471803746623542),(1352,7084369445960928378933),(1353,972895730301067417),(1355,3121509),(1356,927841590474686518),(1357,82473237307413),(1358,14462598659850004201478),(1359,1582191371073917402547305542893572),(1360,986402131136774339),(1361,8265042120479133573189),(1362,122060287959241),(1363,1711436585125814325),(1364,14020088508101866037301),(1365,869299194237984922),(1366,1148538865957069002),(1367,1153061707239137439),(1368,1153061706769375391),(1369,1062978719374139562),(1370,93469629767717),(1371,131954818482281),(1372,3481957),(1373,999920078253678739),(1374,8264952076524132671509),(1375,11363460092572981239833),(1376,954869236425367636),(1377,109414226051216),(1378,3383659),(1379,3121515),(1380,4612167959117820338229),(1381,1630371791766331466),(1382,136902486597795),(1383,1630365194696564778),(1384,140201088499856),(1385,1342104578082299938),(1386,13134550210373489336356),(1387,11363757331797856657444),(1388,1121496924677259414),(1389,118211795820694),(1390,127557778874534),(1391,1607851594404790328),(1392,113945095817803035383988232),(1393,169328549208069),(1394,169336870731781),(1395,1711436584387829820),(1396,1148538315932745878),(1397,3383679),(1398,2924853),(1399,3416405),(1400,122060220833993),(1401,2793781),(1403,1607833451187699732),(1404,824258248953872534),(1405,1711436584656052269),(1406,75264524646595421894131848),(1407,1013431976647631002),(1408,1058467972921188506),(1409,1013431976379195542),(1410,986406529182982294),(1411,1148541614467752086),(1412,9408708773487305867414),(1413,869299193969549462),(1414,3416445),(1415,20771641885507237042620306820044333081),(1416,122060220686486),(1417,7121298996997744017558),(1418,1058466323385409690),(1419,1121500773102297238),(1420,1139515171880214682),(1421,1144042956669296749),(1422,1148557009375445182),(1423,3088705),(1424,3449209),(1425,999917878962102422),(1426,3088665),(1427,3416421),(1428,2924873),(1429,1013430327178879126),(1430,3416373),(1431,2629941),(1432,2454429082889943008314959898017817),(1434,100617462030486),(1435,1148521271623344282),(1436,869297544769233046),(1437,3121493),(1438,3121461),(1439,1148524020133961878),(1440,169882935853116),(1441,113945095673670252974342152),(1442,986392784549527699),(1443,118210990121110),(1444,13872496541113680330808),(1445,9408979006508049547318),(1446,11585118262331840045082),(1447,101167352062102),(1449,101167352012950),(1450,15348127970173423124512),(1451,9445818463005818880169),(1452,968391031161823382),(1453,1153061707239137463),(1454,693273021061307823869334331412),(1455,1144024264971460649),(1456,75263528310740760795472018),(1457,1715930838636208164),(1458,121510263562434),(1459,1121515617716535382),(1460,1121515610938540118),(1461,72846340920948936871837840),(1462,9445881505703416832144),(1463,9150553443889283211369),(1464,869299193969451174),(1465,104465886945430),(1466,9445602261634255159357),(1467,11363649259700249501721),(1468,1720444882952659003),(1469,32644723700696387932299305),(1470,32644834507272614469509145),(1471,57491281268285738268900803298793144324),(1472,1607835650412421188),(1473,1715922041469313092),(1474,32644834507274265884696596),(1475,196271215050844),(1476,4612194982366664163396),(1477,2292179710789748355117882213310489),(1478,11363577191111565156377),(1479,1711436585059000412),(1480,1711436584052072501),(1481,128656686538949),(1482,104466155257899),(1483,107598567391804996419493961),(1487,4612122914324849532953),(1488,106115624263849),(1489,837759151493054619),(1491,93090424327065744601022489),(1492,140200686051497),(1495,30528623955072463600427028),(1496,11806208971939237896224),(1497,13356298496661559017579),(1499,13134626778165701025860),(1500,1148520721598955670),(1501,1711436585059000380),(1502,12544240882069075992596),(1503,13134563722822712729677),(1504,12544222867670566150164),(1505,1711436585126076501),(1506,14020088504803331375164),(1507,31435797966662797806305316),(1509,111225344855152483302449200),(1510,13577312604388730871881),(1511,76473450434700799750308000),(1513,70730351792736862132076738),(1515,127556637876387),(1516,6641602579141110317219),(1518,106389051208818866430599248),(1519,12544240884268300673097),(1520,4612172457770585071684),(1521,77380661164108653364486198),(1522,13577312604388730609705),(1523,106389051217826615440973849),(1524,102762421346445566719729737),(1525,15532667476201741656105),(1526,37783101282031965873807433),(1527,693275741697858330437659836436),(1529,1148524020133863590),(1530,1715904447135522836),(1531,8302003213204337139848),(1532,30528513220557679190515753),(1534,106389641527147773230243913),(1535,106389641527148872808964169),(1536,11363577186163292930073),(1537,106389051217826615239647257),(1539,13134568226422339837993),(1540,968391031162069145),(1541,68623586047581057877507917969444880388),(1542,1711436584052023349),(1544,3121505),(1545,309514329740872988888255602720),(1546,999917328065355935),(1548,9150512897751291920504),(1551,9482775010346798940352),(1552,209464213725226),(1553,13134590746069945851940),(1554,1153061707239055519),(1555,70730351788226115544768659),(1556,1711436585461702748),(1557,1148557008100139191),(1559,257522057127387094765193830441),(1560,257522056942901639629588832297),(1561,12544240887017348177993),(1562,8633941019887496151101),(1563,3481969),(1564,106115154305177),(1565,116561924382917),(1566,13872496536163998695449),(1567,12544222869869724082244),(1569,9371950397727291424942),(1570,104465886896278),(1571,14362787961),(1572,117660226895927),(1573,117660227911738),(1574,17047404726),(1575,13577312604388529283113),(1576,104465954169001),(1577,4612194984565888647228),(1578,4612194984565888483376),(1579,9445854480807251869865),(1580,4612194982366663901232),(1581,123156108107928),(1582,1058450378654703779),(1583,1153061707440644286),(1584,9298082356639026282652),(1585,116560447070292),(1586,1711436585126076507),(1587,855787295844130979),(1588,116560313409685),(1589,1153058407294771353),(1590,6973432271945287401520),(1591,117661971939383),(1592,77379480572492335677833375),(1593,981901275388715101),(1594,1711436585461702716),(1595,11363757330148387692569),(1596,1058450378654703789),(1597,77380144799411771899748512),(1598,1004407183126257823),(1599,77378373754336014710841499),(1600,65289410679062857581273236),(1601,8892344071655152599094),(1602,42540326459839134726127979785744875713),(1603,76170591772478738653487284),(1604,96717644530288698296016921),(1605,864791192536604731),(1606,8634085152667758051421),(1607,9372026982010700906678),(1608,122609439637699),(1609,11745394851),(1610,1144006672785547369),(1611,732897077100240021768232009753),(1612,139650191573113),(1613,1053942376752324662),(1614,1116999372430917778),(1615,2292152470062705267505270049783812),(1616,8855301938875063902272),(1617,96718677547955176495046704),(1618,9408843898519362584720),(1619,9150593986731625611357),(1620,1144037465285902431),(1621,11363649248705535975465),(1622,819754099503210553),(1623,864790095776915513),(1624,2842965),(1625,140202094706774),(1626,8265123247402617921620),(1627,8043744285420178628660),(1628,12544240887017079742541),(1629,14362337380),(1630,17047404644),(1631,117661972291668),(1632,139652339761236),(1633,117659824807988),(1634,1008926177660534879),(1635,99139296414993015154343943),(1636,123875410563966681466545386598760192196612),(1637,21103076649220553042591711637287256068),(1638,13577312602188096593961),(1639,96718234826099056934559785),(1640,1008922878186037335),(1641,1589821251902939204),(1642,8855491107651666583633),(1643,11363487114170745593897),(1644,11363460092572981370921),(1645,968378385838825625),(1646,968380035508920473),(1647,792315779695403474408115183657),(1648,11363937509868415967285),(1649,12987449133546267705432),(1650,11363865421487649783861),(1651,999917878961954969),(1652,999917329071923353),(1654,54504960150233189029299359746003116057),(1655,6198790602642570936341),(1656,12544222869869589602329),(1657,106389641527148872808865817),(1658,7140002437647005208856540536709144),(1659,13134536690777708634148),(1660,29319845709401078253256729),(1661,1116958683990401093),(1662,11363739317399145783337),(1663,107598382910851808959569961),(1664,812120101089506725772176728089),(1665,918838240383246480),(1666,1062978718233223331),(1667,11363577187812761837597),(1668,1445688469493293076),(1669,240186059693386569398882836505),(1670,4103490942106170476096868983563015182843166724),(1671,864760954154901563),(1672,954870333856481429),(1673,1630365194696564810),(1674,118210990366873),(1675,27808540860932401333182484),(1676,1143983578141761573),(1677,9371810780636921716795),(1678,93096659623805182041038889),(1679,7121289991998452179101),(1680,693273021504043187489242030088),(1681,12544200349672429494291),(1682,11363577187812560371741),(1683,534854781291855223646099546248),(1684,614080526323379183558149144696),(1685,510089935508051612032952303656),(1686,450407246569324568),(1687,927840490963058740),(1688,792319407653467451461401509913),(1689,792320013149539043741067051033),(1690,14020939695025891532845),(1691,11363446580124026429460),(1692,10920940896787183771655),(1693,120960977551519),(1694,756671265435885608),(1695,812120101089475198925517692953),(1696,12765583799854018551837),(1697,96717644530288698228908057),(1698,96718751479049958145302553),(1699,9150553443892102054008),(1700,128106796474565),(1701,96718751551107552183230505),(1702,136904097587401),(1703,29319587364915352709799961),(1704,309514329740872988889262284853),(1705,11363577188362316226585),(1706,4612172442925030350868),(1707,7379454296350136082472),(1708,1008875043591921760),(1709,96717644530288697490612249),(1710,194072191795292),(1711,12544673232581575762005),(1712,1711436585461309485),(1713,123709958054089),(1714,1116998264529788969),(1715,13134590746069945851972),(1717,1947311891813782304171306845863940),(1718,1896074823731028004),(1719,113643491664803269873958937),(1720,202317723664401),(1722,11363577184513220182041),(1724,13134590746069744132137),(1725,96718234826099057001693231),(1726,1715923141249425482),(1727,1116961435118608493),(1728,13577366650333038420048),(1729,1080967826297438376),(1730,16710926420),(1731,1134975281523138629),(1734,15532721495754548740121),(1735,11363464596172608577555),(1736,1121496923871936648),(1737,819740354534367378),(1738,1148541614467588286),(1739,309512516130751096919064748057),(1740,1121500773102297254),(1741,1711436584655953965),(1743,8265069193209423577184),(1744,1148521271623344298),(1745,1004408280825692312),(1746,3023205),(1747,13171484234766919147561),(1748,4169450604948015816745),(1749,15532644956004581548073),(1750,34156139369263088542589001),(1751,104466155413658),(1752,12544200349122673680409),(1753,77380144799410672119652512),(1754,72846340934460285912662152),(1755,26599504284292136235868180),(1756,26297272829388478942191641),(1757,12544177830023884349465),(1758,12544222869319833788441),(1759,75264524574546076341141640),(1760,13134568226422339837997),(1761,12544348970109601751060),(1762,1008928924963709084),(1763,4543811930510723900533779375227016),(1764,7084410014100092207259),(1765,14020088499304699224117),(1766,990912328102273171),(1767,13134590746069744394313),(1768,14020088508102268952661),(1769,16783227622449898147299546207893897220),(1770,14056711752231344865312),(1771,72542707243241762160746597),(1772,12581116359116990382112),(1773,240188780772721990179408486425),(1774,240188780772717486579781115929),(1775,1711436585126027349),(1776,96716463925156082222473253),(1777,230905831325756),(1778,309515538334565629152750641193),(1779,37782510914146418796437529),(1780,37783101309053563638030404),(1781,1703910589310370787994355133186052),(1782,11363757335096391540756),(1783,1711436584656273485),(1784,13134644789265474297892),(1786,10293625490892744949764),(1787,96718677547956825762431021),(1788,1058467972988494019),(1789,1711436585125814331),(1791,37783101295547713162223689),(1794,111225344837134234891591721),(1795,1153061707440677054),(1796,999917328266371222),(1797,131953275011240),(1800,1139516821349032106),(1801,1711436583985127484),(1803,75263934175139728844816520),(1804,1711436585125978189),(1807,13134536690777708732457),(1808,9187564034978299257016),(1811,1121502970715979860),(1812,623979815249778180857082904730),(1815,1144019871287656606),(1816,68009198652322638539915417),(1818,3121473),(1819,176480005750844),(1820,37782916652445147639250992),(1821,37783101313563758791401513),(1824,963866537726501010),(1826,1013430327111508121),(1828,968380035307593881),(1829,1080969476504428716),(1830,8191322751511396016295),(1831,120960977592522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475908,get4 s2475908 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475908 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34005800f1125 0xb8c47d42fd807a 0x36144d189f11472 0x233416443cb8dfe) (w 0x251c00588dd0e46 0xf41dd83bd0dbe 0x251e5f689d6918f 0x365a4a7c2e317f1)) (q (w 0x25f44ee82e50a4e 0x266c2308c6b0b22 0x373c6558acb13ae 0x229c43387ff10ea) (w 0x27546258aa9114a 0x27945f183b90306 0x1d2c3a78a9913c6 0x1b7c37086d50d96))) (q (q (w 0x231c4f089d9136e 0x1bfc0a387150a0e 0x29c6c948c78e02 0x27e0b8809e92af) (w 0x325a0b8c3eb0811 0x14cc26444098cda 0x257e1718cd68993 0x7e24b1c2f31661)) (q (w 0x7c01341f9803e 0x1876332861c804f 0x36b24b3c65d1bfd 0x1a846e0496b8cba) (w 0x258e2a1896292df 0x18724b9c6971b51 0x31cc397461d85d2 0xdc01a82cc92ef)))) (q (q (q (w 0x3294006800b1532 0x22da54ac03d0c1a 0x3bc28b48b7807a 0x2cc613988b695eb) (w 0x1454599c1871585 0xf42a885f90a2e 0x10625a8c75d18be 0x2e6622d845d0932)) (q (w 0x34007800b10f9 0x10a428a487d807a 0x2e6e18b83de8853 0xe025cec1891661) (w 0xb945f74ba582ca 0x7a41624bab8176 0x2ed629b8dda975b 0x17425e4c0e50a2d))) (q (q (w 0x16442c4815d093a 0x124c2734bd186f6 0x126c2e84bd5895e 0x2f542c8858902ba) (w 0x2f8e114832e97b7 0x1126224844b0945 0x31cc519859d14a1 0xf2e1e58a068897)) (q (w 0x2fbe01e800b1199 0x19742028533087d 0x272c5c88a12887f 0x271c5c88a0e97e3) (w 0x1cbc5f88bfb8d4e 0xb6c1c28d3097e3 0x26dc4bd89b9180b 0x2ccc3a84c0f9376))))) (q (q (q (q (w 0x29c09f4c17807a 0x27f435389f89837 0x30b602f85d0983b 0x16442c4815d027d) (w 0xf2e37f83ca9883 0x31ce16882e31335 0x325e4fc81cf1339 0x30445eec52117b9)) (q (w 0x130c5ed89c318ca 0x168c30a89c70d4e 0x273c4e586ff137e 0x46266bc7010dfa) (w 0x1c5406a897b11d2 0x1884285818f01f2 0x195416248e98156 0x1c543a889b70e3e))) (q (q (w 0x11ea675c701118e 0x174c6754d69892e 0x33ae380871113a2 0x23a407c856b12f5) (w 0x107467586210a16 0x26f429084f30f6e 0x27043cb8c3f080a 0x26fc37e89cf0b46)) (q (w 0x1ede38089c70dfe 0x1d6c474c8c70ea1 0x33ae36a89c8987f 0x11544de84051bd2) (w 0x335c474871b0e3a 0x168c4e38c3f1396 0x26fc29086fd139e 0x115261fc6ff0e02)))) (q (q (q (w 0x34ba66bc67b0aca 0x13042ff8d738dc2 0x362638889d09aef 0x270a6bbc7011aee) (w 0x26fc2c9859d0b12 0x1c0437e89cf0dfe 0x270c2f789c09b17 0x364e4e2859d1aee)) (q (w 0x10144b38d9d9712 0x26fc32c8675137a 0x271c37e89cf0dfe 0x19746ce4da98e02) (w 0x1bfc4df840512ce 0x1c044e386fd139e 0x2d446bb89c09b3b 0x186c0aa4dad8e02))) (q (q (w 0x4b40598d410692 0x202c3c28ad308d2 0x97464f8a9d0fe2 0xffc0dc823d098e) (w 0x2efc32386e70dd2 0x219c454869d1712 0x227c3e78c37114a 0x229c43a8acf1596)) (q (w 0x30fa0aac5a3171e 0x35344e087b71abe 0x22944208967137a 0x168c5c788a910be) (w 0x27144e386ff137e 0x186e38086fd139e 0x27443888d4d1381 0x27144b389bd0c36)))))) (q (q (q (q (q (w 0x1bf44e786ff137e 0x330a30dc701138e 0x274430d8565154a 0x118456547b78e02) (w 0x218c5c48ac51b16 0x26f42028dcf0cba 0x273c37f89bf0f6e 0x1ede38089c70dfa)) (q (w 0x12ec2c581831a5d 0x164c2ce8d8b1386 0x1bf44e786ff137e 0x27023f8c2750e02) (w 0x1edc5a8875d11d2 0x26e230dc7010c36 0x270c10b8b7f066e 0x1f3c3048185159e))) (q (q (w 0x229c44f8d2f10ea 0x27142d18b8f0dc2 0x271c47c874f1b5a 0x24f446086ff137e) (w 0x174c38086fd139e 0x18423dbc61b0982 0x26f421689c11aee 0x1fc1398d9d0cae)) (q (w 0x13043db86e31b52 0x1a1438086e50c36 0x35dc2fd89c08c37 0x302c4e147b78e02) (w 0x270419b86051372 0x21d43448711042e 0x168c5c788a7113e 0x62c0c287b7138a)))) (q (q (q (w 0x230437f89bf11f2 0x273c4e3869d127a 0x1ede2e987010dfa 0x1bfc4df85a31b25) (w 0x202e38086fd139e 0x13043db86cf1a5d 0x2744380861b1396 0x154428a47b78e02)) (q (w 0x186c36789ca9183 0x4e405448e98e02 0x14cc5c14ad381d6 0x273c34e85a30e5e) (w 0x26fc4de84050dfa 0x2dfe38089c70dfe 0x164c29d8b83171d 0x5ec072863912f6))) (q (q (w 0x1b342a88d2f0a2e 0x23a43db86fd139e 0x271c37f89bf080a 0x1c0430d89cb0ede) (w 0x271438089d11986 0x353438089bd16fe 0x1c044e88cc30f6e 0x1c0430d89cb0d96)) (q (w 0x1ede32e8b888c37 0x2722474c713136d 0x1c045bfc61b0d86 0x6240c582c69707) (w 0x34bc13a82c4987f 0x26641838c3f1662 0x2fc44538c37189e 0x271c5c189cb0d4e))))) (q (q (q (q (w 0x130440586fd139e 0x2742405c7011376 0x2e0e4db87130daa 0x1c0430d89c91016) (w 0x2fc61818c3e9017 0x1b64697880b1706 0x1c0430d89c90982 0x4e462280789017)) (q (w 0x162c23c81811707 0x164c2ce8d8b1386 0x1bf44e786ff137e 0x202c380861b1392) (w 0x35de1838c509abf 0x18d26c9c4e50c69 0x2fb26cec7210e36 0x186c6754da98a46))) (q (q (w 0x33ae3808d890e02 0x202c3ae87f10ea1 0x1bf44e785a3138a 0x362638086ff137e) (w 0x1fc46978d5f11d1 0x186c4e484770db2 0x1bf44e7859d1386 0x202c6c586ff137e)) (q (w 0x186e3808d8913a2 0x101437e8b89139d 0x271c32e86ff137e 0x26f42d187f18e02) (w 0x26fc2a88555138a 0x273c67589c10dfe 0x26f2474c7010dfa 0x23a4552861b0fe2)))) (q (q (q (w 0x1c0467589c11016 0x1fc618c8c808c37 0x272a405cb3b0e5d 0x186e380861b16fe) (w 0x1e2474c1870151 0x19fc37d4b7f81d6 0x33ae38789b68cff 0xf326afc1ad0c79)) (q (w 0x273213fc35104fe 0x34ba675c61b19d6 0x33ac1de83bb0dbe 0xef41dd8d2e99d7) (w 0x362e17089b69b13 0x2734675870b13a1 0x4d419a4ceb8c36 0x62c0c1858a9b5b))) (q (q (w 0x306e0c08c1a9b83 0xb3436f80ef1ae5 0x26dc4e089d103da 0x33ac387870d0e16) (w 0x3ca6b9c61b139a 0x1fc04184370026 0x37ce07682cc9bb7 0x1eaa56ec67915b9)) (q (w 0x1e8c3c280b3024a 0xc543b880068f57 0x2c0078812800f 0x8c26fec03d001a) (w 0x163a118c69304de 0x17140324dff8b6e 0x31f22e0c03d0b82 0x57460d45c58316))))))) (q (q (q (q (q (q (w 0x1644574858918fb 0x1b9a701c4bb1c03 0x1af634c8c290d7a 0xf41648b330cad) (w 0xf40078d2a9667 0x14742ab80f09a57 0x15ac0224e0d8a2a 0xf433a845908aa)) (q (w 0x38562d18b8e9c1f 0x340a70dce351bf5 0x126c2724d03807a 0xb3270ec6390c7a) (w 0x257c3d14e239662 0x181c3048c1892bf 0x3c6944c19807a 0x2b740234d29807a))) (q (q (w 0x772105c03d0416 0x1c3c0f24e2584aa 0x16ec2db806483cb 0x4d403245b7807a) (w 0xf41978331044e 0x29c437e8a6e8b77 0x19601e80649c57 0x11a561c03d1585)) (q (w 0xf40224047807a 0x2b4601e8ad0808b 0xdc22dfc03d0b7d 0xf45b64371807a) (w 0x2dae01e8b6a96db 0x17221ebc03d07ad 0xf465245c9807a 0x3e01e800e994b)))) (q (q (q (w 0x32005c03d0015 0xf4461400d807a 0x232e01e88ca9187 0x233a466c03d1199) (w 0xf41bb48cf807a 0x1601e800486ef 0x378201ec4c10015 0xe7c1624de1848e)) (q (w 0x2eec34e8c209c5b 0x38ce23187ae9777 0xda61b4836700c9 0x38f61ae835b00c9) (w 0x70c0eb88651381 0x390e10b81c09c7f 0x356a115c22b0019 0x2c345734d5b8502))) (q (q (w 0x10146698bdc9c8f 0x368c31a4e518b2a 0xb844ea4da38c7e 0xb744be42e185e6) (w 0x317a729c2e11302 0xd9c63c4e558eae 0x2cbe59782a498f3 0x162409a847300c9)) (q (w 0xdac0324e578b16 0xc0459c436d86da 0x996132829c9cb3 0x396e4ef8547188d) (w 0x336c178839f1431 0x39761678a4f136a 0x22da0ecc1d90569 0x38c72fc1f30dbe))))) (q (q (q (q (w 0x39861da8095058e 0x4cc6e34e6385f6 0x147405480490aa6 0x39c0618d150a32) (w 0x7cc465839f03da 0x24c17d8cdb0766 0xfd42ca88a08267 0x154c648866d14d2)) (q (w 0x146428e8a2d0a3e 0x28fc09988511a2a 0x39744da8a5d16b2 0xecc46e88c31196) (w 0x39c0f981ed03e2 0x398c5278cdb0126 0x4ce17d870b0e1a 0x106c324847f004d))) (q (q (w 0x15fc6a0812d14e6 0x20f442187cf1572 0x29741fa859509e2 0x29a446e88c31922) (w 0x154c2e9818b0cda 0x147451f8a2d0a3e 0x10cc5ac8d150a32 0x39c498897507ce)) (q (w 0x26d40f9870d149e 0x50a450c70b03da 0x230c1e081a98352 0x2a40248183022a) (w 0x228401b80c31a2a 0x39c0f981ed03e2 0x293c5018cdb0126 0x4cc17d870b0e1a)))) (q (q (q (w 0xb244a982c68267 0x2c7e58f871892a7 0x254a648cca50a39 0x2fba4a9c13305f6) (w 0xb12652c6df0dc2 0x32926e3c1f30776 0x4cc4a98e5d81c6 0x254e2ce87e88267)) (q (w 0xbd401d8b430e31 0x1ee63dc88aa9687 0xec38c8b2501f9 0x2c346324b2585ea) (w 0x399622587329cc7 0x84c1088251053d 0x34c472388169ccf 0x2c7c6ad4d31867e))) (q (q (w 0x14726adc5430cd2 0xb32723c1f31196 0x5a72fcca51cbe 0x34ac00688e71ab6) (w 0x32446cf800b05fa 0xb3c56186df0d96 0x4cc4a582c915f2 0x2cfc72f83bb0706)) (q (w 0x3444e494b994a 0x292257cc00f0016 0x2cd44d28d5b0d96 0x261c5048a4305e6) (w 0x2cfc099870d1296 0x252e72f8383194a 0xe259fc6df0019 0x356e21984350016)))))) (q (q (q (q (q (w 0x32942fc8b3f0a3a 0x252e4a58e5f0776 0x252c734c6df15f1 0x252e3868e5f0776) (w 0x2eca72fc2f918a1 0xcfc44089f310e2 0xa0462a86e90672 0x32cc52486690d32)) (q (w 0x397c4d2870d0d96 0x2ece386894b077a 0x94415a87070199 0xf6c3b1826500be) (w 0x11e41184c5587be 0x2b9c34a8a471482 0x223c586873118ea 0x1d9447f8a430e32))) (q (q (w 0x2924132866907c6 0x261c4d282f50e2e 0xdac1ac86cb0e1a 0x7c401a8c550672) (w 0xbdc074817b058a 0x4cc5d98a091616 0x252c1de870d1cbe 0xdae05c8c9e84cb)) (q (w 0x1c3413287051499 0x3bc32a851c84cb 0x3bc16688ff8c1a 0x9964a583bd04ca) (w 0x252e36686cf17dd 0x2ece36c86d717dd 0x30f262ac4cf14d1 0x1c1c51f840515c2)))) (q (q (q (w 0x107417a8ae194e6 0x28b401d866d0a8a 0x39ae72f89b5085a 0x2b86336803b15c1) (w 0x2a0448781070e31 0xbdc4a58bb31432 0x325453989b5058a 0x9a083ca871cbe)) (q (w 0x2d0c20180b9015e 0x1c644478b27164a 0x1b5c53d40b985ea 0x28b42a78a691c2a) (w 0x1c644478b0d0172 0x24c44ba870d149e 0x29cc099899705ea 0xf9c28f82650e16))) (q (q (w 0x7cc0f88bef10a2 0x28fc543810703c2 0x325438387050a3e 0x35407780ed0a2a) (w 0x26d417a8e6b0a3a 0x293c09989971cbe 0x2e638582650e1a 0x1472735c1f110a1)) (q (w 0x346ad4e6d9296 0xe9c5f782c89cdf 0x39c61d488dd05ee 0x1ba410d83490505) (w 0x2b3c69a87310d36 0x2b1440488a71102 0x2a1c4318ab9164e 0xfcc1fa8705176e))))) (q (q (q (q (w 0x28b41e3897511d6 0x1a6e3858a730d2e 0x82c0e082930469 0x29ec34d807d03ae) (w 0x2ccc32c8bb30976 0x7b459a80ed15ba 0xe9c1c18133136a 0x2a041cf8a031ce2)) (q (w 0x2e417b83a91cda 0x994385870d149e 0x191c10b8ab48527 0x2ecc53d8697159e) (w 0x21c459381f10592 0x39ce076851c8d37 0x145422884bb07e5 0x1c64447869b00fa))) (q (q (w 0x1a0c5788a3f0a7a 0x7dc7388e730e2e 0x19a4099899705ea 0xea47368a810526) (w 0x1c3452780b905ee 0xa4e132870b14e6 0xbdc1498e4d1665 0x1c2c1328a4f0172)) (q (w 0x2b7451642938e1a 0x223c6278c3d136a 0x29cc34d86971102 0x252c5d98a8114f6) (w 0x1c345278187057e 0xa4c50c82f30172 0x2f5c32c8133132e 0x1474385826503e2)))) (q (q (q (w 0x1c2c132870d149e 0x2c9c1fa8bb69c9b 0x39d625d888f07e6 0x2fbc53d871914e6) (w 0x2a0413a8bb30cb2 0xb0c4a5851f0cae 0x214428e8515030e 0xa4c50c82f31c9a)) (q (w 0x293c09989971ce6 0x2e438582650e1a 0x37c03784d28527 0x1e8402887c11076) (w 0x6da037c28104fa 0xf340ff80a3048e 0x3482037c03b00de 0x2b844da40a3832e))) (q (q (w 0x107442880ed166a 0x10b451685450866 0x10d47388a1905e6 0x2e43868a4f0526) (w 0x1c2c0998265132e 0x378413e820081bf 0x1e041fb80c0836f 0x2bc3838a3e8183)) (q (w 0x1e843c687bf0182 0x3fc2448197036e 0xec59284410886 0x24c44ba88eb0546) (w 0x1f3444a882b0f2a 0x1c6444c8799112e 0x82a060c2f30a8a 0x75c0c38bef04ce)))))))) (q (q (q (q (q (q (q (w 0x75e0f882f9166a 0x3413682b10381 0x1c34527843503ff 0x131453442478e16) (w 0x1f8c51f80711606 0x29cc12f81e5080a 0x293c0e18b430402 0x1c2c49889750e1a)) (q (w 0x22543ca803b036a 0x37d20f2c5450e32 0xca4191809f0296 0x280c0f281c1042e) (w 0xb24123816b0766 0x110c0db80d50912 0x20ac3cc80c10882 0x225444c87d70f2a))) (q (q (w 0x23ac3878719111e 0x151420e838312ea 0x6d47388a1905e6 0x75c4da803b03e2) (w 0x265c05c843501be 0xa4c2168a2d0266 0x994385870d149e 0x37c0eb89b50cda)) (q (w 0xa4c21a842d145a 0x1c3452781330172 0x28b204fc70b04ca 0x19643368bd7085a) (w 0x30613a800c8173 0x191a06fc4c10316 0x28640e186971b4e 0x2ecc17b8c9314f6)))) (q (q (q (w 0x3114162818917de 0x13045398a8101be 0x27c2168bd70ce2 0x1c3452780b903e2) (w 0x1a0a05cc70b04ca 0x37c62281891296 0x62c0ff414b97ae 0x10d428982cd0592)) (q (w 0x1c5c4da80b90296 0x7c404f870d149e 0x397a05cc70b04ca 0x2e604f80b901be) (w 0x52e005800f10a1 0x75e0c584c104ea 0x40424581511bd5 0x15cc0ce896309d6))) (q (q (w 0x25d4475871714d2 0x225c42f87cd0a3e 0x5465168997187a 0x99404f80b903ad) (w 0x26c0a841e58e16 0x1e6408080ff1762 0x2d0c44b88990f9a 0x28b4336803b187a)) (q (w 0x29a40ce851f05ea 0x32544b1409b932e 0x2b6c51f81518b2a 0x3c3028a5d0136) (w 0x28644678a690982 0x146458581e103e6 0x4cc4cb82a3059a 0x397c4da809f0ba6))))) (q (q (q (q (w 0x1c3452780b903ca 0x41a0ffc70b04ca 0x130400781f30e0a 0x26d417a8a690a86) (w 0x4cc4cb81e51cbe 0x1c2c13281ff0312 0x11841f94107813e 0x2edc689824787ea)) (q (w 0x2204433825f90e2 0x29cc34b8c4f1106 0x2ecc50c8a8114f6 0x7cc16282f71296) (w 0x26d408385f7001e 0x1c3452781e51cbe 0x7fc0c4870b04ca 0x54452e4107813e))) (q (q (w 0x13ca0a8c5d30c02 0x297405585951bb2 0x2c0c286050152 0x26c56d8a3f02a2) (w 0x147c50c8a69033a 0x2c2c0f081f3119e 0x21440768df30a32 0x79472f89b5020e)) (q (w 0x174c09989970546 0x1c3452780b9013e 0x225a04dc70b04ca 0x61461e80a900a6) (w 0x28644658a69033a 0xb3458581f3119e 0x1514219850d117a 0x10b4516803b0cda)))) (q (q (q (w 0x144c59a89b505ea 0x13bc2828a3e80a7 0x110408083f50156 0x225444b882b0f9a) (w 0x6744b18c3d0b26 0x87423541078a8a 0x129c3d0882f0f02 0xca42c0814507d6)) (q (w 0x50e24481210286 0x28fc0cb83f700dd 0x2ac0638b250202 0x6dc24481430152) (w 0x1f343cc84410886 0x1f5c3ec87951056 0x223c44a88971132 0x23ac387870d187a))) (q (q (w 0x151404c893112ea 0x280c17a803b0cda 0x29a42f7870b14ba 0x356c50c83b1020e) (w 0x14c1c1818b1ce2 0x26d4336803b05ea 0x10b445e8b35145a 0x10d428685130866)) (q (w 0x174c05c809b083a 0x9944cb8a4f013e 0x14e385870d0266 0x2df2037c8a11cd5) (w 0x12cc48b409b8d2e 0x373a04fcaf10a92 0x265c53d80bb15ee 0x101407380ef1766)))))) (q (q (q (q (q (w 0x31e5998ba08173 0x41e16480ed10a1 0x7b417f8673018d 0x4ce077894a818f) (w 0xc045fb8b4f0091 0x54607681439a2a 0x2d3a0dbc39f0661 0x17dc27241e585fe)) (q (w 0x1840b385170c7e 0x39c68a8553035a 0x37ca0ffc0cf01a2 0x39ca132c1f3074e) (w 0xea40058d5b0bee 0x594132829d07c2 0x794069805f02be 0x7fc00880ed02a2))) (q (q (w 0x29742f7858a83ff 0x1c644478aef1b86 0xbb429e81670cd2 0x7944cb80d3136a) (w 0x28fc4e880ed02a2 0x50a0a8cc690156 0x544067814381ce 0x14c0ff876d150e)) (q (w 0x1c2c540870d149e 0x7fe180886e82a3 0x67c0b7816d0141 0xfdc3d087dd0f02) (w 0x336426486250b42 0x217c27984f51a6e 0x223c44b8aef165a 0x7fc4da82eb0e32)))) (q (q (q (w 0x14c4e888eb0ba6 0x14d41e3893112ea 0x39c72c8a0301ee 0x286385870d149e) (w 0x5be2198b5310a1 0x199c26780a10a3a 0x34541808145145a 0x14c06780d101ce)) (q (w 0x1c2c51f870d149e 0x7e453940a18156 0x13d415482a702a6 0x2bbc59680cf89e6) (w 0xbac3348719111e 0x26407681e5136a 0x54453485350142 0x27443868a4f0156))) (q (q (w 0x2a04498897500a6 0x33a050c70b147e 0x6a2067c93112ea 0x12408381151186) (w 0x34541808e591872 0x99405480130022 0x29ca083c0ed03ca 0x223c0a8cb2d16ee)) (q (w 0x265c0a9c53d0e32 0x26d41758669020e 0x1c3452780ed03ca 0x41e385805313a2) (w 0x1c2c4e882eb02a5 0x1bc501415380a6 0xc0472c82c919b6 0x26d43348153132e))))) (q (q (q (q (w 0x1c2c3868a4f03ca 0x54e334815280df 0x2b7451680b914e5 0x14f40a989b503da) (w 0x293c03780e7132e 0x14c38589d10e1a 0x2a0451f80a1020e 0xc040b7406f8e16)) (q (w 0x2b0a050c0e716b2 0x1e0c54341078752 0x1414381859314e6 0x2c9422080ab07ea) (w 0x26d406a85110076 0x20ac0838b71059a 0x1c644478895161a 0x28b40f885450cce))) (q (q (w 0x1074219842d10a2 0x2844cb82ed1502 0x27443868a4f00de 0x1a0a083c0530e16) (w 0x12046b541538e2e 0x35bc37384a7016e 0x22544408d130552 0x2ae45938ac5100a)) (q (w 0x1a5c11c886310da 0x10e453981df1af2 0x25d447581c302a6 0x19644e882ed1502) (w 0x1e920b7c70b136a 0x121c6768245104a 0x30dc41586ef0d12 0x225426780b710e2)))) (q (q (q (w 0x1c645348b25111e 0x2bc428f8547145a 0x85c25284c10a2a 0x5bc64981c1119a) (w 0x23ac3868a4f136a 0x27441768a8112ea 0x2ecc53d865901aa 0x1a6c447416f8e16)) (q (w 0x2b745168a73187a 0x2f5c32c816f05fe 0x265c1768a8103e2 0x14c4e8806f0142) (w 0x1c3452780ef020e 0x39d461e416f8e16 0xe9c5168a73119a 0x195c32c8ba115ba))) (q (q (w 0x67e0778bb314f6 0x2f5424985ef08f9 0x103c04f891707e6 0x1140a98af10a92) (w 0x2a0432b8bb3033e 0x54e07780a1132e 0x208c26584250885 0x1e043c2882b0f42)) (q (w 0x2b444a81c50396 0x30f401d8b43016e 0x19a45168545164a 0x26d402284a5013e) (w 0x7840f981ed116e 0x5bc42883e702a6 0x25d447580d501de 0x265c1768a811262))))))) (q (q (q (q (q (q (w 0x1c34527806f0142 0x41c029870b13a2 0x72c0e7840a813f 0x75c0da878082a7) (w 0x90c05682cd0f42 0xa94154840903c2 0x66424781531686 0x110c312861f07d2)) (q (w 0x1e54415885f1a02 0x225444b84cf165a 0x30f401d8a69111e 0x151c2e989b50cce) (w 0x14740f28a2d0a3e 0x41c04f8adb0a32 0x2a04498897511d6 0x2844cb82ed09d6))) (q (q (w 0x27443868a4f00de 0x37ca04fc0530e16 0x54c5a181e103ae 0x189430f8199091e) (w 0x133c415885f088a 0xec5348895112e 0x265c28f8547187a 0x39cc5ac85190ba6)) (q (w 0x44275897511d6 0x3b456d8a2d0cce 0xbac540870d149e 0x14c38589d1136a) (w 0x2b668c8b428143 0x265c166854503c2 0x2846ad8c390752 0x79451689b50cce)))) (q (q (q (w 0x44076826515b6 0x293c540806f013e 0x14c38589d10e1a 0x265c2a280ac80df) (w 0x7840f988cb1872 0x28b4336805313a2 0x1c2c3868a4f085a 0xea41d38e6e813f)) (q (w 0x4cc16640a1886a 0x2e844da809f015b 0x1c2c3868a4f0142 0x3bc1d482cc813f) (w 0x54e367800c820f 0x1b3c0a5416f8d9a 0x293c083816f0d9a 0x41e037870b0e1a))) (q (q (w 0x39c5ac8ad5147d 0x2d0c4478997164e 0xbac3868a4f0e32 0x14c38589d1039e) (w 0x2cb45bb8a3e82df 0x1c64516888f15b6 0x293c5398c9502de 0x27444da82eb0e1a)) (q (w 0x146428f80530e16 0x22dc61c80ef132e 0x7840f981ed0d9a 0x293c037809f020e) (w 0x195a037c70b0e1a 0xc7c164409f9662 0x2b540f08a3f16b2 0x1c5c0fb81cf02de))))) (q (q (q (q (w 0x223c593870d149e 0x286417386610e32 0x14c38589d100de 0x2f5c0eb82cc820f) (w 0x37c0eb416f83da 0x14740f682cd01bf 0x41c4da870d149e 0x41e385851f14e6)) (q (w 0x22ba0b7c67902dd 0x28fc0b789b5192a 0x28b42ab8adb132e 0x293c28e8a73020e) (w 0x1bc50c82e70e1a 0x147c029870b13a2 0x2eac0a887c6820f 0x2bc42a78a3f14d2))) (q (q (w 0x147c385870d149e 0x151c0ce8a6882a3 0x2ec3e68a3f01fe 0xec38c8b25112e) (w 0x293c0a88a2d0cda 0x147c173870d0e16 0x1b9c2a38c5482a3 0x2e434b8c37147e)) (q (w 0x1c645408a7b112a 0x29cc32c86731766 0x7b456e8657145a 0x143c4cb8151136a) (w 0x41c06a80e701de 0x2864173870d149e 0x14c38589d100de 0x198453940b98a3e)))) (q (q (q (w 0x20645908719020f 0xa120a8c2e70e16 0x8ec12e84010cce 0x223c19184f50e32) (w 0x200c59688090f2e 0x28fc05d82a70ff6 0xf3c53481970a8e 0xcec0a883cd1a86)) (q (w 0xe0c4cb85c91406 0x7b45a782cd060a 0xb9c4ba88eb03ee 0x14c4e8806f1432) (w 0x10b451685110a3e 0x1c2c3868a4f0172 0x5be68e8a0282a3 0x2cb428882cd0b92))) (q (q (w 0x26d43368719111e 0x2864173842d145a 0x2a20cbc51f13a2 0x17240c18a0319ca) (w 0x42409b816e833f 0x21440cf82c7063e 0x65c0f981f11196 0x19b438c888f165a)) (q (w 0x14445168151136a 0x147c05c8433085a 0xb9c3868a4f0e2e 0x1c2c4e8806f1432) (w 0x33c51f40b980a6 0x223c0628aef165a 0x14fc38c831f0156 0x19b404c82c70152)))))) (q (q (q (q (q (w 0x21440c5818514d2 0x7c446588cf136a 0xb9c38b81f303da 0x14c4e8806f1432) (w 0x10b451684330a2e 0x1c3452780b90a32 0x2a6c19240998e16 0xec4501833b054e)) (q (w 0x702067c3830016 0xec41368a0319c2 0x12408b4109801a 0x19641074151860a) (w 0x265c023831f187a 0xf3c055818f02a2 0x2c8440b82a70386 0x20343eb833b10ca))) (q (q (w 0xec413380cf1406 0x1c5c0848d5b10a2 0x27440378a1905ce 0x10b4516843500a6) (w 0xb340c583830592 0x145c28c84330132 0x1c343858a4f0172 0x5be1a783ce819f)) (q (w 0x544381818f150e 0x1f6c464878082a3 0x5b409681a114e6 0x70c19283cf0252) (w 0x9b450181c10676 0x21440da800d0762 0x391452e8151018a 0x14fc4cb8a3f14d2)))) (q (q (q (w 0x41c38c8c3d0a72 0x2ae44048817111e 0x33c40087fb165a 0xb2416683830316) (w 0x10cc2168a2d0132 0x293c28c8517086a 0xb9c49888eb0e1a 0x1c2c4e8806f1432)) (q (w 0x214204cc0b900a6 0x31621a84330212 0x2cb406280df0a29 0x2ccc32c8719111e) (w 0x3b407782e7057e 0x344c1238850818b 0x81c5398c93176e 0x14c38b82c5063e))) (q (q (w 0x29ec32b80e700de 0x14542608bef1766 0x3b44a58a810172 0x1c34527809901de) (w 0x223c59388710e16 0xb9c32b86590e32 0x286405c8099018a 0x293c02989d100de)) (q (w 0x29ca062c70b0e1a 0x324c53d81c31846 0x1c644478b271766 0x21443678a810cce) (w 0x31421a843317de 0x1bc50c82e70a8a 0x265c077805313a2 0x1c3452780ed01ce))))) (q (q (q (q (w 0xb12062c0990e16 0x2b7428a831f01be 0x1c5c0628a2d085a 0x39c05c806f00a6) (w 0x264385870d149e 0x22dc260851480df 0x3bc03781f31196 0x1c3452780b90132)) (q (w 0xef402d406f8e16 0x14f429c898280b7 0x2e665282cc8133 0x182c00540c580b6) (w 0x2b7c5cb40cf9ce6 0x20c442780170a3e 0x1d3c007851b109a 0x196433986df194a))) (q (q (w 0x356c36a80cf0cae 0x1bc02d80c50776 0x3bc65240cf83da 0x41e219803881bf) (w 0x16c084c6e1167d 0x33e03780cf03da 0xb2a0a8cba900dd 0x39a20cbc3bd01c6)) (q (w 0x67e386806f0776 0xce419d8b3713e5 0x1c644478b2d054e 0x2e20d0ca490cce) (w 0x33c0f6806f033e 0x2ec36581a08173 0xb340c080e3130e 0x54450480b9077a)))) (q (q (q (w 0x1c340678a1d0a72 0x2b7205cc1ed00de 0x3a416640cf83da 0x2d245244151877a) (w 0x1f3452688970eaa 0x67e29e8bab173e 0x29120d0c6991aa9 0x1c343ab8a43033e)) (q (w 0x28240d08a4d182e 0x261c05d865716e2 0x32cc06a818901c6 0x2be41de86cb1492) (w 0x7b433c86df0dc2 0x1bc38680b9019e 0x1b8457c83bd059a 0x7b405c80cf0dbe))) (q (q (w 0x260205cc06f0e1a 0x67e0f68ba90b9a 0x7b40cf8bf31411 0x2e416782e705da) (w 0x14c6b9806f0e1a 0x67e0298d728173 0x356c06f874f0a39 0x7b402d80c50776)) (q (w 0x3160f6805b0212 0x371c62288ef01e5 0x6a6008807f0776 0x229410b8ab51ad9) (w 0x1a5c1a78aa91776 0x29343ab88e0836b 0x1bc522865b036a 0x305a0ebc0110e1a))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c65981d70efe 0x1c0c0f686cb1492 0x1c345d08a09145e 0x7dc62888ef123e) (w 0x1bc05c819f018a 0x6d452341d78022 0x2f5c36a8659148a 0x29245d08a0903ae)) (q (w 0x1c0c52681ed0d96 0x67c062870d145e 0xc8a0dac06f0172 0x1ffc4048e3f1c86) (w 0x291455488a5113e 0xeac4f98a090676 0x29240da8383076a 0x1c0c52681ed0d96))) (q (q (w 0x67c062870d145e 0x39a20dac06f0172 0x6d416681d7877a 0x3140f681f70352) (w 0x75a0d4c70d00de 0x1bc062870d0776 0x29145878a1c836b 0x75e17386590cf2)) (q (w 0x2c8450e86671879 0x54403c88a5084e 0x195c6598ad118ea 0x3144477898703ae) (w 0x7dc173834f036a 0x7b43658a490352 0x1c345178703149a 0x1bc05c819f018a)))) (q (q (q (w 0x3140f68bf31412 0x65a05cc70d00de 0xef400740c5860a 0xc04165419f8776) (w 0x6d63dd83248353 0x2a9a0ebc34500ae 0x19a458f41e5914e 0x207400b8cdf0a3e)) (q (w 0x2cfc00582fd0a36 0x362406f8ac31bfa 0xe0c1da83bb077a 0x2d6c3a8819f195e) (w 0x41c28e419f8dbe 0x7fe3a580df188a 0x8ee73986551be5 0x8ec1dd83bd1ab5))) (q (q (w 0x67a11dc0111ce6 0x67e11d81ff0d96 0x182c370874f1529 0x7cc6f9419f833e) (w 0x16745c841ff8016 0x14c387819e8477 0x34320cfc0b900de 0x20144408d4119fa)) (q (w 0x218c4368b270f9e 0x29143348d790d2e 0x93c119424393e6 0x9160c283370b8a) (w 0x29045218c450486 0x174c30485ff0312 0x2704488895511a2 0x32cc05c89a500a6))))) (q (q (q (q (w 0x2be41de816b0daa 0x1c340cf86e10dbe 0x1a5c6d3424380de 0x282452282479af2) (w 0x2e44d280531382 0x1c340cf8a491966 0x1abc686426580de 0x22545868c370b52)) (q (w 0x30e42954267911e 0x293434c82670e32 0x234452182651856 0x2704175891112aa) (w 0x2e44d2866900a6 0x1b7c57c816b1966 0x2924121806f0dc2 0x38ea132c19f0e1a))) (q (q (w 0x293450482678d32 0x1d4413287570eca 0x32cc57c83bd0486 0x270403786df0dc2) (w 0x2694524866900a6 0x1b2c38680b9033e 0x182c45b405380de 0x2e638189e880df)) (q (w 0x2b6c306860b17dd 0x1834037419f95e2 0x1c6428f851480df 0x90e0298c471642) (w 0x1c3c02986cb13d5 0x4a466442658e16 0x1c4408839c850b 0xac635389e08527)))) (q (q (q (w 0x14c38586e113d5 0x1b544f142bf8e1e 0x1c2c4f58bb705e7 0x14fc38c888f164e) (w 0x14c13289e50cce 0x1a9c05c439d8e1e 0x26dc55389e88173 0x2e605c87070e06)) (q (w 0x145c21a80e517dd 0x2e44ec43e98a2a 0x223c586839d080a 0x279433389d50e32) (w 0x14fc387805304ca 0x259c38289e88173 0xb9c4db870713b2 0x275413289e50172))) (q (q (w 0x14c4f080530e1e 0x1a5c37440b98e1e 0x1c2c4f586d513c6 0x1c6444a8c370502) (w 0x2794334853505e2 0x2784387805304ca 0x2e44eb819f13b2 0x311c38589eb057e)) (q (w 0x1c3c029899b13aa 0x3ae075851c85cf 0x35bc4478b2704bd 0x3944be8e5313c2) (w 0x2b740f3888b1922 0x1b544f1826513ca 0x2a6430680eb05ce 0xafc38589eb0dbe)))))) (q (q (q (q (q (w 0x1c3c05c89d7085a 0xbca05cc053188e 0x27ac13289e51b9e 0x3ae029870b0e1e) (w 0x277c2fc8e5b0a29 0x311c385870f13d6 0x154c28a425f80a6 0x2ae444a87191ca6)) (q (w 0x27ac4ef85f901d6 0x27943338c470e16 0x97c4ec853904ca 0x278438780530172) (w 0x145462342e793ae 0xbcc2a782e685e7 0xb9e62380b913be 0x164c2ce858b13b9))) (q (q (w 0x32940b5815485e7 0x153c4ef86d513c6 0x255c1798bed13ae 0x147c47e8941118a) (w 0x2d2c4f489e10cb6 0x279438589eb05ce 0x275a1cecc4704ca 0x155c4ef83f792ce)) (q (w 0xe7428e44018aa6 0x2d2c4f489e10802 0x311c38589eb05ce 0x311c28a826513ca) (w 0xe765f689e085cf 0x14e413289e505e6 0x2a640c0842d13ae 0xafc62382e7086a)))) (q (q (q (w 0x2d2c05c89de85e7 0xbcc4f484019caa 0x2a6438589eb030e 0xafc62382e7086a) (w 0x27ac2008c4685e7 0x3ac4f044018e16 0x394c38c888f164e 0x275c29c866701d7)) (q (w 0x279462382e7085a 0x16741ce440984ca 0x10242a98b2b13ba 0x275c29c80b913be) (w 0xbcc62382e7085a 0x9944f2840113d2 0x168c26786bc873b 0x365436a89df13c6))) (q (q (w 0x27ac20089e9073a 0x9944f286670e16 0x311c173842d13ae 0x145c2a980ea873b) (w 0x10b44eb85390cce 0x277c13289e505e6 0x27ac1ce83af0172 0xb9c21a8a990e16)) (q (w 0x2a62075c2bf188e 0x2292173c60b0c1a 0x27741768c650486 0x13f4383858b136e) (w 0x255c4f489e10d4e 0x2e42a68b4b12fa 0x10d412f85150a3a 0x2bc44eb86671532))))) (q (q (q (q (w 0x27ac17380eb13b2 0x279462382bf0e16 0x199c5e640b984ca 0x1d941708c3c8487) (w 0x2c1c1f48c1712fa 0x90c4ef8e5b04be 0x22944538b21186e 0x276457889d70cce)) (q (w 0x1c2c4f582e701d6 0x9944f28c47057e 0x277c2cb89dc8487 0xebc1988d950276) (w 0x15c4ea833913a6 0x90c554872f0e62 0x1c1c4f489b70d4e 0x276413289e50e06))) (q (q (w 0x1c2c4f582e701d6 0x2e605c82bf188e 0x2782075c4611a25 0x14e029870f0172) (w 0x2e64818b930b1d 0x52a121c3a707c5 0x17ec2fb814b801a 0x73c17181fc84bf)) (q (w 0x184031837e84cb 0x60405380f4857f 0x61c0c0833681eb 0xb9e02989cc85c3) (w 0x14c4f387151495 0xdfe0298a8285e7 0x291c1cec5a31bd1 0x10065218a2f1492)))) (q (q (q (w 0x290c5178537130d 0x1484293898a8813 0x26142968a328817 0x105a204c4090816) (w 0x2edc523440b8cea 0x10965258a451492 0x110651f870b1475 0x110e543870b1505)) (q (w 0x297a222c1f11899 0x177c52f447d8b46 0x122e1cf8c4c890f 0x2992247cb9f1319) (w 0x393a262ca4b0bbe 0xe7453244c98976 0x28fa1ceca771476 0x29f2265ca690de6))) (q (q (w 0x132c527439d873a 0x28fc2908a4e8997 0x177c53144d394d2 0x2912277ca811492) (w 0x14c5424487890e 0x11f623e8a3489fb 0x143e22884470a29 0x272c5318d4f1321)) (q (w 0x342288c9fd1426 0x57e08d811d02be 0x28a4525852914c9 0x56409f45298a5e) (w 0x62c0c1858c8a57 0x14e64b98a148a5f 0x29f453789b114ee 0x1526195858e8a7f))))))) (q (q (q (q (q (q (w 0x163c3be832b0e81 0x1a5c53f432b8bde 0xee4006454d94f2 0x8a40e045cd876e) (w 0x14c38989e68cc3 0x2a12336c4fd0cd3 0x1c4c4f0469b9932 0x243c2a68a708d5f)) (q (w 0x1af61408a0e8a9b 0x1c2e4f287151491 0x3062648dc10181 0x28644978a971551) (w 0x132653989d11502 0x1c36507834f138d 0x1c3e22383ed082d 0x1df622784990835))) (q (q (w 0x105c20d801311e5 0x1e364978a868f07 0x29fa3cac90f0e61 0x1efe5388a791ace) (w 0x292a1cec39d1505 0x29429547c18e22 0x14c3e08a848a57 0x215a3edc6010f83)) (q (w 0x259c53447dd80a6 0x28fc5168a871502 0x1c4420047e394e6 0x2c47984188803) (w 0x20962c78811801e 0x163a42bc37b155a 0x19d43ed486586f6 0x1e0c40885891133)))) (q (q (q (w 0xdec297885710ca 0x17bc626481184ea 0x21965458a9090af 0x21944f382d11429) (w 0x228638a8af890cb 0x2ab454c8bef15d2 0xdec297870f076a 0x23160298d28915f)) (q (w 0x16243ed88c98016 0x2336457837b0a5e 0x233e40882750cde 0x290a470c37b0b11) (w 0x19d450e88eb8a66 0x132466087110802 0x18042f88701111a 0x19641cf840b001e))) (q (q (w 0x23841bd852f07ea 0x3132477c8af119a 0x23bc205800f0c02 0x22bc46688cf11c2) (w 0x9d4408837b0a5e 0x15262a487408817 0x4f4457c8bd117d 0xdec20b84510b1e)) (q (w 0x233e0ed8258919b 0x2334470c7db001d 0x9d429780c10ed2 0x102c2c485490e9a) (w 0x1f02466c81106f6 0x16242a4874d0656 0x22fc22888bc8657 0x180417948bf882e))))) (q (q (q (q (w 0x163c09e88bf001e 0x2334195839f0eda 0x1d3413a852f0182 0xdec20585890a92) (w 0x102c2a4871b1022 0x2e4a195c37b1022 0x15262c4840b8976 0xbca3a6c90f03ad)) (q (w 0x33aa408c3bb0dfe 0x218c4048707169a 0x213c418869d0c8a 0x3c0058dfd10fa) (w 0x152430386031022 0x196405c81210306 0xcac060838307ea 0x27fc0eb89cc9023))) (q (q (w 0x22fe1bf890f00a6 0x1f02466c5ef0f81 0x9d41e048ef8dfe 0x39b2479c8111b82) (w 0x10bc01c49039ab6 0x145c28a8bef01da 0x1f041d38902885f 0x12542c449039b82)) (q (w 0x240e481867b122f 0x24be6ad8bef0a31 0x19bc3e089638c02 0x18042a588c89517) (w 0x19bc3e04a91874e 0xe9c4818a8b1522 0x20441958dc10182 0x9d41e2490391e6)))) (q (q (q (w 0x240e4088dc11206 0x15a3a6c74d1399 0x2a0c53e89cd0d2e 0x2a2e53789ff14ee) (w 0x16340908707117d 0x10bc578854b092a 0x22fe1d38dc10706 0x22fc3e08675122d)) (q (w 0xe9c5488962917f 0x2a465948d00922f 0x26ac52f809114d9 0x325c4dc40919446) (w 0x370448b88ee952b 0x240c37f866d117e 0xcac060881111e6 0x1f2408c32b0e06))) (q (q (w 0x231245fcb9307de 0x23be37f87c10c02 0x52c479c71115f1 0xec41da88ee9207) (w 0x180c4508a9891df 0x38bc2c483b7155a 0x22fc2c48dc111de 0x204406080b9027a)) (q (w 0x1c4c54c432b8656 0x313430088ef8296 0xcac1d0839f074a 0x2e409e88bf0b12) (w 0xcae0608dc11022 0xe72408c083077d 0xcec192439d80a6 0x29ec34c8a80917f)))))) (q (q (q (q (q (w 0x2a6e19289fe922f 0x27fa55acc1b0b19 0x245c02b474d8e9a 0x245e5018a8713a2) (w 0x147428a855912ad 0x2c25c8dcc95bf 0x393c1bd88248973 0x20961bd852f04ea)) (q (w 0x8c2570c6d50655 0x12542c7813f00be 0x1f4479885095ef 0x2bdc228840f12c6) (w 0xcac4128dc115c2 0x1f0257bc2750182 0x2bda217c3c5085e 0x1bfc27f842f007a))) (q (q (w 0x3044128dc115c2 0x19d4462403d84ea 0x1304007841700fa 0x14bc6e6858904ea) (w 0x10be01e80c106f6 0x2b8427fc71110a1 0x1254228851b113a 0x2aec2c480350072)) (q (w 0xf419580c11bf2 0x163c19686928a5f 0x12e445e4825892a 0x214427f889c90a3) (w 0x3044128451081e 0x14bc13a84b90656 0x2b842178dc1007a 0x5740c1813e807b)))) (q (q (q (w 0x2c3439787be8183 0x1d3c2c8415d964e 0x1f04060c0130182 0x106c22886750a2a) (w 0x12741bd870f16ca 0x2264007432b807a 0x304195818b04ea 0x127420d8b6506f6)) (q (w 0x2e2453e40c1807a 0x1642195ca6f1506 0x10be04081831726 0x30620aec54d02b9) (w 0x20c1e244ff80a6 0x14be28a87c0878b 0x302195c0530655 0x283a060c03d0a02))) (q (q (w 0x26ea3a7c9f90fd2 0xc8a3dfc345067e 0x1e2412cc0d0f76 0x21460c381830152) (w 0x285244cc4c1001d 0x26c453e89cd04ce 0x23163b28d5e913b 0x149629e8525130d)) (q (w 0xf12570cc2913f5 0x30a44e443c58102 0x2c0e6068af79396 0x62c3008275001d) (w 0x2c7e2da8064961f 0x104a412c7bf1049 0x61c5f7441389f6 0x2ca63018514964b))))) (q (q (q (q (w 0x12746a483b505e6 0x2d0e01e80c10826 0x29345a4c71513d1 0x180400689629697) (w 0x146a4b1c3b30a2a 0x258c1e181870316 0x19b41d88d490f82 0x12740608b430826)) (q (w 0x62c2174413807a 0x2b6c3008bee885f 0xe7c336451b95e2 0x104e5a180c10826) (w 0x12744b1c6710835 0x2d0e01e8501007a 0x2d4e4f082d7138d 0x2d661db86df001d))) (q (q (w 0x2d643e08b0f0a29 0x104c1f680c1085e 0xf424e841b08a2 0x16440c58898961f) (w 0xfbc3498275065a 0x2c3c2dc832a96b3 0x164c1fa86591686 0x3042098b59007a)) (q (w 0x104e33a841a8183 0x1404060803d093a 0x303c4e2403d807a 0x1ccc5c78c348183) (w 0x2c09f474f8e9e 0x2d0e0e789ce961f 0x2d66500838b142d 0x125420a849d0b11)))) (q (q (q (w 0x27e25d8c671172f 0x151c5954bb79a1e 0x273434e8b7a97ab 0x28a44d88a83142a) (w 0x303e4ff8a6f14ee 0x18d2611c71313d1 0x2e3a227c451089e 0x29ec543878d152e)) (q (w 0x14dc51d478d94e6 0x1f0261eca651326 0x19b416681f31186 0x1846ff8c1b030a) (w 0x19c424a8415082e 0x230e5d886cb007a 0x14aa5d8c1f30599 0x1c445234c47830a))) (q (q (w 0x1624623858e98ab 0x248e0d38922988f 0x32464f6839113a5 0x19b21ceca890739) (w 0x3b43364c9583e2 0x143c3e04c978a32 0x29bc29c89b09933 0x306c28c87c08a73)) (q (w 0x10641bd80610b1e 0x332602b89c4995f 0x145266cc86505cd 0x1b8427f4cdf8bde) (w 0x14ba670c54909ff 0x32643414ce588a2 0xd40ef8c9299d7 0x146c60d80a700be)))))))) (q (q (q (q (q (q (w 0x6143e0870715b6 0x338465780b919d6 0x230c341844708a2 0x324e2808b648a37) (w 0x32645cb4caf99c2 0x7fc3364c99995e 0x18449987c10c02 0x2e433c8185082a)) (q (w 0x146c6578c991926 0x8c20ffc03d1926 0x18c3498d3b0456 0x1b5c5b2841906f6) (w 0x2b6c3028bb28457 0x1b543e042318a2a 0x111c11582310a37 0x7fc461868308a2))) (q (q (w 0x1b640c28b0e8463 0x10545cb8dff00c2 0x19e436b822b092a 0x8ae3538056830b) (w 0x272a461c13900f1 0x702587c9fd181a 0x6141184c9983aa 0xbb44be418583fe)) (q (w 0x9bc34941ff85ae 0xb5e1c28a068463 0x2762176c6bd1355 0x168c51742d785ae) (w 0x56c63f46939486 0x31fe1a789ec8d7b 0x149451785311309 0x28ec29389928a4b)))) (q (q (q (w 0x2e4a292c5251496 0x14c62c5858f0c0e 0x393a5c9c28904b1 0x8241f04caf88ee) (w 0x6042c642098df2 0x33860c0851c8df3 0x1be2262c4c51509 0x168c4f846f98312)) (q (w 0x280a675ca0113ee 0x29c01a4ced9a36 0x6ac60d858a99fb 0x143e2f7850e9a03) (w 0x2812686c6990dd1 0xb32687c9ef0716 0x1622081c2c50206 0x1fa45094d198bde))) (q (q (w 0x1cbc61a869913fa 0x38c5f747e98e66 0x1efc63f89b89a37 0x26e45c889ec98ff) (w 0x2ca268ec7330f7e 0x1d747034b298c9e 0x29fc2d18a629a43 0x35563498a4c9a6f)) (q (w 0x334450e88eb145d 0x334654b864491d7 0x357e33a86ff082d 0x2ad428b4185830a) (w 0x1ca41848da2956b 0x35ae1a28d529acf 0x359c6b7c1f30589 0x20c4934d67989a))))) (q (q (q (q (w 0x1be637c80f2924f 0xa0434c8c6d065d 0xbf442780170466 0x4ec0068d2b10fa) (w 0x1b7c2c686d50dc2 0x32636cdcd0be6 0x17d42c646618cc2 0x346428d4d898276)) (q (w 0x1d94636451b86f6 0x106403185f30c6a 0x1984159832e98db 0xace00681ef0452) (w 0x20c400b89731125 0x17c4159881d109e 0x19c41fa8779089e 0x17c42c4444f8cf2))) (q (q (w 0x362463381bd0cc2 0x8ca3bcc359065e 0xd64197877900f6 0x362428d8c6d089e) (w 0xf41bd8dcd0cb2 0x18c0c287050efa 0x105c33c86710832 0x2ca436a839c889f)) (q (w 0x19c4382844f07ea 0x1fc371439d882e 0x1804159444f8102 0x341422787c10a2a) (w 0x3734338839d0fba 0x105c0c2803d06f6 0x168c51b42b38e1e 0x105c33a82b2873b)))) (q (q (q (w 0xacc22884168567 0x1a7450842b396ca 0x1c1c159444f941e 0x146e11783368567) (w 0x28e2387c34f18e9 0x1dd464247799a6e 0x1ec03e86e29127 0x2d0e5a189b29653)) (q (w 0x308634c8c2118e9 0x1982636c2250381 0x321630387dd0ca2 0x198633081ef0019) (w 0x32142588d058fb6 0x373469d858903be 0x105c1bd80630cf2 0x32160c282b30832))) (q (q (w 0x1f7468cc6e10019 0x31b22a4c5490c0e 0x8941978255192a 0x4d4341841100ca) (w 0x314433644118172 0x2e5c2608661040e 0x152425884110cf2 0x321405c813b027a)) (q (w 0x341205cc185007a 0x1f7420a806303be 0xacc3398dcd0d96 0x19c45cb84951a76) (w 0x1cda05cc1850172 0x2a2103cabb0a2a 0x12e41bd81890a06 0x81c3ee813d1b9a)))))) (q (q (q (w 0x1b643418451088e 0x1f72103c0b9030a 0x81c33c84951b9a 0x4ec19b4207830a) (w 0x1b0c103822f001a 0xf405c86d70db2 0x3a05ccd5f030a 0x81e69d8caf0462)) (q (w 0x1f6c159c6cf001d 0x104605c83ef1a76 0x2a3c16e82df133d 0x1056367889885bf) (w 0x2852223c22311c1 0x2e4a1c8c9e70722 0x1322228c35b0446 0x2ae40f244959cbe))) (q (w 0x397c3228d73142a 0x14c3368a6f004a 0xf432c840f0d06 0x7961fa84430a9a) (w 0x88c3848d03065d 0x1f6c007803d00ca 0x81f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089733908562725355524),(2,999919526484476058),(3,1121528812863496361),(4,9187564039926101582008),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,30528623955072463600427033),(17,11363649243757330849812),(18,106115422937257),(19,2048711556803578913924463196241926),(20,8892344063958369992840),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,1062977619862528191),(31,145140366901257),(32,2084424434117214354401449467701789864547487597385570451460),(34,11275534473),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(41,121),(42,94569476980901),(43,1711436585125765173),(44,93091900048575592447320089),(45,1148536114761744543),(46,15680241428791418167337),(50,13691617436),(55,1148540514955804839),(56,14942214005766452543494),(57,70125593671963527242653859),(58,14056981969857986076708),(59,11363577188362450542617),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,37783101282034714652876873),(67,4612172439626495467540),(72,111230030850617543626686564),(73,968374537346662553),(74,1148520721666203814),(75,75263602201309745218134152),(76,900803496478711893),(77,279806791481548311084377907225),(79,127557174870174),(80,968383334245195959),(81,693273021504083733080027897864),(86,1085485720448458918),(92,8707912662465063198914),(95,10182981046451145187346),(96,6490925728341436736077993987776564),(98,9408663729243554046105),(99,132504104657065),(100,106390158162085375443140688),(101,98966449619093),(102,954848893111279762),(103,118210990366889),(104,954862087519248530),(105,954862087519273109),(107,4612100382032457539620),(110,10256632915856673923090),(111,140202162446487),(117,1630414673122517093),(120,819742003801809042),(121,963857191877664914),(122,117659959255191),(129,855784545655660693),(130,37782916828106973918961705),(131,118210855977106),(132,17114095774),(153,132505581052055),(161,1013428126611857561),(163,17113776215),(165,1144027566728003710),(168,1148518521434792083),(169,132504976908446),(170,170159960976385043316248160892293860081668),(174,126039814934830801486577732),(175,534854176828936405283429826696),(183,96718677547956825762471968),(184,1459212463790161989),(187,125731753507048062728749078),(194,8707912661913830965434),(201,106389051217826615440695321),(203,9408668240539762811033),(207,1148536116775297198),(208,37783101309038718083309588),(212,7121298996997542584470),(215,864779649745649816),(216,1008894837821505688),(217,1008911880453079196),(218,1715905546915635226),(219,869298094726373530),(233,10773348923201055662114),(235,4612172441275964235802),(236,56826302738952798155849876),(237,98967322140834),(238,98967590576290),(239,98967590600869),(242,2832537686050181676961905063466488679978524859),(250,8892375587505420173474),(252,2048733840631423137338152290746374),(255,819738703185780789),(259,8707921669664317980867),(260,348491351827688466473360792531717449916576),(261,64986551998831897546621080),(272,1342130966160039973),(277,14020088508101865988149),(280,129758144315567),(285,14020088496006164389941),(289,77378373727311667630825632),(290,70730388551099426396192927),(291,4169446101348187021353),(303,9371959421970586910846),(304,11806208974138999431207),(306,732891939054790169103742320648),(307,37783101309060159164031017),(315,14020088505352482988085),(319,96718677764131257546375213),(321,1541621601013594069809542570573828),(322,15121510078609214046209153087049875460),(323,50516667710399487297460785818942865416),(329,2555776748051376639547262783062022),(333,864788446912544936),(334,1080961229026328744),(335,1080969475564880044),(336,1080969475564880040),(344,819723859242360886),(345,132504977170590),(351,1135019818724311220),(363,7822284278442500808763),(367,864791195288543289),(368,102815747006615),(371,16644472884),(374,864783495015989297),(377,16644751542),(382,927847088032825408),(391,16118471665027722502496899308154044420),(405,9298276037805577306180),(434,1139515171880214698),(436,139101912670395),(437,153823748461918454091430873028271223652356),(438,112163139592373),(439,11363487116369903132708),(440,139101912703165),(441,8560118013149794607240),(443,139101912670389),(444,1135012671898730676),(445,14228742341),(446,106390158035981836896362576),(447,16913465468),(455,96717644530285399425548319),(456,9150449851752474673215),(462,8634031058343663771741),(482,1144028117624897718),(484,7464206541237527701206335371026465),(485,616566682197683740852770996277),(490,1157531219791372454),(491,139103322218668),(500,999917878961881241),(507,495231026451139556304227049526),(509,254426609642326730393683722865885989214686525366779908),(512,4868357728522528519431722950656068),(513,13134644787616005333065),(516,1008923978503487577),(517,15705137349),(519,190088386348010894317974045480247870458541747020742812),(520,5152346130433498380744473966239941),(521,1121524414548639941),(522,132506118021278),(523,116561655931074),(524,116561924366530),(525,116561924391109),(528,1468216364308684866),(529,1468220762355195970),(530,107603548611755124277821508),(532,999917878962151625),(535,1053962722549948575),(539,963883583378350274),(543,99136086627477145067790406),(544,139654621462612),(545,139654890193020),(546,139652339392675),(547,5152346124992704832023556351418526),(548,71334740848004541286244489),(549,1008926177526521949),(551,1053947874310463552),(552,8707732500335073534116),(574,1008922873152962653),(579,1008923972798808159),(581,1144031966049853627),(583,45943793281787630782521397),(586,345766766378106300015280881795181119864900),(596,457394001761455872600189615078820624539673),(597,13577312604388730855503),(598,15938410262035792740422),(610,9372063005311704694879),(613,841876001768709347782824009796),(616,12396644407632502292552),(617,9371954913422955495513),(618,1008927823371681944),(620,1891580569146892341),(625,1008921229322191048),(626,1080978823360118984),(627,1080987069898670284),(628,1080987069898670280),(630,7221300421399992418324907028815908),(631,9372026976514685665375),(636,254427431837355166972089606210977398781048151655628804),(638,17047683198),(639,140204377366747),(647,8597196168675762708677),(648,4868332960049303093139618782683198),(653,1058450378587398298),(658,1117010369560379481),(660,1117015867253129305),(661,102265185853589),(663,1144050659693887686),(664,9408893440865653530778),(668,74960485122502028979691588),(671,74962256307210266612793412),(678,138554573144173),(717,12544195846072802320452),(720,118780540864369113610452996),(724,1711436584387518493),(731,121510733455532),(733,8670956115124821655739),(735,139103053766828),(736,123709890928812),(738,122608164495519),(740,109414226288823),(741,11363757335096324431908),(742,1148531167496462499),(781,2039860),(782,30528955996465790372356121),(790,851282594758877330),(793,633898146602654643770208157857),(816,927844338582708382),(820,16644489343),(822,17047683254),(831,77380144848943669944123561),(840,8670969634170040967327),(841,8265105231898758324310),(845,139654621216894),(855,12214853732),(858,2271899778577775211282198008299524),(861,138554573168874),(862,9445602264933326889115),(863,138554371817629),(889,12544348973408069525572),(892,66499000716590270525923474),(901,131955758121072),(902,864790092891062333),(903,14020088508102268690485),(925,117658147291287),(934,5030631863653494694638757029068826),(935,14020579443897663463516),(949,4612100385330790957081),(956,9298240000219713241181),(958,128107333427397),(960,14351864145614343290884),(961,7822320315492702863515),(962,14499438098204019703812),(963,2793753),(964,14647012050793696116740),(965,14942159955973048942596),(966,76776087758453691225178180),(967,15089787958356128956422),(968,4612194984565888745552),(969,1896066026564132884),(970,1711499815500619836),(971,3514709),(972,3547457),(973,11806208973589176557600),(976,14315015698961427202052),(977,14499483139698522718212),(978,14610163604140780027908),(979,14794640053176776130566),(980,14942204997467551956996),(981,4828646273487268707177574572442548048733716484),(982,14351918195407746891782),(983,1582216129875072045039775274549252),(984,1896029738250698771),(985,15495688404266763501638),(986,12101609110037294817285),(987,4612194980716792586308),(988,3121433),(989,3121467),(990,3252501),(991,864790092890742843),(992,17047683286),(996,3449113),(998,3514649),(999,3383643),(1000,3186971),(1002,17614096474918247351157474233877225490),(1003,3416379),(1004,3416411),(1007,3252517),(1009,76776087785529172307804286),(1012,114856808354493030586097756),(1014,3547433),(1015,3186987),(1016,75263602169766953224446100),(1017,136903627710630),(1019,14020088508102268952667),(1022,12544182333623511719961),(1023,3449141),(1026,3547445),(1028,3383611),(1029,187475122028636),(1031,981891382267494490),(1032,7637816842660053696670),(1033,873800593164091450),(1037,70730351788226115544473747),(1038,873790697559441448),(1039,2711877),(1040,106389051217824414873919509),(1042,475423381359569067556051787818),(1044,3449161),(1045,3481929),(1046,3514697),(1047,3187019),(1048,106663500726372),(1050,873787398353469464),(1051,873797294629208116),(1055,111225344855152482161532969),(1056,3449173),(1058,27808503967444253914079257),(1060,3383639),(1061,3449175),(1062,900826588974825544),(1063,1053948976305422442),(1064,873803341943267476),(1067,1144038015377301686),(1068,2892123),(1070,8191322749861524390040),(1071,3514721),(1072,1008912980031717472),(1074,9150449851756030926901),(1075,3449189),(1076,2924885),(1079,968375087236718745),(1080,3416427),(1082,3481963),(1086,1135020367473262716),(1090,138552827437180),(1091,9445818463007429746864),(1092,15975335278127637405721),(1093,873798394140835894),(1094,139654889914492),(1096,102762421323924269040869396),(1097,41210956487186993291531205094705529025),(1101,954869784503271508),(1102,5030631850959552173713070651957352),(1104,963883581633183799),(1105,1139516821147672730),(1110,314470926117842338263599636521),(1111,76775054691295451652833426),(1113,995399983804268701),(1114,1058466322244468931),(1115,113261375971486),(1116,1711436583582269469),(1117,11363649248705603084329),(1118,972895730032459922),(1119,11584848046354197815322),(1120,1121520017173307590),(1121,986394981894971547),(1122,77077323035183657678020761),(1123,140204444213335),(1124,136353267695774),(1125,7932996268637946175646),(1126,1144050659895271643),(1127,584364524697841972512619298978),(1129,986407080079646870),(1131,93091900251240875556249641),(1132,18776927656597554358921924727409786884),(1134,113262516822174),(1137,240188780772717486579781115933),(1139,927837191354384408),(1140,860274950338150547),(1141,1008923978503880793),(1142,1589821251902939156),(1143,1144027567265005726),(1145,963883581633183871),(1147,4612172440176251281428),(1149,37783101282013821784203305),(1151,1148536114761752735),(1153,1144031966922129566),(1155,110514274582674),(1157,968378385838825619),(1159,131957099831405),(1161,136347026006057),(1163,940911205944674543591455359102),(1165,1117015866313211993),(1167,1004420374849577106),(1169,72846082657525255842046111),(1171,1144037465621446831),(1173,102266796236858),(1175,7969961827023786885278),(1177,1004404981955256466),(1179,1116993324109987880),(1181,100063880609846),(1183,1004407182790541471),(1185,77076917053675704140742808),(1187,4056932568687735245241479412228150),(1189,16174530711),(1191,30528513220560428238020649),(1193,14020088496006164389947),(1195,100065961246871),(1197,981897980142665818),(1199,7971749568271295158981466295238660),(1201,1085495617529675973),(1203,4612194980717128228937),(1205,4169450604949962137673),(1207,13134563722822712467501),(1209,4169446101348388446249),(1211,14020507397294648033377),(1348,1117015867253227609),(1349,940910601334190783687191593080),(1350,6715371514092491055158),(1352,883920623368058781716325933081),(1353,972895730301067417),(1354,837768498012176421),(1355,3121509),(1356,927841590474686518),(1357,94909827262544455701856282),(1358,14462598659850004201478),(1359,1582191371073917402547305542893572),(1360,986402131136774339),(1361,8265042120479133573189),(1362,122060287959241),(1363,1711436585125814325),(1364,14020088508101866037301),(1365,869299194237984922),(1366,1148538865957069002),(1367,1153061707239137439),(1368,1153061706769375391),(1369,1062978719374139562),(1370,549711876443434446675173130396),(1371,131954818482281),(1372,3481957),(1373,999920078253678739),(1374,8264952076524132671509),(1375,11363460092572981239833),(1376,954869236425367636),(1377,13356228766),(1378,3383659),(1379,3121515),(1380,4612167959117820338229),(1381,1630371791766331466),(1382,136902486597795),(1383,1630365194696564778),(1384,17114390686),(1385,986406526565646483),(1386,13134550210373489336356),(1387,11363757331797856657444),(1388,1121496924677259414),(1389,118211795820694),(1390,118210990252198),(1391,9187478466035421986971),(1392,114856586777354525418946618),(1393,169328549208069),(1394,169336870731781),(1395,1711436584387829820),(1396,1148538315932745878),(1397,3383679),(1398,2924853),(1399,3416405),(1400,122060220833993),(1401,2793781),(1402,999917878961954975),(1403,114856808354486429422420020),(1404,963883581633183830),(1405,1711436584656052269),(1406,75264524646595421894131848),(1407,1013431976647631002),(1408,1058467972921188506),(1409,114856808354486429422420027),(1410,986406529182982294),(1411,1148541614467752086),(1412,9408708773487305867414),(1413,869299193969549462),(1414,3416445),(1415,114856808138313647308800092),(1416,122060220686486),(1417,7121298996997744017558),(1418,1058466323385409690),(1419,1121500773102297238),(1420,1139515171880214682),(1421,1144042956669296749),(1422,1148557009375445182),(1423,1013431426891743404),(1424,3449209),(1425,999917878962102422),(1426,113262516879511),(1427,3416421),(1428,9372026982010902036626),(1429,1013430327178879126),(1430,3416373),(1431,1445688469493293092),(1432,13825794206),(1433,1044940129259937958),(1434,100617462030486),(1435,1148521271623344282),(1436,869297544769233046),(1437,3121493),(1438,3121461),(1439,140199410819230),(1440,169882935853116),(1441,9297969753449839763493),(1442,986392784549527699),(1443,118210990121110),(1444,138550679928919),(1445,138552827887740),(1446,11585118262331840045082),(1447,101167352062102),(1448,140204444491991),(1449,819754096348921913),(1450,15348127970173423124512),(1451,9445818463005818880169),(1452,9298023806541174374463),(1453,1153061707239137463),(1454,693273021061307823869334331412),(1455,1144024264971460649),(1456,75263528310740760795472018),(1457,1715930838636208164),(1458,121510263562434),(1459,1121515617716535382),(1460,1121515610938540118),(1461,8892375600701774520488),(1462,1153061707239186625),(1463,9150553443889283211369),(1464,869299193969451174),(1465,104465886945430),(1466,9445602261634255159357),(1467,11363649259700249501721),(1468,1720444882952659003),(1469,32644723700696387932299305),(1470,32644834507272614469509145),(1471,968380583385489559),(1472,1607835650412421188),(1473,66195846816386091807105174),(1474,32644834507274265884696596),(1475,196271215050844),(1476,4612194982366664163396),(1477,2292179710789748355117882213310489),(1478,11363577191111565156377),(1479,1711436585059000412),(1480,1711436584052072501),(1482,104466155257899),(1484,70125667485961969869537416),(1485,77380439803184168842821785),(1486,122609372291223),(1487,4612122914324849532953),(1488,106115624263849),(1489,837759151493054619),(1490,9298023808193998979221),(1491,93090424327065744601022489),(1492,140200686051497),(1493,693275741697948407379888644118),(1494,855785096552505513),(1495,30528623955072463600427028),(1496,104465886994582),(1497,15771877527),(1498,29319919527918514207105049),(1499,864793391560163391),(1500,1148520721598955670),(1501,563008784071884842),(1502,12544240882069075992596),(1503,13134563722822712729677),(1504,12544222867670566150164),(1505,1711436585126076501),(1506,14020088504803331375164),(1507,31435797966662797806305316),(1508,999917878961758361),(1509,111225344855152483302449200),(1510,13577312604388730871881),(1511,76473450434700799750308000),(1512,9298167941526634266821),(1513,70730351792736862132076738),(1514,1013430327111753878),(1515,127556637876387),(1516,6641602579141110317219),(1517,76171182081805395611517137),(1518,106389051208818866363474000),(1519,12544240884268300673097),(1520,4612172457770585071684),(1521,855787295844196515),(1522,13577312604388730609705),(1523,106389051217826615440973849),(1524,102762421346445566719729737),(1525,15532667476201741656105),(1526,37783101282031965873807433),(1527,113261375897751),(1528,1121518915715260575),(1529,1148524020133863590),(1530,1715904447135522836),(1531,8302003213204337139848),(1532,30528513220557679190515753),(1533,114855037223830736052527196),(1534,106389641527147773230243913),(1535,106389641527148872808964169),(1536,11363577186163292930073),(1537,106389051217826615239647257),(1538,96718677692073663307112473),(1539,13134568226422339837993),(1540,968391031162069145),(1541,68623586047581057877507917969444880388),(1542,1711436584052023349),(1543,5111781309109246505329742948139128),(1544,3121505),(1545,309514329740872988888255602720),(1546,999917328065355935),(1547,1153061707239186583),(1548,9408956492909703970936),(1549,102265051635863),(1550,1080966173539803194),(1551,9482775010346798940352),(1552,563012083009421354),(1553,138550679953532),(1554,1153061707239055519),(1555,70730351788226115544768659),(1556,1711436585461702748),(1557,1148557008100139191),(1558,9298167940976408625325),(1559,257522057127387094765193830441),(1560,257522056942901639629588832297),(1561,12544240887017348177993),(1562,8633941019887496151101),(1563,3481969),(1564,106115154305177),(1565,116561924382917),(1566,9150593983434902667353),(1567,122607896027295),(1568,8191340768108593004690),(1569,9371950397727291424942),(1570,104465886896278),(1571,990912328102264981),(1572,117660226895927),(1573,117660227911738),(1574,17047404726),(1575,13577312604388529283113),(1576,104465954169001),(1577,4612194984565888647228),(1578,128657222787178),(1579,9445854480807251869865),(1580,4612194982366663901232),(1581,123156108107928),(1582,1058450378654703779),(1583,1153061707440644286),(1584,9298082356639026282652),(1585,116560447070292),(1586,1711436585126076507),(1587,855787295844130979),(1588,116560313409685),(1589,1153058407294771353),(1591,117661971939383),(1592,77379480572492335677833375),(1593,819747495520706613),(1594,1711436585461702716),(1595,11363757330148387692569),(1596,1139539911093215405),(1597,77380144799411771899748512),(1598,121508518387863),(1599,864793395117137981),(1600,65289410679062857581273236),(1601,8892344071655152599094),(1603,76170591772478738653487284),(1604,96717644530288698296016921),(1605,864791192536604731),(1606,8634085152667758051421),(1607,9372026982010700906678),(1608,7084387493899240202298),(1609,14832672962),(1611,9372063000913725931667),(1612,779216205366214819),(1613,1053942376752324662),(1614,1116999372430917778),(1615,2292152470062705267505270049783812),(1616,8855301938875063902272),(1617,96718677547955176495046704),(1618,17114054807),(1619,9150593986731625611357),(1620,1144037465285902431),(1621,11363649248705535975465),(1622,819754099503210553),(1624,2842965),(1625,140202094706774),(1626,8265123247402617921620),(1627,8043744285420178628660),(1628,12544240887017079742541),(1629,14362337380),(1630,17047404644),(1631,117661972291668),(1632,139652339761236),(1633,117659824807988),(1634,1008926177660534879),(1635,99139296414993015154343943),(1636,114856217815451453128179771),(1637,21103076649220553042591711637287256068),(1638,13577312602188096593961),(1639,96718234826099056934559785),(1640,1715930838636208196),(1641,1589821251902939204),(1642,8855491107651666583633),(1643,75264524615078472987492548),(1644,1116998272919437369),(1645,968378385838825625),(1646,968380035508920473),(1647,1013430327178879174),(1648,999917328065093787),(1649,12987449133546267705432),(1650,76775940180050284989956293),(1651,999917878961954969),(1652,999917329071923353),(1653,9298167936026860560442),(1654,9371810782839703584831),(1655,6198790602642570936341),(1656,12544222869869589602329),(1657,106389641527148872808865817),(1658,7140002437647005208856540536709144),(1659,13134536690777708634148),(1660,29319845709401078253256729),(1661,1116958683990401093),(1662,106663500800151),(1663,107598382910851808959569961),(1664,557140121178963522489754591383),(1665,112162871140533),(1667,11363577187812761837597),(1668,1445688469493293076),(1669,240186059693386569398882836505),(1670,13577366650333239771184),(1671,7379562422875380580415),(1672,954870333856481429),(1673,1630365194696564810),(1674,118210990366873),(1675,27808540860932401333182484),(1676,140201558302878),(1677,927842140230459543),(1678,14020390289414376366172),(1679,7121289991998452179101),(1680,1148554809278423230),(1681,12544200349672429494291),(1682,11363577187812560371741),(1683,534854781291855223646099546248),(1684,9150512897751291936888),(1685,7600842277073078861864),(1686,450407246569324568),(1687,927840490963058740),(1688,309514329630070912962005499929),(1689,792320013149539043741067051033),(1690,14020939695025891532845),(1692,10920940896787183771655),(1693,120960977551519),(1694,756671265435885608),(1695,812120101089475198925517692953),(1696,12765583799854018551837),(1697,96717644530288698228908057),(1698,96718751479049958145302553),(1699,9150553443892102054008),(1700,128106796474565),(1701,96718751551107552183230505),(1702,136904097587401),(1703,29319587364915352709799961),(1704,309514329740872988889262284853),(1705,11363577188362316226585),(1706,9298167937128117018710),(1707,7379454296350136082472),(1708,1008875043591921760),(1709,968383332969889950),(1710,194072191795292),(1712,1711436585461309485),(1713,123709958054089),(1714,1116998264529788969),(1715,2832533600169171857840049341873941481700843676),(1716,1053963822665654466),(1717,93091900179183281316896793),(1718,1896074823731028004),(1719,104465954169007),(1720,202317723664401),(1722,11363577184513220182041),(1723,136901949841577),(1724,13134590746069744132137),(1725,96718234826099057001693231),(1726,1715923141249425482),(1727,1116961435118608493),(1728,13577366650333038420048),(1729,1080967826297438376),(1730,16710926420),(1731,1134975281523138629),(1733,6715425557287482589209),(1734,15532721495754548740121),(1735,11363464596172608577555),(1736,1121496923871936648),(1737,5192891137763953309664745130393800),(1739,309512516130751096919064748057),(1740,1121500773102297254),(1741,1711436584655953965),(1742,9187528011130492125392),(1743,8265069193209423577184),(1744,1148521271623344298),(1745,633893310309008307953239031960),(1746,3023205),(1748,37783101282031965806698569),(1749,15532644956004581548073),(1750,986391685037899933),(1751,104466155413658),(1752,12544200349122673680409),(1753,77380144799410672119652512),(1754,72846340934460285912662152),(1755,26599504284292136235868180),(1756,26297272829388478942191641),(1757,12544177830023884349465),(1758,12544222869319833788441),(1759,75264524574546076341141640),(1761,12544348970109601751060),(1762,1008928924963709084),(1764,7084410014100092207259),(1765,14020088499304699224117),(1767,13134590746069744394313),(1768,14020088508102268952661),(1769,16783227622449898147299546207893897220),(1770,14056711752231344865312),(1771,72542707243241762160746597),(1773,7896107292886314451095),(1774,240188780772717486579781115929),(1775,1711436585126027349),(1777,230905831325756),(1778,309515538334565629152750641193),(1779,37782510914146418796437529),(1780,37783101309053563638030404),(1782,11363757335096391540756),(1783,1711436584656273485),(1784,13134644789265474297892),(1785,968378385771577491),(1787,96718677547956825762431021),(1788,1058467972988494019),(1789,1711436585125814331),(1790,927843789497942074),(1792,77077212341207866380173498),(1793,77077212341207866715717818),(1794,111225344837134234891591721),(1796,999917328266371222),(1797,131953275011240),(1798,67103315993896003271114898),(1799,9187415407944057520296),(1800,1139516821349032106),(1801,1711436583985127484),(1802,14020088504803331416149),(1803,75263934175139728844816520),(1804,1711436585125978189),(1805,1445724207110955067),(1806,633897843965326329546490314912),(1807,13134536690777708732457),(1808,9187564034978299257016),(1809,927845989125177494),(1810,103915929772194),(1811,1121502970715979860),(1812,623979815249778180857082904730),(1813,8322482276),(1814,869297544769233062),(1815,1144019871287656606),(1816,68009198652322638539915417),(1817,145655974592827369775372087065332959723524),(1818,3121473),(1819,176480005750844),(1820,37782916652445147639250992),(1821,37783101313563758791401513),(1822,112163139592379),(1824,963866537726501010),(1826,1013430327111508121),(1827,8191322743263447990422),(1828,968380035307593881),(1829,1080969476504428716),(1832,250093207744476256303917432905),(1833,864791194214801465),(1835,8670969634721742938284),(1838,140200014717079),(1839,104465887043753),(1840,1148520721666203801),(1841,1878069771338784859),(1842,14020534422196785750076),(1843,594281343638898662748470952072),(1848,927847638929694901),(1849,999917328065290387)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475908 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0c3848e5f0cd9 0x10440f2840f081a 0x163c09a8d3b007a 0x79605c83ef040e) (w 0x181c207c6e1001d 0xfbc69d81e50963 0x2eac4c741e58172 0x272451b8a1114c2)) (q (w 0xd9c223832e8973 0x79469d803d00ca 0x2e41f7858f026a 0x26fc0e789a286cf) (w 0x13261378232888f 0x2994281c69712d5 0x29dc5378a2914fa 0x104422088cd00a6))) (q (q (w 0x1c0c1038367081a 0x12c405c83ef03ca 0x79605c83ef1a76 0x10521b3c38b0e99) (w 0x104605c83ef1a76 0x82646687770411 0x143c3bb8e0b07c1 0x18b410486830f82)) (q (w 0x4c499815700be 0x125624a869a8413 0x27fc50a8e5f06cd 0x1a0c24a80530cda) (w 0xd9e1fa84430cb2 0xd9c33c80530a7d 0xf41fa84110412 0x79410381211a76)))) (q (q (q (w 0x12c405c83ef0b1e 0x82605c83ef1a76 0x19b404d8d151325 0x26c453e89cd0f82) (w 0x19e40298a7714de 0x1e0c33886590882 0x1c143a48d3b0b1e 0x81c31687410e06)) (q (w 0x794104858f1a76 0x162405c83ef0026 0x263204dc0b907de 0x7965118a350a76) (w 0xf72104c66f0135 0x31321b3c32f04c6 0x6b4208c91f1762 0x1dcc00987210c7e))) (q (q (w 0x359a220c6ff0efa 0x163c09a877d0e42 0x17c40078d210bde 0x110437f83ef1a76) (w 0xf404d8d210bde 0xfbc69d85f1001e 0x1bfc04d44418172 0x1f8c47584008887)) (q (w 0x10061fa888d0cea 0x2d5224ac00f0c02 0x1de4531853302ba 0x29820aeca271472) (w 0x25ac533439d873a 0x143e5158a3d14e2 0x14fe4ef85a313b1 0x143c3578cd10f29))))) (q (q (q (q (w 0x255c08f818f02ba 0x1f8c6b780490a9a 0x34419c8e3d081a 0x1c8c380851906ce) (w 0xfd432c87210e36 0x184433b83ed0026 0xf422184950106 0x8242e982070136)) (q (w 0xfbc2c781351a76 0x34ec25884410172 0x1220aec0b907de 0x1be408f84438cea) (w 0x1c8c38082c701a2 0x37140098c4d0e42 0x18042c781350dfe 0x19dc1f78d3b001e))) (q (q (w 0x3c413582c4892b 0x3441c0811f065e 0x1c8439187010a32 0x19d420d804900c6) (w 0x18446e283ed0026 0x125437f86770106 0x4d469d809b007a 0x110405c83ef0b1e)) (q (w 0x18744ca415d82ba 0x28f44d98a7114ce 0x12c40ae426b9456 0x57605c83ef1a76) (w 0x11062f885f5001d 0x3a24ac4c10dc5 0x1004258c6010c0a 0x163a200c4410dfe)))) (q (q (q (w 0x152633a807f0f06 0x143e2a6850f14fd 0x26c20086ff0a91 0x82405c83ef040e) (w 0x1bfc20d420982ba 0x19d4298893300c2 0x26c009815d0412 0x57605c83ef040e)) (q (w 0x1be2103c26b139d 0x5742c442098612 0x2e41f7809b0dfa 0x16146d785b68137) (w 0xf40c2849d0832 0x18243e040b98136 0x8c425884c1001e 0x57605c809b0b06))) (q (q (w 0x26a0c2cdab1149 0x12744b182318a02 0x1964195826b8136 0xcae04d859307ea) (w 0x14c3e086e11831 0x96438281da87df 0x29f429c83710512 0x19e4137805314ee)) (q (w 0x5424e83f50836 0x2e4258826b0462 0xfbc04d832b0b7e 0x1ca41ed40b982ba) (w 0x1bfc05c415d87c2 0x2e404d849d0826 0x8c671e83328173 0x26440e782e901ad)))))) (q (q (q (q (q (w 0x29fc53689fd1396 0x133c50d40d7935e 0x322c67642599466 0x28541a789cc84d7) (w 0x2e4672841a8513 0xfbe04d849d1a92 0x2e41f784fb0a5d 0xfbe04d849d1a92)) (q (w 0x1006007813b0b21 0xfbc3a887390655 0xf605c809b007a 0x219c61b86450121) (w 0x104a048c8a5114e 0xf404d849d0a02 0x26e12a8380807b 0x3a05cc0631859))) (q (q (w 0x11d403e432b88ea 0x6a61cf81a88703 0x34a21f7c5b1163d 0x1419844138016) (w 0x125c2e840059b5e 0x16442db83ef02d2 0x4f455d8daf0662 0x4d4238806489f7)) (q (w 0x2ab2280c58b0b12 0x168c51043818702 0xfcc03d452f9436 0x16dc2c545318b0e) (w 0xe461c88a848a73 0xb3416283010df1 0x160e71e81b68a93 0x16de17582f512f5)))) (q (q (q (w 0xd2316c3450645 0x335437340e181c2 0x26a234dca7514c2 0x39c416346f99c8a) (w 0x26142a28a1a8e53 0x73c6f840998132 0x5e40ab81ae8a8b 0x101c35886448e6f)) (q (w 0x15612680548e93 0x37da126c3571171 0x2c695427d84fa 0xecc1d884128e9b) (w 0x1814116800a8efb 0x4f427d8b15066e 0x4ec6d785388f07 0x13ec474800a8a73))) (q (q (w 0x226c2d188608fb7 0x1acc1a387308fbb 0x1ace2d38dee868f 0x22664b78a971b35) (w 0x22e6047808b0c4d 0xcc2466c00f1b3d 0x36b409a826d84da 0x150c29e8a3291c3)) (q (w 0x150e05a81f88a7b 0xf8a474c7bf0e61 0x385450643138626 0xe7434e8dfb140e) (w 0x247e3a78ceb08fa 0x24ce5078dfb13f1 0x20c24b1c39d14f1 0x1642547c00d001e))))) (q (q (q (q (w 0x13ec03c4aad892e 0x375c4184b158772 0x47258fc00b001a 0x2c3a5aac17d030e) (w 0x162a570cb0315c2 0x29c40d8591092e 0x206e25f8e02814f 0x2d6a581c765155d)) (q (w 0xfcc03e4b0f8eca 0x25f25c9c4bf0976 0x277c4ec89b719e2 0x9740b687d4972f) (w 0x20420b6c3cd079e 0x2eac4c843cd8102 0x298c51c8a131396 0x204625d847a8fab))) (q (q (w 0xcfc6fd83850369 0xeb41d78412836b 0x31b6562887e985b 0x353a2a1c0bd0a85) (w 0x31f42c84c85870a 0xb4c4e64c7d8b12 0x325636884129917 0x37c2657cac71bf5)) (q (w 0x334470a4cd58386 0x2d6a682c40519cb 0x2c5474d298ebe 0x34ae2028a2c951f) (w 0x1b0269bc49309c9 0x2d646a746c18942 0x299c4ca8a17139e 0x2d665008a3d150e)))) (q (q (q (w 0x352616982e912f9 0x29a46afc71313bd 0x26341c58d4e9acf 0x271c5398a3514be) (w 0x28e26b9ca0f13f2 0x313c4dd45118a22 0x27226c4c9c71332 0x291a6cac9c70d2e)) (q (w 0x270450489a5048e 0x353c4c34d9f948a 0x27cc5178a431412 0x36b624d86fa9b4f) (w 0x37060b4816307c9 0x17426d6c4a11b59 0x265a6d6cdad1b82 0x37165348dc1973e))) (q (q (w 0x29605281590199 0x10c5e88bdb08bd 0x4fc2c540cd8ad6 0x31044088061092e) (w 0x2f12620c00b001e 0x27b45078a110f7e 0x123e24789c6978b 0x26fc51c88fb1345)) (q (w 0xb544c04dc7946a 0x95c3194dcd85a2 0x6ec71281dd07ca 0x18ce14c8213042a) (w 0x1dcc2b483170e55 0x23043ae8c169baf 0x28ba60bc5510a2e 0xb6c4bd4c6398c6))))))) (q (q (q (q (q (q (w 0xc643954dd99b9a 0x1fc26f5c5691bc3 0x2cec6d847f18ad6 0x2cc41094def981a) (w 0x27446e28a869beb 0x25f26e2ca3f1432 0x27644db89df1a16 0x369e6d389c09a17)) (q (w 0x138e37d888709c5 0x28626fbc50313dd 0x37fe4cb89d11a9e 0x2812288c38b0a21) (w 0x380e5068a110a06 0x28144de8d4f1305 0x1882687cd0f1442 0x169468b4e07832a))) (q (q (w 0x2341e94e0b817a 0x17e412f4e3f8116 0x2196151886484bf 0x376260bc5ef182d) (w 0xc841354dd9878e 0x232e0f988ca84d7 0x337a66bc4e119ad 0x17fc5814e438a8e)) (q (w 0x38063018e009607 0x2eaa5eec59517b9 0x14ec00c4bab8a6e 0x2c7e0078b1e8033) (w 0x186a471c5a511c5 0x1fc12243cb8796 0xd9e1d08366848b 0x1f6a705c5211c15)))) (q (q (q (w 0x1dd431947db827a 0x24655b80908c67 0x347a020c2e50081 0x62c122436386c6) (w 0x20961518824848b 0x13ca68fc5211ca1 0x2f45e04e4d817a 0x393e1c488be9783)) (q (w 0xa9c15582e303a5 0x1e943c087df016a 0x327c31247df8f42 0x3956006889a9ca3) (w 0x2c007800d1099 0x2c0078e549cb3 0x396e38a89ea9cab 0x388618b856b1c41))) (q (q (w 0x36c2734c7151531 0x62c638480b9016 0xc5414c84c10c22 0x2e344cb4c718ee2) (w 0x18cc0034e6b9432 0x15946d94633862a 0x39b633e8de09b67 0x30b262bc31518ad)) (q (w 0x39be3b187510da2 0x306673786d31831 0x1e2737c5691a4d 0x8ca738c479045e) (w 0x1f6c738847b002a 0x2e42e8833502ce 0x162c2c88497190e 0x2382738c07f0276))))) (q (q (q (q (w 0xa920d9c1b302c2 0x21043ff84cb0a86 0x168c68b89751262 0x134e51f84d314d2) (w 0x17146d78ba50151 0x1b0605c86c091c3 0x2c545d2c4790801 0x4ec28d807f0c12)) (q (w 0x9ec3744b158772 0x1f243ff80409ceb 0x66431040419082 0x39de1dc87508333) (w 0x4d419b4e798c12 0x3d607a811a9cf7 0x1e8401f81cb0401 0x236437741cb8f3a))) (q (q (w 0x9ec1e846ef899e 0x3704543427b871a 0xf466d78232871b 0x22dc5f78bb91531) (w 0x36be6118a869773 0xb225facbf50e65 0xb226e0c035006e 0x9a41094e7d91ba)) (q (w 0xe361c68a189cff 0x1642740c25503bd 0x145428b80a7096e 0x278c34b89e49d07) (w 0x36544e54e8593c2 0x284c7018a0e9b2b 0x3a1e34b8c4e9c07 0x26ca5d6c3b11759)))) (q (q (q (w 0x273c50b8a7f048e 0x35a42c54e8994f2 0x22dc7334d698b22 0x2b6446e8b169d17) (w 0x28846e78a609d1b 0x27ba747ca5f14c6 0xb6c4ec4d0f9a1e 0x2e32748ca07130a)) (q (w 0x28344c589c50676 0x29a2749c9f71466 0x280c6768a3f1bfe 0x116c24c84e69bff) (w 0x15044c2449988ba 0x14dc4c144e78a66 0x83a273c4e71436 0x2b7c2c84e958386))) (q (q (w 0x258c34e847c9d2f 0x2fba398c7330e62 0x1a744e4496381de 0x3a6638989d69393) (w 0xa6e37d82690535 0x336a136c26d0669 0x39f607383091cfa 0x100411984970461)) (q (w 0x20403f813b00f2 0x3a7616a8c009d37 0x3a7e4e789e9132a 0x218441a861d106d) (w 0x226c40e884d1062 0x147241ac8af0ab2 0x1eba41bc039006a 0x213646d891d12c2)))))) (q (q (q (q (q (w 0x237c49089650f5d 0x218605d82aa8f5f 0x19f42ac80471be9 0x22be18a80070532) (w 0x1d4246fc0811ce1 0x2045d24921874a 0x146c03c496580fe 0x2e964b2813b09f6)) (q (w 0x395a6fac2d117e9 0x15a408c4ea187de 0x18e2751c317035a 0x3a963b981ad0ad2) (w 0x39be18b81ad1cdd 0x8a4111850100f5 0x396c52742239576 0x3a9e38a8a4c9cb7))) (q (q (w 0x27045228ac91499 0x1402564ca471412 0x95c0ee4ea987de 0x395400c8d2e84af) (w 0x239c3a68a8f1cb2 0x26cc00c89949d57 0x28f45388a2b139e 0x18cc6f580469d5b)) (q (w 0x26a319c76f0cfa 0x17d45d24e7b9cf6 0x282438a89d49d5f 0x18c2d88e569d63) (w 0x1dbc33e8dea9d67 0x3ad62918bc69bd7 0xee41db88a11771 0x2f9461489ac9d6f)))) (q (q (q (w 0x195a75cc883114a 0x195a75dc437006e 0x2b3475d4ebd897e 0x278275dc677086e) (w 0x27644ef89d712d6 0x1b8c1848e4092d7 0x39060f88c45058a 0x21f45478085002d)) (q (w 0x3472a8e59119a 0x32042c8eb0db2 0x27c01c8ebf8db2 0x2e946fc80850cea) (w 0x7ac32b4ec189f6 0x9cc3714ec38cee 0x3c0424ec58cae 0x13ec5d286d91d8f))) (q (q (w 0x3401c809e9d93 0x13ec5d286d9001e 0x1c8c6b78c4c9d97 0x198459483f11d8a) (w 0x1b8c111832f0136 0x4d427d8ec10b12 0x1bf43808e71000a 0xcbc13786e29d83)) (q (w 0x1c047608c871d92 0x8a44834ec98dfa 0x3b2c19786e31d8a 0x3b2433a8ec1190e) (w 0x241e37e870109f6 0x311416284bb0411 0x64539420983e2 0x28b44e889b5132e))))) (q (q (q (q (w 0x8246264ec1947e 0x3af2764c07d0413 0xb146264ecd888a 0x20419585889d9f) (w 0x2aec7644ed18106 0x3b3a764c9071da2 0x8cc0df8ebd0e46 0x1b5c05c8c87065e)) (q (w 0x20c37e87011d92 0x26c3304907920e 0x11cc41b85bb1d93 0x4ec2c48abb1bf2) (w 0x3b122ddc58b026a 0x3b3e08385150e42 0x88c197809b0cc2 0x4d409d85bb0dc6))) (q (q (w 0x2aec2c587010dfa 0x20da04dc5890976 0x1b642ddc00f001a 0x22ca769c4fb174a) (w 0xfcc24b85d10992 0x132605c8b29020e 0x1c046438be30dc5 0x2f4404d8ed30992)) (q (w 0x22ce48386fd09f6 0x1564078872117ad 0x1b5c28a851d0992 0x2f444598081086a) (w 0x241c04d86fd09f6 0x195c33a80848137 0xd6c62e80370072 0x1bf455d8df91cae)))) (q (q (q (w 0x13262c5813b0136 0x88c280835b065d 0x229c3ca8e9e8a03 0x22ce43988750ffe) (w 0x241e62a8d131975 0x241c53d8d1314e5 0x3aec066870b1166 0x77c5608b710cee)) (q (w 0x7bc03183390386 0x11ec380832f0cc2 0x1b8c11185011652 0x162c230813b0992) (w 0x26c37e8abb0b12 0x88e29f8b96819b 0x32fa264c7111439 0x1cc404884c9080a))) (q (q (w 0x143c65d854d0672 0x3b441048b288a03 0x33655d80cd0dae 0x3b2c36c86751d8d) (w 0x82637e84fb174a 0xc540f5828d0419 0x37c420284469167 0x7744598ab70122)) (q (w 0x2e3c26488a510ce 0x1f8c62a850f1976 0x241e2a68ec5084e 0x28cc51c825906f9) (w 0x217c2648405145e 0x32ec39788a90122 0x19d447587e30a1e 0x3c38089070cee)))))))) (q (q (q (q (q (q (q (w 0x15342c98b291d36 0x1bf427d80cd0172 0x3132048c2090136 0x13ec10480911c82) (w 0x10c455040918dfa 0xdf65948bd10413 0x383a264c5010fc5 0x38f424d84c90856)) (q (w 0x2d9437e8c6703ce 0x1c6c1ee449b802a 0x13240ae84d5062e 0x3af433b8675053a) (w 0x20c36b837d0936 0x33405c80910102 0x24604d86fd09f6 0x24427d8ed31d9d))) (q (q (w 0x101474c40cd8dfa 0x229443386af0c96 0x2b743f1850f0e62 0xd6c0ef8ac11742) (w 0x7bc0e1832f0672 0x4ec37186610452 0x3b4c2a680cd000a 0x26c37e80910e02)) (q (w 0x7c45e88b92819b 0x15640788303058a 0x20421a85150a3a 0x1bf427d8091019a) (w 0x321c19940918136 0x2cc4119813b0e02 0x2e433786570d9e 0xfc401c409b8dfa)))) (q (q (q (w 0x16242c5813b013e 0xdc01c8656819b 0xfc43678400806f 0x3b2c01b80cd0136) (w 0x26e37e84fb0cde 0x340aec13b0009 0x26e04d835b8d9e 0x33405c8e9b0565)) (q (w 0x13ec3378ecb006e 0x1b3404d835b0dfa 0x9d437140918122 0xace561809e8137) (w 0x244159870111bd 0x20dc042435b8dfa 0x59c3ed8079010b 0x125c23c85d104ea))) (q (q (w 0x1bf404885910b16 0x1b0455941678cea 0x4f419680851bf2 0x1bf404881670276) (w 0x26c04840858cea 0x1b8a0b3c35b010a 0xe8c1d082b3010a 0x39c2042c09102ce)) (q (w 0xacc1d181678e02 0x126e04886fd06b7 0x21437e81671d7d 0x18c05c8bd28993) (w 0x1c040b3866103be 0x19dc04284c9002a 0x320b3c6fd0936 0x2140b383a30742))))) (q (q (q (q (w 0x2ab461340858122 0x164409e837c82cf 0x12ec04286fd0dae 0x89419a437d810a) (w 0x16342de85bf06d2 0x2e41968bd88937 0x19dc38085890b22 0xf0c0f884bb1d7a)) (q (w 0x21404180810122 0x2b7a196c6fd06fa 0x12ec2c88c4d086a 0x244196839f010a) (w 0x244337835a810b 0x21436680850dfa 0x2460308c60810b 0x59e09e81671575))) (q (q (w 0x3b2a196c3b31d5d 0x1bf4626832d0566 0x1b64007432d810a 0xd6e15984fb006e) (w 0x34c19685591655 0x3abc03c87db030e 0x17c1ad807f12ca 0x21437e8ea10e02)) (q (w 0x1c6c2b4863c865b 0x1e43ed817d01a6 0x1bf403f89651d5e 0xd6e750805f0e02) (w 0x1d3458f8e3b002d 0x21f417e800f06fb 0x135636c84c99a5e 0x3aaa27dc6d90015)))) (q (q (q (w 0x135436c8bb31d46 0x17c1ad84fb01a2 0x3acc750870109ca 0x19dc32c80850dfa) (w 0x3132196c32d0cea 0x9540e086551182 0xacc1d9813b066a 0x21437e8ea11d96)) (q (w 0x3afa1adc32d045e 0xecc62644d5974a 0x38740be8ebe89f7 0x1bf426a871b0e42) (w 0x214196835b0cea 0xd6e7448e2a865b 0x376a26ac1f31899 0x313416682c50612))) (q (q (w 0x100403f82b309aa 0x41c01c83f1084e 0x10061968ec502ce 0xb146b7813b116d) (w 0x313404d833709ab 0x1c8c6ce83ef049e 0x1c0404884e5065a 0x93e33a80850dfa)) (q (w 0x135604d84d50009 0x1cda280c26d0dc5 0x13542808c6901ea 0x1c6c39087231c3a) (w 0x19dc024832d010a 0x100412787010cea 0x93e08388c081eb 0x3d475484510dc5)))))) (q (q (q (q (q (w 0x59c0ed8b29049e 0x100435d86770e02 0x3d604286fd065a 0x16442da813b1d91) (w 0x54048847b0b12 0x1cac22680468803 0x375c0ef83150426 0xcbc20082550ee6)) (q (w 0x1bf476282b304d2 0x7bc11486610e02 0x546b4813b001a 0x2a1c389893a8803) (w 0x1c4c32389e0889b 0x28642e589ea8a03 0x229443387ff0a02 0x36742c9844d0e5e))) (q (q (w 0x95426a84e506ce 0x1c6c39181df00c6 0x100432c86770cea 0x4ec00686610386) (w 0x1c0430d854d1ad2 0x21437e832d0e2e 0xcba07ac0f5002a 0x120dec1bd0136)) (q (w 0x1b3c007813b09f6 0x1b0c0b38037049e 0x1607a866f010a 0x340efc13b1ad1) (w 0x1b0c00280150d9e 0x7b4626400581ea 0x283c650864481eb 0x32f445d89a4865b)))) (q (q (q (w 0x313c53944018e22 0x1004226ca81136a 0x1ffc61b832d069e 0x1cbc45288a710ce) (w 0x3d430d835b0a9a 0x93c21883f307ea 0x16442c9813d00fa 0x1c5c75e84bb0b12)) (q (w 0x1bf400287010dae 0x1c4456440f5810a 0xcb42268a18865b 0xd6c39788a7186e) (w 0x16442c984610a9a 0x1c84741813d1576 0x4f433b86fd0e2e 0x1aec01e82091652))) (q (q (w 0x1c0436b86fd01ea 0x315c02240f5800a 0x375c3b9856508ba 0xfcc25a841b065b) (w 0x16c409e807d0862 0x100625d85890b22 0x2ca409e84bb0b21 0x100435d803d0412)) (q (w 0x1436b86fd01ea 0x10d446040f5810a 0x100476680f48803 0x32f220dc085000a) (w 0x1cbc45288670c8e 0x7040e1854d06b6 0x164c1f78225088a 0x3d438086d70e2e))))) (q (q (q (q (w 0x196404286fd0802 0xd6e002841b0cee 0x10c62c484af1b39 0x14042841b06b6) (w 0x26bc00c8a2686b7 0xcba222ca6d1322 0xfbc71e82250916 0x1420080f50b62)) (q (w 0x106c218835b010a 0x29c2042c005010a 0x1b3404240f59d12 0x2162608005800a) (w 0x2ec2112c8570009 0x2d141128d6f16c2 0xacc2f786e304de 0x89604280050bea))) (q (q (w 0x11041adc00b006d 0x1b64112441b8bea 0x89604280050836 0x1b8a1e8c3d1066d) (w 0x2d140834431810a 0x1fc493826f0566 0x2140028ec50862 0x356c04f4431844a)) (q (w 0x62c470444d8c22 0x321c198445d8312 0x117401b84791a76 0x1c04002813b0316) (w 0x41a245c431044a 0x184404f82b30f06 0x21400284310916 0x41c04f4225844a)))) (q (q (q (w 0x14c419b44318c22 0x14137809b168a 0x1aec01e848b810a 0xec416244af844a) (w 0x12bc3298c4d0e46 0x17bc11280850dc6 0xdf443e44af800a 0x110400582fd1a5e)) (q (w 0x1425786d90bea 0x19dc32c8701010a 0x474069437d844a 0x1c8c0d9826d02ca) (w 0x41c289813d0152 0x1844371848b0a1a 0x1243808085000a 0xf412286750cee))) (q (q (w 0xdf411280050d76 0x110600584c88367 0x1b0401e864f1169 0x117403c84791a76) (w 0x6cc36c84410276 0x89432c867706fa 0x6ce3808085000a 0x8a436c8e7b0379)) (q (w 0x896159800d0cc2 0x4ec0c5851b0dc5 0x6f2112c22500fe 0x3433086d91d02) (w 0x1c040d982250cee 0x31320dec005010a 0x1c8c0de8605187e 0x1438081b3044a))))))) (q (q (q (q (q (q (w 0x19745164085810a 0x2120d9ca8114e6 0x9bc5a240858dfa 0x105401b800b037b) (w 0x91433784c10566 0x2143618005010a 0x8a66228c4c844b 0x34302818b0312)) (q (w 0x21426082250d9e 0x375c2084085800a 0x9bc5a28005010a 0x2d1404f8431020e) (w 0x130415986e304de 0x13a42514225800a 0x112475d84170bde 0x1aec74083150426))) (q (q (w 0xcbc2c285871c7a 0x5433081ef066e 0x27c0428701044a 0x1b8c1378b4504d2) (w 0x7be00284c10566 0xfcc2c384710461 0x3132112c3a104de 0x1b8c1d085ef0a92)) (q (w 0xfc404280050be2 0xf400982250ca6 0x17c437181ef0d76 0x8c61f78085000a) (w 0x114411881bd1651 0x142f886e30742 0x1c040ed86bb010a 0x18420edc1ef0cee)))) (q (q (q (w 0x8240078225020e 0x130430842258026 0x1b8c04d81bc8463 0x89459482310c02) (w 0xf4042800503b6 0xd9a01ec1ef0d76 0x130437186611d02 0x1c0401e871b0e46)) (q (w 0x7bc33b8085000a 0x1b6420d403d8dfa 0x76e2f88ebf0be2 0x2fbc75581a91cdd) (w 0x19d436c8049116e 0x17bc2f881db0cee 0x3afc45e41a98e02 0x1844219850d0f06))) (q (q (w 0x76e26082b3013e 0x5c0f7c4cf0f21 0x2c72c85a3163e 0x233472a887d001e) (w 0x1b6433a86590982 0xf437e81a903b6 0x320d4c005010a 0xf436c81a90dae)) (q (w 0x6a61258232807b 0x2140edcbf11899 0xf6002803d0c0a 0x1304367800d0835) (w 0x11340de8834844b 0x22bc21982b30e02 0x27c1128611085a 0xf433780050982))))) (q (q (q (q (w 0xf42608153010a 0x1fc1e8403d800a 0x1430281da837b 0x2782002c085007a) (w 0x27944eb803d92ce 0x143c38989d913be 0x305c75b40858fc6 0x76e0028d210dbe)) (q (w 0x1401b86df081d 0x89636f8004806f 0x2a01bc037001a 0x8c600286e10dbe) (w 0x5c36a8503109d 0x233472a8a8f1cb2 0x143708225001e 0x2cfc33a81db0462))) (q (q (w 0x143708231006e 0x76e3708bb8806f 0xde00286cb006d 0x6f609d83b90379) (w 0xdc30483b902b9 0x19ac4ce4037800a 0x26e20aec9ef13fa 0x26744fd8a0104ce)) (q (w 0x3142112c9ed13fa 0x7b418382319666 0x1d7c3048aae84cf 0x35e46d286e686fb) (w 0xd3c15243ef899e 0x30413b8bc4881f 0x302208c819114a 0x22ac3ff8799081e)))) (q (q (q (w 0x1c544ef40c1914a 0x2cc473f440f9486 0x197c5c444159d16 0x2c0078032882f) (w 0x10c61a78df48837 0x11063038609001d 0x26a2224c2e312f1 0x36241768d791aae)) (q (w 0x2adc34d86e70dd2 0x8de11b88ce85db 0x2204586827715ed 0x2adc75c886705da) (w 0x1a6c56589aa85db 0x229c61b887517ca 0x306a226cab70e9e 0x31f423d8d6900c2))) (q (q (w 0x32ac5768d7888a3 0x122e0298a6e88bb 0x3272251c05314f9 0x346437084410016) (w 0x12be37f86070c12 0x181c25782b703b5 0x1a7454141db8c12 0x7ba257ca7714de)) (q (w 0x29f45378a830cba 0x13262a68a2914ca 0xed436f85391771 0x76c17986e1056e) (w 0xe0446441db8dfe 0x82400741098212 0xe0637f84fe8413 0x303a26accc913ed)))))) (q (q (q (q (q (w 0x13a638380531832 0x1d440c1800b0211 0xd1462941098dbe 0x27fc4e684cf09f7) (w 0x28a45328a7d1506 0x1c0c280c54d00a6 0x1bfc32c81db0e0e 0x29e46898a708a1b)) (q (w 0x2b2c499451b94fe 0x21c428d8795186a 0x344a298c54d161a 0x2a0c4ff8a15195e) (w 0x14c53b8a7d14de 0x153437081090eca 0x162c230850d0e06 0x1bfc1c081db0b12))) (q (q (w 0x143602984c88213 0x4242c985b90b5e 0x1c0c27441098dfe 0x76c08486730dfe) (w 0x13a63f48b4a8213 0x29fc4d98be5142d 0x29f40f78a828a73 0x7be0298a2914ca)) (q (w 0x15262c581830565 0x29ba039c07300f1 0x28a453e85858cba 0x1c0c280858780a6) (w 0x194e0ed86ff0e0e 0x15262c484bb0a91 0x288a329c6cb0ca5 0x6d44f346618cce)))) (q (q (q (w 0x14c54189ff142a 0x1cc1f8865703da 0x26c45f28a1480e7 0x1cc55b805314fa) (w 0x14c462088810272 0x1d843b286df0a9a 0x11842a487510dc2 0x2bfc38185890242)) (q (w 0x76c37f86530b5e 0x1ce36a81090702 0x4ec1958b3f106d 0x162c2c486e11576) (w 0x338462041098c06 0x42437086df0c9e 0x42603986030b16 0x164c2dc854d03dd))) (q (q (w 0x42632c86ff0212 0x2bfc721818115a1 0x34620edc60317aa 0x3362c580cd0276) (w 0x3342c985b90a19 0x180c37f86df02ce 0x33603981db0212 0x14040298b6f14f9)) (q (w 0x60458287030e0e 0x180c37f858b1882 0x1b7c066807303b6 0x164c28640cd8dc2) (w 0x16e437f807303b6 0x4e46b44073819a 0x1ce3658072819b 0x1ca084cc6d0dcd))))) (q (q (q (q (w 0xbec16340738daa 0x358471a827e83b7 0xcae58a841284ff 0x115a280c42707e5) (w 0x1b84568800d0836 0x1a1c56387948837 0x30a45638aca8a1b 0x162c2c8859308c2)) (q (w 0x1b8436f84130276 0x1c0c37f8a8314fa 0x1bfc0298a7714de 0x1e409f45498702) (w 0x143209fc06108e2 0x273454189ff068a 0x1c0c2a6805314ee 0xe0437f858908c2))) (q (q (w 0xfc46b446538a92 0x2bc417944b7896e 0x199e37f80730702 0x31f43a88b130efd) (w 0x1a1c2098461077a 0x1b8433389370dbe 0x229c43a854d0702 0x22944338d791362)) (q (w 0x194c2dc85491516 0x29bc4e68a7714fa 0xe0638386ff00a6 0x106e23784dd0835) (w 0x10ac31b810b08ad 0x82420d847b09ae 0x1c1c06585890dc2 0x1cc2ad85af0a0a)))) (q (q (q (w 0xe042f98aff0276 0x1944086845a8217 0x23da081c103058e 0x2734541828910ca) (w 0x2044213810300a6 0x2c0c0c1863709ba 0x42c2958c1b034a 0x1c1c05581590196)) (q (w 0x153457f855b0a0a 0x162437f80730e06 0x102c1c085f30b5e 0xe042d785f30b12) (w 0x362c4bd40738daa 0x198c4d740cb83fe 0x1ce36580728207 0x28ca085c4b70b21))) (q (q (w 0x96451c410d9d1e 0x7fe0298a3a82b3 0x3472104c05313fd 0x108428542598b46) (w 0x102e67184588703 0x102a20dc6fd09fd 0x39641fa885f0cea 0x30a46d48de91152)) (q (w 0x2a3c20d887d0fba 0x1b2c36a8017109e 0xcc01c852109fe 0x2be400588cd001a) (w 0x18243708e550882 0x1cc2e986030c0e 0xb7616e8a8c8817 0x106e4f78dcf13f1))))))))) (q (q (q (q (q (q (q (q (w 0x6d2210c65b0cc1 0x29845068a5f0d3a 0x10fa220ca6713be 0x11044fb445b883a) (w 0x29fc0da89e48883 0x28cc5518a5e88f7 0x137667d8a28896f 0x28a227fce8512d5)) (q (w 0x1092210c4210b0a 0x101421f86ef083e 0x1a2a212cd710f6a 0x10962128a250d2e) (w 0x1bbc2ee841f0f65 0x291446d8a23099e 0x29ba20fcd71084a 0x299453b8a290a06))) (q (q (w 0x244c69e89b0884b 0x29f40818a6c887f 0x1ce42c44103887e 0x15260f38ebc8a57) (w 0x1a3420f8bc11b29 0x1f3408684b9198e 0x2bbc4388c371056 0x225444b8b21164e)) (q (w 0x7fc7018719111e 0x7fc2128a890842 0x104439868c83ff 0x29bc4e689930d2e) (w 0x299451d8a77142a 0x10e402988e512da 0x7dc2308a8903fe 0x38c167831f0946)))) (q (q (q (w 0x126c23f809501aa 0xda410b81bf188a 0x2c6459b833707a2 0x1b7c5dc816b0276) (w 0x1b8417982b7076a 0x10620586cb00e6 0x76a0ffc41b13f5 0x142472841db81c6)) (q (w 0x217c5678bab0432 0x200440188750f9a 0x6746a78b8d070e 0x104c0b580c51326) (w 0x24a447281ed0dbe 0x285419d8a651c16 0x107e36f84128837 0x106c1728993018a))) (q (q (w 0x1b8422e89b1126e 0x27fc50a80731476 0x32e44348bbe8837 0x106c38289cc884b) (w 0x14c5258a7714de 0xbcc02080731512 0x30b2020c6cb0946 0x1d643a886df00a6)) (q (w 0x3252020c40b0082 0x248220dc7551cf2 0xee4198447f8eb2 0x307c3a8449b8276) (w 0xbcc1de841e8ab7 0x1b8402080530ab6 0x4bc19345858816 0x1e843e982190682))))) (q (q (q (q (w 0xf52193c7810f12 0x4ec24d83d103e2 0x140c53843418756 0xd045dc43d59456) (w 0x10fc0f74341856e 0x194432a84990a9a 0x76c162856f008a 0xeac03982f71cbe)) (q (w 0xbca0edc6cb0dbe 0x1b843a886df0682 0x7be2058585074a 0x65c49b8d7914dd) (w 0x27346f789930602 0xbcc36f841303b6 0x29f46e888a510ce 0x168c0f789ff0d96))) (q (q (w 0x28ec5258a771506 0x1042c2805314ca 0x10636a80730dc2 0xed436d8ba51771) (w 0xee43484197856e 0x26120edc6db0826 0x28cc50389bf1a86 0x2fbc5688ae883df)) (q (w 0x173400788368683 0x2e474d443f8772 0x4ec6b4858b002a 0x10fc039855b0682) (w 0x10420586e102ce 0x6f400a8d688173 0x2c2dd41678276 0x278468989e4837b)))) (q (q (q (w 0x37dc4fc434193c6 0x10fe4fb89fb13fa 0x2ba46228df3020d 0x2ba206fc0df11fe) (w 0x156e0c381830216 0x7ba2b7c0e51c11 0x14d44c5458585ae 0x104a29ac53d130a)) (q (w 0x76c21a843303be 0x1f1c438868c83bf 0x27341998bab042e 0x2c644c984610e7a) (w 0x39e407285910b16 0x1cc51d83b90276 0x107c06a847f142a 0x29f434b81df15d2))) (q (q (w 0x106c0ed8a7714de 0x299402086e10816 0x12fc70641db80a6 0x164409d813d0826) (w 0x259c5148acb08c2 0x104370840b14fa 0x299470a88a710ea 0x14c51d81db1506)) (q (w 0x59c20941df80e6 0x1b3402986e10816 0x14c5378a7703be 0x59c36d832a82cf) (w 0x59e0ed80530dc2 0x104c02dc8ff00b5 0x76c25d852a83b7 0x2e20edc3b50ea2)))))) (q (q (q (q (q (w 0x10402981db032e 0x2e620586e102ce 0x36841ac8cf11399 0x210443a8689042e) (w 0x39c45288a71326 0x1dfc5748dd10d32 0x2e436884bf14fa 0x2a0c0cb85a314ee)) (q (w 0x59c1da875103b6 0x299402086e10816 0x2e603980531476 0x3ec313827b06d5) (w 0x8e43e4885f0f32 0x16fc439887710f2 0x11842c58d130b26 0xb6c0ce80d512ae))) (q (q (w 0x264c5748e010a6e 0x140c514856f085a 0x1cc51d892911ca 0x299453789e702d6) (w 0x2c7453e8a770172 0x156c3a88759142a 0x102c02086e10826 0x5446a340fb80a6)) (q (w 0x3bc47f8ae9188a 0x102c209855b01f6 0x3ee02980410dc2 0x3ea0a8c7d7117d) (w 0x2e4020840b1036 0x10b426440fb8daa 0x3ec54185a30d96 0x14c53280731476)))) (q (q (q (w 0x2b2c53741678082 0x29f46e888a710ea 0x29dc5328a830d96 0x2e40b38e0108c2) (w 0x14c0398a3b01f6 0x261a020c6d50082 0x1bf402040b98e2a 0x19740848d1281f7)) (q (w 0x28e451a81591436 0x2fb44f74109946e 0x59e4fe89f91402 0x1e420cbc2a1046d) (w 0x1b7c62041db8cba 0x1cc01b86e10816 0x76c50d41df8082 0x28f451c8a3502b2))) (q (q (w 0x6d41ea8a7883b7 0x153423d854d09fe 0xa864b589e4846f 0x2874526865d02a9) (w 0x24446598a49148a 0x216c45c871511a2 0x4842c884610a62 0x59c701840f046e)) (q (w 0x5ac01b840b03b6 0xa8447581df06fa 0x1043ad80fb0a9a 0x8dc701416b80e6) (w 0x48423084410212 0x164c675858b1a76 0xdc205816b0213 0x15340ef837d00e6))))) (q (q (q (q (w 0x5ae07d80410eb6 0xc1c06b82ed040d 0x36640c082cb0612 0x380c20586550216) (w 0x3ec01b854d03b6 0x1040ef837d00e6 0x81e33b826681af 0xfcc09f8065032e)) (q (w 0x2c5c622837900f2 0x1aec0c081390262 0x19dc22685388263 0x3d209fc54d0cb2) (w 0x195c38081ed05da 0x14c4440854d027e 0x4fc38087d4827f 0x58c0c680d501c6))) (q (q (w 0x11c429885d10f8e 0x35a42c8858b08c2 0x76c70180d70262 0xdf404080370dc2) (w 0x23ac2a6804103be 0x1cc07d840b17a2 0x4c41f8843681af 0x35c2c9858b1a76)) (q (w 0x1b842058bd102d6 0x20407d8073006e 0x1043ad81df06fa 0x8dc22040d78e96) (w 0x2b2c4c641319c06 0x146c1a08c05131e 0x312c27488a710ea 0x14c440b8eb1081e)))) (q (q (q (w 0xfcc22a84610ad6 0x4fe33a875b084e 0x10440da88410445 0x31a408c8c4b1696) (w 0x3ac4380871f0e3a 0x11446b4812102f2 0xdf40408037027e 0x2f4406b854d03be)) (q (w 0x102c03980fb17b6 0x383a09fc0410eb6 0x5ae33a842704ce 0x5ac2288b831ad1) (w 0x168c5a4416b8102 0x4842208d5518c6 0x5ac09f85930b16 0xdc2058bd117b6))) (q (q (w 0x1d6c0ef837d00e6 0x1d2c06b80fb0082 0x32cc2868a4c81af 0xcec09fc54d118e) (w 0x60c2c884610c36 0x23ac0b3837d1d62 0x1d441de803703b6 0x1b2c07d854d03be)) (q (w 0x1cc020840b01ae 0x59c2c9858a82cf 0x102c06b87510306 0x231c6d3416783be) (w 0x116470780430e02 0xe0c2178bdb0216 0x35c3a886cb0306 0x3ec0ef837d0816))))))) (q (q (q (q (q (q (w 0x1cc0b38675006e 0x2fb44c840d78082 0xb6c4ca8983131a 0x195c40381e10576) (w 0x39428f87270a62 0x2ba428a846101aa 0xe14090810b0b22 0x76c21f8e030262)) (q (w 0x156c3a8837d006e 0x3ec2a68d4d0542 0x102c0ef80d70d96 0xdc08480730082) (w 0x1b2c2a68d4d06fa 0x10420581df01ae 0x156c06f80fb00e6 0x10620581df01ae))) (q (q (w 0x10206bcdc713e1 0x182461240418daa 0x3ee0d1831281bf 0x1452084c7bf1371) (w 0x17cc2c5810b0c62 0x9d462f41318082 0xcec68387de82cf 0x31d419c849a82d7)) (q (w 0x77e3568e18832f 0x3c005800d109d 0x8de1da87508447 0xa8602085f31881) (w 0xaee4bf80771371 0x19e45378dcf1451 0x219c32c8be51362 0xb2e4538c37114a)))) (q (q (q (w 0x229c43a8b950d11 0x104c09d83b9032e 0x1d8453e86990dc2 0x29dc02087571506) (w 0x2e344e6419780a6 0x7b40628e5f1326 0x313c24540c5877a 0x104c17980c51362)) (q (w 0x1ffc19f8a3b0dc2 0x37ec4538c37114a 0x1a64039819713fe 0x2a0c53b876114fa) (w 0x1043b28a150eae 0x31144f340c580a6 0x2ba44ff8107036a 0x4840c081390276))) (q (q (w 0x1a6406281310ab6 0x1d5c53e8a151506 0x1042f987610eca 0x1b84029841314ee) (w 0x31406f82f2818b 0x4c602986e10826 0x314098855b18bd 0x1b8402085f30826)) (q (w 0x31636a86df00a6 0x2d2a098c2db1325 0x10406286fd182e 0x1c041a781088273) (w 0x27b42c884610a1a 0x1b544fd89fd0d32 0xdc02085f30d96 0x4fa084c073018a))))) (q (q (q (q (w 0x164423087010f7e 0x4e408486cb182e 0x1bf469086e11b92 0x31401b85f30daa) (w 0xa82084c04100e6 0x1b8436a803706fa 0x4e606280730dbe 0x1b5408480df0541)) (q (w 0x1cc36f86e1006e 0x4e406280410eba 0x1ce26e8a3a8083 0x31651f8d2b14e5) (w 0x37e4fa80571385 0xb941a7859d1089 0x4e637e8a868213 0x2a1c1a7859d1be9))) (q (q (w 0xc5450c8a5d0dfa 0x27ac18c89970176 0xc444e88a3f060e 0x14ec06284f4827f) (w 0x2ec2f78d63145a 0x1c5452788030f2e 0x265c501833b171a 0x27444f58a3f0632)) (q (w 0x4fc0028a190622 0x146ff8307062a 0xc541838311027e 0x3940a5413f8632) (w 0x2ac0c786cd0232 0x37d43cd86cf09a6 0x1e6450c877b05a2 0x1ffc03b89971156)))) (q (q (q (w 0x29a42d18c0d114a 0x65e5438345147e 0x1bf43008aa50fc5 0x146422d8a2c8543) (w 0x10b43f142db968e 0xa8416d80e5013e 0x1ffc03b89971052 0x29a42d18c0d114a)) (q (w 0x2a045438345147e 0x99c4f58197000e 0x280c37e861b14e6 0x313409f872b000a) (w 0x1fc4516419784ce 0x7240b6818f1b9e 0x265c1b7862d0f36 0x219c3ff88090f32))) (q (q (w 0x2ac05d80b5017a 0x229444f88ab036a 0x9fc55486a7010e 0x28646768a8105a2) (w 0xd140cb87730ede 0x29cc1338a8713d6 0x1450186fd0c36 0x4fc3958a3f0aea)) (q (w 0x145c07281bc82db 0x293c36c825f0802 0x2a1c2ce8da90f1a 0x29cc5408a5d0dfa) (w 0x65e0e78bc6831f 0x6f625a84c10c79 0x184212fc60b0a29 0x62413fc60f0082)))))) (q (q (q (q (q (w 0x289c5f48a388543 0xb6e28f856b0ac6 0xb1c2fd85f711b9 0x262a176cce70592) (w 0xc4e2738a210a76 0x296c53385951479 0x16640cc432b8896 0x1ffc5c68a3e8333)) (q (w 0x197c3538d6c8667 0x1ffc7354341839e 0x73c5af8ad486d7 0x219c1b58deb136a) (w 0x10e451f8a73078e 0xdac1a7813886d7 0x19dc0b6818e86d7 0x2a043538cff136a))) (q (q (w 0x147c21c80c514e6 0x14ec4cb853314d2 0x19bc6eb418f947e 0x14cc534836b1432) (w 0xdbe51f853b132e 0x1bf40d9818f150d 0x63e21c886706de 0x6cc32286a70271)) (q (w 0x31453988671502 0x375c760436f8872 0xdac50c86330cde 0xdae1b784390546) (w 0x29a427885a30271 0x10e4062818f06d6 0x63e27e8841147e 0x25f44ea8d4513a5)))) (q (q (q (w 0xcec684879a86d7 0x277c2ec89dc86df 0x17ec2a8851686f3 0x285c2ce8a0686fb) (w 0x290c5f38a08870b 0x361c51543f1930e 0x296c34e8a548817 0x2c6c543441194a6)) (q (w 0x106e64d89e88827 0x9ae676826b1921 0x107e332840519a1 0x280a217c713150d) (w 0x1c4c4ee44378e26 0x7d61f681f4887f 0x1882226c7111485 0x378a22ac19d19a6))) (q (q (w 0x2a5c67f44719ada 0x373c4f0447b8e5e 0x27ac02089dc88ff 0x315a24dc5df0baa) (w 0x6ba25ac7730aca 0x6be31a863d02c6 0x13265a380e51295 0x296a269ce1b1945)) (q (w 0x13a65188a5112ce 0x14dc2678a911b9d 0x2ed227fc4050cca 0x1450f85950bb2) (w 0x13ac30a89831a1e 0x146e51689bd140a 0x130404f81890a31 0x10b433a85150a57))))) (q (q (q (q (w 0x27a29cc5550a63 0x2a1a29ec5130312 0x173a2adca3f0b46 0x153c591456382d2) (w 0x2c00688bc8b33 0x36d22dcc00f0a3e 0x2e6472c45bb8cf6 0xcc01c851f0a46)) (q (w 0x2c44d85b915f2 0x13b22dfc00d001e 0x16fa276cb27165a 0x2be42918e590cea) (w 0x3c464889b0b72 0x52a2dcc00d0016 0x1bfc2dc45bf8e26 0x3c1ad45b99192))) (q (q (w 0x2c6e0435b801a 0xc242e6c00f001a 0x16ee2b285ba8ba3 0x1b2c2eec7110295) (w 0x20c45d78e588be7 0x2ec2dc88b70fe6 0x34007800b1136 0x2be43a68d2f11ce)) (q (w 0x22dc56c85d10be6 0x17362e6830717de 0x240c2e8c54b1179 0x2c006800f0b9a) (w 0x2bf22e6c8ef0d96 0x1b2c2e645f38cfa 0x180e006892e8b9b 0x2d743e58c371c09)))) (q (q (q (w 0xbf43a6819d0cd6 0x39642dc8303060e 0x23342e680170aaa 0x2b6469780bb0aa2) (w 0x174444d8bef116e 0x239c006800f0016 0x2c6e086030ab2 0x2c222dcc00d001e)) (q (w 0x1b542df46078606 0x20c43a684ff0446 0x16e454c835b0cee 0x154472c88e7119a) (w 0x226c30185550ab2 0x3c2e680170ba2 0x17721adc00d0016 0x2be468f880f0082))) (q (q (w 0x5c41884cf06b6 0x34005800f0b9a 0x16e61ad88f289ff 0x52a2dfc35b1141) (w 0x13fc713414b8b72 0x13fe006800f0016 0x2ed44458ad91a5d 0x17545f788b70e2a)) (q (w 0x15ac473835b15f2 0x39642b0889b0b2a 0x34007800b09fe 0x15860a5804112b6) (w 0x34a42dcc5bf1531 0x19d424c856105fa 0x9fc27f8e590296 0x2c01c80330c2a)))))))) (q (q (q (q (q (q (w 0xd6c2e6800d001e 0x52c30385b88073 0x34ba0a5cbef116e 0x2ee456c881308ba) (w 0x173400b8bef1116 0x20c445b86d50446 0x1c54007800d0016 0x52c17e835b15f2)) (q (w 0x3640a88176802f 0x4ac0c883890bce 0x21f4084889a81b3 0x3400586fd0dfe) (w 0x4261ad8af9001e 0x546020895b05fa 0x239c18c86ff02bd 0xcc5f782a302a2))) (q (q (w 0x186c007800d0016 0x340058017103a 0x39a2005c14b001e 0x2be45f78d2f1d1a) (w 0x15a4473810906b6 0x2334020895b0016 0x17740a582fd0072 0x2324005c35b15f2)) (q (w 0x3e2ca8cf8801b 0x189a00bc24b041d 0x3192019c19d0a82 0x11fc4f140398d4e) (w 0x25e02180968213 0x1d420a5c4051305 0x320a8c3cd0982 0x10143fe415f877a)))) (q (q (q (w 0x1dcc39541778a76 0x1e4217ec30d0447 0x32186c4cf0b2e 0x227a1adc60d0c16) (w 0x1b7c00643cd8f9e 0x13fe1dd83bd08ff 0x158650c80411415 0xa722dcc2fb19b5)) (q (w 0x165c609429d8496 0x29fc29685d5033a 0x29244e5899114c6 0x197c4d3452d94ae) (w 0x197c4bc45bf94a6 0x6452245cd931a 0x261c4d28a1d145e 0x37c2cb84d48ba3))) (q (q (w 0x15c206fc54d15c2 0x135631d863909c2 0x15c636786cd0019 0x177651d859d14b1) (w 0x1caa301c6c31635 0x182618b86078ab2 0xb4c6008aed1c3d 0x314265460b839e)) (q (w 0x1f403d800c8c1f 0xa64106407980f2 0x62c60a407b8ce6 0x145c216857280fb) (w 0x323c1ef46118a3a 0x5f41e282b28c63 0x80c75e86e2878b 0x18c41e283dd051a))))) (q (q (q (q (w 0xf161d1800c8407 0x18c636b86d90019 0x29cc52f85d914a5 0x194e3888a408c6f) (w 0x264c51d853b1451 0x149421680998132 0x198638889868cb7 0x1492331c4c1013d)) (q (w 0x199e28f865b192e 0x2a0a29ac5351879 0xb2c4ff8ddf06ca 0x285453b8697115a) (w 0x28ec5428a591362 0xbdc0298a7d14de 0x19c436c809b1ade 0x3c4331826f019e))) (q (q (w 0x17dc2fc8667001a 0x14542e981890bde 0x149432d851f0a32 0x1452165c5350132) (w 0x17dc1b2c5190a7a 0x326232dc4330a2a 0x105200bc1d5002e 0x320eace6700fe)) (q (w 0x31921d6c3af075a 0x370a20ac5971afa 0x1a2e6ef86679676 0x28cc51881590191) (w 0x217c67940c9947e 0x1a4625b84f08d1b 0x11fa019c4cf0065 0x1d4434dc2750772)))) (q (q (q (w 0x1b84306800c8d5b 0x32306c6df0ea2 0x1b7c30683b9076e 0xcbc0c183c2876f) (w 0x30cc53643b9866a 0x13a452943c3944e 0x1bfc51f44e994ae 0x1ba62ca8a5c8d83)) (q (w 0xf0604080830781 0x2e9a377c70113a1 0x63c5164719869e 0x1e141fe87a28e37) (w 0x1c866be872e87fb 0x1c9e0be817b0599 0x1b1e36386c90019 0x8c60f686730461))) (q (q (w 0x1b26118830709f9 0x9fa2ffc5ff0019 0x17f42ff427f8982 0x177c02089d08bff) (w 0x3239cc9c1196e 0x1db43a045fd8bfa 0x52e0a589848e7b 0x17f23a5cad513dd)) (q (w 0x90a2fecb5b1606 0x1a744d542438522 0x1dd41f2474d935a 0xebc00643e5835a) (w 0x18323aac7510e9f 0x1d3e37086df0e9e 0x387403081631b25 0x1db630d89cc8ec3)))))) (q (q (q (q (q (w 0x2a0a3c1c053048e 0x91c3c187050c36 0x2c342bb8b8f00a6 0x344c43f8aeb0e8e) (w 0x197c5f2888110e2 0x3a401a42478d2e 0x267c00c8a04806b 0xaec4f840e99302)) (q (w 0x17fc58e42bb93a6 0x342c4e945778da6 0x1e23c2c71313aa 0x6450340a98152) (w 0x31323c4c9811376 0x1b4c0af478d8612 0x3a2bbc6d10aee 0x1c44504479b839e))) (q (q (w 0x1c442e889c08f67 0x25f400c89d68ba3 0x1ed64db899b13b2 0x26f23d9c7b31431) (w 0x10140a58a1f1b7a 0x171c1b847bf89d6 0x1f4e658857c8f97 0x38ca0bbc17712f1)) (q (w 0x96450647d588ca 0x125212cca17140e 0x2cbc2c2406f80de 0x281c4df89f10676) (w 0x1b8c040885c892b 0x1d4c1db406f80de 0x1f6e0f38adc8b0b 0x1f766ec8dcd1375)))) (q (q (q (w 0x28fa28dc51b1435 0x1d7c3a746e98dd2 0x30606087e88e9f 0x29fc53c83d514cd) (w 0x30624a8e030182 0x299c51e8c851401 0x285c4ca89e9139e 0x299c0198a2a87ab)) (q (w 0xce53f8a17132a 0x26623efc14b1319 0x267a3f4c9bb05de 0x1fa63f482e905ca) (w 0x1fa44c0844912f5 0x1fa60be8e1c8893 0x2040d385fb1c39 0x33c43ef84f08fe7))) (q (q (w 0xf342bf47df89ce 0x267400c89f8879b 0x1ff64f8897f13de 0x201e4d4801914bd) (w 0x199e22586671721 0x229223dc6a708f5 0x11ea407caa90682 0x2fb223dc66b080a)) (q (w 0x2a1c5168a730a66 0xf44f448139502 0xf638989d713ca 0x1ed638987b513c1) (w 0x275a40dc71113e5 0x27644f289df0a06 0x207638989e313c2 0x284c540851113f9))))) (q (q (q (q (w 0x373c5768e928a23 0x8a2418cd0f0a06 0x1e4020822981e6 0x3c41838212906b) (w 0x154456e8b2b008e 0x1e40f38677106a 0x35cc418839c81e3 0x70c24a80c10a22)) (q (w 0x83c13382cf062a 0x1f8c023850f0426 0x1b8c1348701000a 0x10433b854903ce) (w 0x10b411440c18dfa 0x26c03f80f10182 0x152456686e304d2 0x30633b804100f2))) (q (q (w 0x104078c2071899 0x195c0f6806e8453 0x5433b81071d86 0x1be02080c10452) (w 0x332060ce250405 0x3a5a066c0130102 0x181406642038976 0x356c2608202819b)) (q (w 0x33600880cd001a 0x21602086fd0109 0x10410380cd1899 0x212101c28d00de) (w 0x10d46a684011ce6 0x852042c06f0c02 0x12d402382070182 0x30618a86770ee6)))) (q (q (q (w 0x2b4c15981b107b5 0x38940ee805f01a6 0xc5400887010cee 0x343028d4c8363) (w 0x6c410a88b3008e 0x80c0608229010a 0x19dc0208005062a 0x21603780110e02)) (q (w 0x133c060c65d0dcd 0x219c61b810d0a36 0x14e448f88a5114e 0x142888d7316b2) (w 0x6c637e854d0082 0x2cac053c401014d 0x1c040d885510bde 0x2e2a037c08500de))) (q (q (w 0x3c2042c4050a76 0xdaa037c04100de 0x22ac22087990e26 0x37145ac891f0242) (w 0x1cac30d85510216 0x2b340a986f70c0a 0x19dc37e81dd0a92 0x143808229040e)) (w 0x42e03782950082 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089733908562725355524),(2,1144051209248342203),(3,1121528812863496361),(4,9187564039926101582008),(5,136903023509662),(6,13825851550),(7,29319808815912930834153497),(11,8560068465856640999560),(12,3726625148993387438105),(17,11363649243757330849812),(18,106115422937257),(19,2048711556803578913924463196241926),(20,8892344063958369992840),(25,7140032174809002039936242764709980),(26,873798943896756375),(27,136903896236219),(28,14020088508101866299483),(30,76171181973697008147112021),(31,145140366901257),(32,2089179),(34,11275534473),(35,13423018121),(36,13423149193),(40,15089778950057228369924),(41,121),(42,11476992165),(43,1711436585125765173),(44,93091900048575592447320089),(45,140202162446495),(46,15680241428791418167337),(50,13691617436),(55,75264487762128770266636440),(56,14942214005766452543494),(57,1117009269243183173),(58,14056981969857986076708),(59,11363577188362450542617),(60,13020446866),(61,8892199939422498898084),(62,118210789105823),(66,34156139355743491956580377),(67,4612172439626495467540),(72,1135019818925662388),(73,968374537346662553),(74,1148520721666203814),(75,75263602201309745218134169),(76,1117009269243445337),(77,1144046262452601023),(79,127557174870174),(80,968383334245195959),(81,693273021504083733080027897864),(82,116558635663509),(83,616564870026601585404011536531),(84,873787398487720084),(86,1085485720448458918),(92,117657945169944),(95,10182981046451145187346),(96,13577312604388529406025),(98,1144030867007455301),(99,132504104657065),(100,58491184140854552678671433657444139092),(101,819754098429468729),(102,75264266333643690304979091),(103,118210990366889),(104,954862087519248530),(105,954862087519273109),(107,594275298788421643018084974648),(108,27506272422468054115672089),(110,10256632915856673923090),(111,7707939643711617854788926981963901),(112,873798943896707223),(116,495234050352284223600847224885),(117,1630414673122517093),(120,139654688587945),(121,963857191877664914),(122,76171182126824896593199228),(125,77378373754329416634458265),(129,136355549347945),(130,37782916828106973918961705),(131,118210855977106),(132,107603031841645752912257078),(133,41376967994934578394824818114128289944),(134,107603253436822849469349984),(152,9150269673678358126647),(153,132505581052055),(156,139654687867004),(159,9372067502312316543102),(161,1013428126611857561),(163,17113776215),(165,7822320290747986255896),(168,9445881497456609804470),(169,132504976908446),(170,170159960976385043316248160892293860081668),(172,8855446078258770772049),(174,8855337977571915407418),(175,1148531167496429742),(179,1153061707440644271),(181,230482097533652512476831973162037199041240364193202180),(182,628948804149519847595990917246),(183,96718677547956825762471968),(184,1459212463790161989),(187,841850007206747510060953804840),(194,14056905430107817418793),(199,15533302540925483425845),(201,106389051217826615440695321),(203,257522056942901639629253287977),(204,106389051217826065684865049),(207,1148536116775297198),(208,37783101309038718083309588),(212,1053939631262097570),(215,633893310382795284248077254808),(217,1144046260170244201),(218,4612172442925231693850),(219,869298094726373530),(222,1153045214162182304),(229,35444715357133872064206818748589053145730460549124),(233,10773348923201055662114),(234,594281344155443531106915500168),(235,4612172441275964235802),(236,56826302738952798155849876),(237,623994323614104754400933937236),(238,98967590576290),(239,1711436585461522509),(242,954873082366689369),(247,6490925734386287186057427394478139),(250,72846340808347950198882466),(252,2048733840631423137338152290746374),(255,107603031922750680258486330),(259,16711606441),(260,16644522042),(261,64986551998831897546621080),(272,1342130966160039973),(273,9187523507530461880504),(274,5111761502068322764315268104388666),(276,136903896252585),(277,14020088508101865988149),(280,132503500677289),(283,1153061707239088311),(285,14020088496006164389941),(289,77380144655275690619691168),(290,1053964920901877919),(291,314470926080948848466913116201),(294,1711436583582212125),(295,9187491980683735482514),(299,130304208838818),(300,940910600448620944269822558272),(303,1148536666665377990),(304,11806208974138999431207),(306,732891939054790169103742320648),(307,136904768413865),(309,1144019870952112191),(310,103366643802266),(315,14020088505352482988085),(317,96718234826095758131191840),(318,96718677547956825762406441),(319,123160269340830),(321,1541621601013594069809542570573828),(322,15121510078609214046209153087049875460),(323,50516667710399487297460785818942865416),(324,9150449850652828827709),(329,2555776748051376639547262783062022),(333,633898146602654634422681567400),(334,1080961229026320552),(335,1080969475564880044),(336,1008928926440472727),(344,819723859242360886),(345,127557174812830),(349,762635144131242374202502119482),(351,1135019818724311220),(357,1117009267968376921),(363,7822284278442500808763),(365,6896635831924687816437028046512219),(366,819747499278868537),(367,864791195288543289),(368,102815747006615),(371,16644472884),(374,68010047315137820840108182),(377,16644751542),(382,9187523507530461880501),(390,37783101313563760939196489),(391,16118471665027722502496899308154044420),(393,8265096218104245723221),(403,234972470026251241507785255614542907455784168672247812),(405,1135030266031145053),(406,75264192573685146215563457),(409,1042422287689822696961709875225),(416,15532721522146049171497),(419,1711436584656003117),(429,140202699579566),(433,869297544702107805),(434,1044953875235848390),(435,9445602263834016809135),(436,139101912670395),(438,112163139592373),(439,19647221536770241075609620),(440,139101912703165),(441,8560118013149794607240),(443,139101912670389),(444,8265123229804727623734),(445,14228742341),(446,1121520016703086742),(447,16913465468),(448,6937391249767489132686006022586390),(450,9298113881829974696000),(454,628949709367843242010332536885),(455,96717644530285399425548319),(456,9372062987717371166783),(470,140201558548671),(475,140754602877115),(476,76773873942032803559751850),(480,1144028117692047546),(481,102767550005180365070368853),(482,927847638929727662),(484,7464206541237527701206335371026465),(485,75264487572959441022066772),(486,1715923141249425434),(488,8633932013241286017178),(490,5111721881337973624267111188856956),(491,139103322218668),(498,72846082535912671599263897),(500,999917878961881241),(503,2292179712603727452420973194027049),(504,7139962842307603423298379156488278),(507,495231026451139556304227049526),(509,254426609642326730393683722865885989214686525366779908),(510,65300373987152985935015287064147050500),(512,1121520017173307599),(513,13134644787616005333065),(516,1008923978503487577),(517,1135017065582338117),(519,123159665098848),(520,1135035763588440154),(521,1144052859521712237),(522,4612172460519766843466),(523,4612194980716792545321),(524,116561924366530),(525,1135035761172521014),(527,14056905428457476399145),(528,136352864542825),(529,1468220762355195970),(530,32342603052375556594769997),(532,999917878962151625),(535,139654889177143),(536,4612100385330925314068),(539,139650459451447),(543,119858982281306),(545,136904835399817),(546,72542928631195542101860405),(547,7822230227551531991077),(548,864790095777169465),(549,1008926177526521949),(550,123159664648288),(551,1053947874310463552),(552,70730351788226114873671831),(554,240188780772721990179609911321),(557,99139259521503218467774537),(558,34156102462244348481675305),(568,4612172464368527048740),(573,309519165702405862788157579305),(574,1008922873152962653),(575,17114185886),(579,1008923972798808159),(581,2031716),(583,54407270255861656078426177),(588,594281344819634416248291901576),(589,819708464871432246),(593,16644964464),(596,457394001761455872600189615078820624539673),(597,13577312604388730855503),(598,15938410262035792740422),(599,1135043461243666541),(600,1004423127856865454),(602,1121520015763841193),(603,1008922878186094661),(604,46527726490980527795162845075072548886),(610,9372063005311704694879),(612,132505581199513),(613,841876001768709347782824009796),(616,12396644407632502292552),(617,37782916652443498103365680),(618,42540326499454122751438858546780045464),(620,1891580569146892341),(622,1117002666804420677),(625,633898146602654643219580125360),(626,1080978823360118984),(627,954873082366664793),(628,76171182081803196117499977),(630,1032473428561960299613580075044),(631,9372026976514685665375),(636,254427431837355166972089606210977398781048151655628804),(637,37783101313563759798083637),(638,17047683198),(639,17114325175),(640,111064164892867),(641,4169446101350334767177),(646,72544182816113580782993468),(658,1117010369560379481),(660,1117015867253129305),(661,1044957723593728198),(662,5111761499046967572071316557004865),(663,8265096218102433816648),(664,136903694934217),(666,1117015867118518361),(668,16711868617),(670,1044957723526545559),(671,8265096208206829166646),(673,250089580155203019694128889862),(674,107599010113662765448470569),(676,127557241741475),(678,138554573144173),(685,9372081013107238641757),(688,105561572720704),(689,9298154428528259072189),(695,999917328266420377),(696,1974430),(699,1148557009375469751),(705,918840439406518426),(706,1148557009912258747),(707,136355549610089),(716,1013431976379097238),(717,12544195846072802320452),(720,118780540864369113610452996),(724,1711436584387518493),(731,810731503931039785),(732,968378385771700377),(733,9187564039926101622920),(735,981877085327663194),(736,123709890928812),(738,122608164495519),(740,109414226288823),(741,11363757335096324431908),(742,756688307866116120),(744,64685353669688806492799103),(750,9150566961835326505053),(761,9187564022331767832712),(766,9445881507352281538734),(767,140202833862830),(769,1144046804959993965),(771,9445854489604284416153),(772,9445854489604284489881),(773,30528513220554930210021401),(774,140754602877118),(775,841876001768709347787790073981),(776,74961665957369359715467414),(781,2039860),(782,30528955996465790372356121),(790,11585118262331840045098),(792,1925278),(793,75264524615074074403963049),(795,1144037465284968543),(809,119861129764954),(813,1044958823105355971),(816,117657945759768),(817,127558315720862),(819,37222805972195599452026996823521927188),(820,16644489343),(822,17047683254),(831,77380144848943669944123561),(837,4612172457220829257748),(838,129661463554730484421959705),(840,841866934382277266126244872277),(841,8265105231898758324310),(845,17114325179),(854,140754602934459),(855,12214853732),(857,1711436584656314445),(858,2271899778577775211282198008299524),(861,138554573168874),(862,9445602264933326889115),(863,138554371817629),(864,139654687866964),(867,16175161502),(868,1144046808785559678),(884,9371927890719908044893),(887,139654687866932),(889,12544348973408069525572),(892,66196621548103743476334632),(901,131955758121072),(902,864790092891062333),(903,14020088508102268690485),(908,762608846267896463795855589401),(909,15533302540930449915957),(912,4612172458870365184074),(915,100616455331999),(916,7600927854263769931926),(920,114857251076368393546211388),(923,105563922063512),(924,963869282814124084),(925,117658147291287),(926,9335115474518916210876),(932,13134644787616005398605),(933,881473761124828712499153420324),(934,1053934680170930216),(935,140204444410049),(938,9445881505703886594222),(944,633897843965326329546490314909),(949,4612100385330790957081),(950,12080578612),(956,9298240000219713241181),(958,9150512907099087233144),(960,14351864145614343290884),(961,6641336832123982061609),(962,37222684228238815447060154657620344888),(963,2793753),(964,524944611737855207966650138665),(965,14942159955973048942596),(966,1144051208912576665),(967,15089787958356128956422),(968,4612194984565888745552),(969,1896066026564132884),(970,1711499815500619836),(971,3514709),(972,3547457),(973,250093207744462728460457287705),(976,14315015698961427202052),(977,14499483139698522718212),(978,14610163604140780027908),(979,14794640053176776130566),(980,14942204997467551956996),(981,4828646273487268707177574572442548048733716484),(982,14351918195407746891782),(983,579387977797812130688010534940),(984,1896029738250698771),(985,139652339597376),(986,64080447956958929583538303),(987,4612194980716792586308),(988,3121433),(989,3121467),(990,3252501),(991,6896559067551628863142590837071941),(992,17047683286),(996,3449113),(997,1139534415615500477),(998,3514649),(999,3383643),(1000,3186971),(1001,1535779156154605642),(1002,17780270328602092265278209970992627716),(1003,3416379),(1004,3416411),(1005,118210990252195),(1006,864790094702649399),(1007,841863307161880392237333520437),(1009,76776087785529172307804286),(1012,5192891137763953291644848660013215),(1014,3547433),(1015,3186987),(1016,9187383865151929393300),(1017,633897843965299307398567567519),(1019,14020088508102268952667),(1022,64080447974966729948741685),(1023,3449141),(1026,3547445),(1027,67706044436820298564018201),(1028,3383611),(1029,37782916774056083151298585),(1031,4612194980714980483113),(1032,128656552321218),(1033,628949711138946845868563333205),(1037,117660227461178),(1038,72544183262027124739326079),(1039,2711877),(1040,106389051217824414873919509),(1042,58033051441885882312204330),(1044,3449161),(1045,3481929),(1046,3514697),(1047,3187019),(1055,111225344855152482161532969),(1056,3449173),(1060,3383639),(1061,3449175),(1062,30226023524740091458338844),(1064,873803341943267476),(1068,2892123),(1071,3514721),(1072,11363577188362316185625),(1074,1116998272918429749),(1075,3449189),(1076,2924885),(1079,968375087236718745),(1080,3416427),(1082,3481963),(1090,138552827437180),(1091,9445818463007429746864),(1092,15975335278127637405721),(1094,139654889914492),(1096,102762421323924269040869396),(1097,41210956487186993291531205094705529025),(1100,4612167960768899620909),(1102,5030631850959552173713070651957352),(1105,1139516821147672730),(1110,314470926117842338263599636521),(1114,1058466322244468931),(1116,1585320401323098129),(1117,11363649248705603084329),(1119,11584848046354197815322),(1121,986394981894971547),(1122,77077323035183657678020761),(1123,140204444213335),(1125,968383333573910686),(1129,986407080079646870),(1131,93091900251240875556249641),(1132,18776927656597554358921924727409786884),(1134,113262516822174),(1137,29319919505400516070252573),(1140,14020390286112150356027),(1141,1008923978503880793),(1142,1589821251902939156),(1147,4612172440176251281428),(1149,37783101282013821784203305),(1157,968378385838825619),(1159,131957099831405),(1163,940911205944674543591455359102),(1165,1117015866313211993),(1167,940910600817609879935061016701),(1168,1153061707239137467),(1169,72846082657525255842046111),(1173,102266796236858),(1179,1116993324109987880),(1181,100063880609846),(1183,1004407182790541471),(1185,77076917053675704140742808),(1187,4056932568687735245241479412228150),(1191,30528513220560428238020649),(1193,14020088496006164389947),(1195,100065961246871),(1199,7971749568271295158981466295238660),(1201,968387181864665239),(1203,4612194980717128228937),(1207,13134563722822712467501),(1209,4169446101348388446249),(1211,14020507397294648033377),(1252,8633886943155789275188),(1348,1117015867253227609),(1353,972895730301067417),(1354,837768498012176421),(1355,3121509),(1357,94909827262544455701856282),(1358,14462598659850004201478),(1359,1582191371073917402547305542893572),(1362,122060287959241),(1363,1711436585125814325),(1364,14020088508101866037301),(1365,869299194237984922),(1368,1153061706769375391),(1370,549711876443434446675173130396),(1371,131954818482281),(1372,3481957),(1374,8264952076524132671509),(1375,11363460092572981239833),(1376,954869236425367636),(1378,3383659),(1381,1630371791766331466),(1382,136902486597795),(1383,1630365194696564778),(1384,17114390686),(1386,13134550210373489336356),(1387,11363757331797856657444),(1389,118211795820694),(1391,9187478466035421986971),(1393,169328549208069),(1394,169336870731781),(1395,1711436584387829820),(1397,3383679),(1399,3416405),(1400,122060220833993),(1401,2793781),(1402,999917878961954975),(1405,1711436584656052269),(1408,1058467972921188506),(1409,140202833617055),(1410,986406529182982294),(1411,1148541614467752086),(1412,9408708773487305867414),(1413,869299193969549462),(1414,3416445),(1415,1148541614937350327),(1416,122060220686486),(1426,113262516879511),(1427,3416421),(1429,1013430327178879126),(1430,3416373),(1433,1044940129259937958),(1434,100617462030486),(1435,1148521271623344282),(1436,869297544769233046),(1438,3121461),(1440,169882935853116),(1441,9297969753449839763493),(1446,11585118262331840045082),(1447,101167352062102),(1448,140204444491991),(1449,819754096348921913),(1450,7969853728537095381128),(1451,9445818463005818880169),(1452,5152356028814992302041032736047228),(1453,1153061707239137463),(1455,1144024264971460649),(1457,1715930838636208164),(1458,121510263562434),(1459,1121515617716535382),(1460,1121515610938540118),(1461,8892375600701774520488),(1462,1153061707239186625),(1465,104465886945430),(1466,9445602261634255159357),(1467,11363649259700249501721),(1468,1720444882952659003),(1469,32644723700696387932299305),(1470,32644834507272614469509145),(1471,968380583385489559),(1472,1607835650412421188),(1474,32644834507274265884696596),(1475,196271215050844),(1476,4612194982366664163396),(1478,11363577191111565156377),(1479,1711436585059000412),(1480,1711436584052072501),(1483,841866934382196247516467134518),(1485,77380439803184168842821785),(1486,122609372291223),(1487,4612122914324849532953),(1488,106115624263849),(1489,837759151493054619),(1492,140200686051497),(1493,84628386424216047893815318),(1494,842274297670394025),(1496,104465886994582),(1497,15771877527),(1498,29319919527918514207105049),(1499,864793391560163391),(1501,563008784071884842),(1502,12544240882069075992596),(1505,1711436585126076501),(1508,999917878961758361),(1509,111225344855152483302449200),(1510,13577312604388730871881),(1511,76473450434700799750308000),(1512,9298167941526634266821),(1515,127556637876387),(1518,12986944727088997507152),(1519,12544240884268300673097),(1520,4612172457770585071684),(1522,13577312604388730609705),(1525,15532667476201741656105),(1526,37783101282031965873807433),(1528,1121518915715260575),(1529,1148524020133863590),(1530,4612100382582213353492),(1531,8302003213204337139848),(1532,30528513220557679190515753),(1533,114855037223830736052527196),(1534,106389641527147773230243913),(1535,106389641527148872808964169),(1536,11363577186163292930073),(1537,106389051217826615239647257),(1539,13134568226422339837993),(1540,968391031162069145),(1541,68623586047581057877507917969444880388),(1542,1711436584052023349),(1544,3121505),(1550,1080966173539803194),(1552,563012083009421354),(1553,138550679953532),(1556,1711436585461702748),(1557,1148557008100139191),(1559,257522057127387094765193830441),(1560,257522056942901639629588832297),(1561,12544240887017348177993),(1563,3481969),(1564,106115154305177),(1565,116561924382917),(1569,9371950397727291424942),(1570,104465886896278),(1571,990912328102264981),(1572,117660226895927),(1573,117660227911738),(1574,17047404726),(1575,13577312604388529283113),(1576,104465954169001),(1577,4612194984565888647228),(1579,9445854480807251943593),(1580,4612194982366663901232),(1581,123156108107928),(1586,1711436585126076507),(1587,855787295844130979),(1588,116560313409685),(1589,1153058407294771353),(1591,117661971939383),(1592,628948804481583762769324810409),(1593,819747495520706613),(1594,1711436585461702716),(1595,11363757330148387692569),(1596,1139539911093215405),(1597,77380144799411771899748512),(1598,999919527357005975),(1599,864793395117137981),(1600,65289410679062857581273236),(1601,8892344071655152599094),(1604,96717644530288698296016921),(1605,9150395774467387613225),(1606,8634085152667758051421),(1609,14832672962),(1615,2292152470062705267505270049783812),(1618,17114054807),(1619,9150593986731625611357),(1620,1144037465285902431),(1621,11363649248705535975465),(1622,819754099503210553),(1625,140202094706774),(1626,8265123247402617921620),(1629,14362337380),(1630,17047404644),(1632,139652339761236),(1633,117659824807988),(1634,1008926177660534879),(1635,99139296414993015154343943),(1637,21103076649220553042591711637287256068),(1638,13577312602188096593961),(1639,96718234826099056934559785),(1640,1715930838636208196),(1642,13134824943146375118949),(1643,9187564039926101622980),(1644,1116998272919437369),(1645,968378385838825625),(1646,968380035508920473),(1647,1013430327178879174),(1650,309517654766546325379436159044),(1651,999917878961954969),(1652,999917329071923353),(1655,6198790602642570936341),(1656,12544222869869589602329),(1657,106389641527148872808865817),(1658,7140002437647005208856540536709144),(1659,13134536690777708634148),(1660,29319845709401078253256729),(1662,106663500800151),(1663,107598382910851808959569961),(1664,557140121178963522489754591383),(1665,112162871140533),(1666,309517654766546325379436159049),(1667,11363577187812761837597),(1670,13577366650333239771184),(1672,954870333856481429),(1673,1630365194696564810),(1674,118210990366873),(1675,27808540860932401333182484),(1677,927842140230459543),(1681,12544200349672429494291),(1682,11363577187812560371741),(1683,534854781291855223646099546248),(1684,1148554809076883639),(1686,450407246569324568),(1688,309514329630070912962005499929),(1689,792320013149539043741067051033),(1690,14020939695025891532845),(1691,1080978823360110792),(1692,10920940896787183771655),(1695,812120101089475198925517692953),(1696,12765583799854018551837),(1700,819738698890780713),(1701,96718751551107552183230505),(1702,136904097587401),(1703,29319587364915352709799961),(1704,309514329740872988889262284853),(1705,11363577188362316226585),(1708,1008875043591921760),(1710,194072191795292),(1711,123157517164640),(1713,123709958054089),(1714,1116998264529788969),(1715,139653010604128),(1717,93091900179183281316896793),(1719,104465954169007),(1721,628941247625155879530505896036),(1722,11363577184513220182041),(1723,136901949841577),(1724,13134590746069744132137),(1725,96718234826099057001693231),(1727,1116961435118608493),(1728,13577366650333038420048),(1729,1080967826297438376),(1730,16710926420),(1734,15532721495754548740121),(1735,11363464596172608577555),(1736,1121496923871936648),(1739,309512516130751096919064748057),(1741,1711436584655953965),(1743,70730056518709450185252950),(1745,633893310309008307953239031960),(1748,37783101282031965806698569),(1749,15532644956004581548073),(1750,42540407629094653052096358730520002736),(1751,139654889652348),(1752,12544200349122673680409),(1753,77380440019376194557911200),(1755,26599504284292136235868180),(1756,26297272829388478942191641),(1757,12544177830023884349465),(1758,12544222869319833788441),(1759,75264524574546076341141640),(1761,12544348970109601751060),(1762,628949710548705114994840371326),(1765,14020088499304699224117),(1767,13134590746069744394313),(1768,14020088508102268952661),(1769,16783227622449898147299546207893897220),(1770,14056711752231344865312),(1771,1121523865665151129),(1774,240188780772717486579781115929),(1775,1711436585126027349),(1776,9445854489604351402137),(1778,309515538334565629152750641193),(1779,37782510914146418796437529),(1780,37783101309053563638030404),(1781,1121528813467279513),(1782,11363757335096391540756),(1784,13134644789265474297892),(1789,1711436585125814331),(1790,927843789497942074),(1795,106389051217826615440973855),(1799,9187415407944057520296),(1800,1139516821349032106),(1801,1711436583985127484),(1802,14020088504803331416149),(1803,75263934175139728844816520),(1806,633897843965326329546490314912),(1807,13134536690777708732457),(1808,1121528811856863385),(1809,927845989125177494),(1812,623979815249778180857082904730),(1813,8322482276),(1814,869297544769233062),(1815,1144019871287656606),(1816,68009198652322638539915417),(1819,176480005750844),(1820,37782916652445147639250992),(1821,37783101313563758791401513),(1823,1441187618913452049),(1826,1013430327111508121),(1827,8191322743263447990422),(1828,968380035307593881),(1829,1080969476504428716),(1830,12544200349672429494301),(1831,11584848044704527540250),(1833,864791194214801465),(1834,954876382378442836),(1837,139652339515518),(1838,140200014717079),(1839,104465887043753),(1840,1148520721666203801),(1841,1878069771338784859),(1842,14020534422196785750076),(1843,594281343638898662748470952072),(1846,9445854494552153727129),(1847,616562149537548458132774264968),(1850,13577312604388730609711),(1851,1153061707239088287),(1854,9187446935889221238937),(1859,13577312603838773469225),(1864,7822284278447064383545),(1865,762638771867976949219611312224),(1866,8560081976655522889765),(1868,109963377631304),(1870,11363577185613537116185),(1874,9187491980684071280793),(1875,138552827412535),(1878,76170148956027783652507772),(1882,257522056942897136029961584676),(1886,15570952358),(1888,76774611865835098239860862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475908 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2443a8acb0971 0x2d6448f88a5114e 0x147c2a884611ae6 0xd9425880d518fa) (w 0x41c03c800d160a 0x1437e80cd0d9a 0x8440f380cd8082 0x1bc33b828f0216)) (q (w 0x42e3808229040e 0x19dc0f381eb0199 0x1c04114820700de 0x1bf43c28dc48363) (w 0xb3c020800504d6 0x2cac053824e83d7 0x29e0f585510bde 0x1439284510a2d))) (q (q (w 0x15240a986050082 0x19dc10980a7002a 0x1c04114820700de 0x702053c0470362) (w 0x1414a82350362 0x814037828f0082 0x33405380470216 0x1bc33b80a7051e)) (q (w 0x29e3808229040e 0x29c6a686050ae1 0x162a053c06f0452 0x17cc302865515be) (w 0x1b346d68047001a 0x1c33b85510aaa 0x81c14c8771062a 0x18cc2b640cd8d9e)))) (q (q (q (w 0x60c006410b800e 0x162462d84bb07c6 0x12d46388dad0b16 0xa6436780cd0216) (w 0x1bc05383150ee2 0x19dc37e80410e02 0x81c29c881c80df 0x8a42ac816d000e)) (q (w 0x1bc33b80411bae 0x1dec3038c4c814f 0x1142066c0410dfa 0x17bc32d8b2b0802) (w 0x3342b48041189a 0xc6433b8041000a 0x1610380a700de 0x29e18c80e3169d))) (q (q (w 0x3362ac80e511a5 0x142b880a7189a 0x1bfc002c06f0082 0x277c24d89da814f) (w 0x26dc17289d481c7 0x138a0c1c7dd12fa 0x6c612b81dd00c6 0x36420e0c6fd14fd)) (q (w 0x18c405341dd8386 0x1bf401e40cd819a 0x14e451c8a81040e 0x1c4429c8a4883d7) (w 0xb1a101c05314fa 0x36c2102c3091cba 0x8144c88b7715e6 0x2924385859d118e))))) (q (q (q (q (w 0x14e453f8a6d1472 0x26bc37e86ff0c36 0x14c53e804114ae 0x81c29c870a840b) (w 0x816102805314fa 0xd3c5c88b3d1175 0x2a0211ac5970453 0x29f2101c2050406)) (q (w 0x3112102c0530dfe 0x1112083c1070a26 0x28e438989e5040e 0x2a0410189cb040a) (w 0x29f4380805314fa 0xb0c723420380a6 0x2841d486570cc6 0x339c0c58e7c840b))) (q (q (w 0x93e2ac8a93086a 0x93c083c90b020d 0xc242ac8ce71526 0x29244f28203049f) (w 0x29f454087110e26 0x1d45c8420380a6 0x95e5a082a480eb 0x210437f83c31471)) (q (w 0x298c2cb8b91114a 0x295c3af875d1426 0x29fc29c82030082 0x298a134c7011396) (w 0x15345a88a391a0a 0xc645368ab714ea 0x9a439586d50dfe 0x80c513855914fe)))) (q (q (q (w 0x27f2134c6fd0a72 0x21b44028ad7076e 0x29d416981cf0a8a 0x279438086d51396) (w 0x29b432c8203049e 0x29fc1348677135e 0x73c03a426b8dfa 0x165c38089cb00eb)) (q (w 0x1d745098a6305b2 0x1bf453f826b0ebe 0x9a433b8a6d135e 0x2794101804114ae) (w 0x1c044e54269849e 0x26bc103870a84d7 0x22943ff82691956 0x165c4fe826b1722))) (q (q (w 0x1d7c509875d14c6 0x10452b875314fe 0x21041e1426b94da 0x9a438542c3914a) (w 0xdac1848e6086d7 0xb0c5c8426b84d6 0x1c0439589cb0cea 0xc240208a570b2e)) (q (w 0xb0e13586ff1472 0x1c0442084d91395 0x28e4161856b0786 0x10452b85970dfe) (w 0xe7633a872a8587 0xb0c1b543b78ad6 0xe741e142c394c6 0x2e3c452884105b6)))))) (q (q (q (q (q (w 0x28e453686d514ea 0xb0c50983170dfe 0x10452b8a630b2e 0x17f469342c384d6) (w 0x19dc3708b030092 0xc5c6eb81ad0cea 0x19642a242db8ad2 0xc24103872b135e)) (q (w 0x2a9c45288670e16 0x272c53682db1426 0x1b543808a750a9a 0x9ac13482c30ad2) (w 0x70610181c10e5a 0x295a03ac2d900e9 0x39c17642698082 0x175413484ee84d7))) (q (q (w 0x32134c5070c2a 0x168c67842c38dae 0xdae2ad8a6885db 0x11064c585d91311) (w 0x26145038d311465 0x114651e8a3113e2 0x284a24ac28109a5 0x2f94502449b8a5a)) (q (w 0xebc00544b1979a 0x1d7c36e87510db6 0xd6c73b800a8973 0x139c1898a328017) (w 0x262c2208cf48627 0x7044c844419306 0x126e0e0849a89a7 0x296c53385d51499)))) (q (q (q (w 0x143e2ca8e0689c7 0x268a1c2c3851415 0x3ca288c9a70b3a 0x440a040f38022) (w 0x50600981408023 0x1e2009c01301a1 0x30c03c40d1827a 0x3b607680788187)) (q (w 0x186a03cc13700f1 0x1040b641378546 0x5b61728718827b 0xdba00ac01503e9) (w 0x1a1428641f585a2 0x14362a98ce686df 0x144e02b87bb0c59 0x82650086fd0411))) (q (q (w 0xaa228bc5ff0ea1 0x10146dd42a9816a 0x64e2f181928a37 0xc0c5f88ca5058d) (w 0x267411a89ed1a52 0x104463820713ea 0x27e430d87111406 0x211c444899c8a5b)) (q (w 0x93c4bf82ed040e 0x186c4fb852d13e6 0x27fc37f89f113f2 0xbb64e9820900a6) (w 0x3ad2296cc1d0e5d 0x37ac4f78a95080a 0x375c32c89f91c42 0x36a41db89ee8a93))))) (q (q (q (q (w 0x27e43b9854913fa 0x203c103899c8a93 0x28044fc861b13fa 0x19ec3a5455b8dfa) (w 0x37ac3958a950cb2 0x2294433855b0ede 0x15a42a489ed1722 0x1c0417689d30612)) (q (w 0x1bfc4f889f90c36 0x1ff22a4c6fd1402 0x27b418180090216 0x21044528b910a5a) (w 0x274c2a4897f1b62 0x280430d870105da 0x141c37f89f10dfa 0x1b3c0bf8dfc8217))) (q (q (w 0x13846d9842b0c6a 0x1143fe85bb0aca 0x10ae3b7861b0dfe 0x10ac18485690e55) (w 0x164c176876f0cde 0x311a215c9d3040e 0x12408f863f1a6e 0x3a941db81ad0be2)) (q (w 0xe7208fc7730ad2 0x1dcc08f87fd0aca 0x10ac2ad89ed0606 0x164c2ce89f5040e) (w 0x186c17689d30216 0x1bfc4f886fd1402 0xbb62918b808217 0x30cc1cec6ff13e1)))) (q (q (q (w 0x14c4ff88410b2e 0x1b0c053442b914a 0x152421589f48a93 0x10ae4f7805313fe) (w 0x337a2adc10b13e5 0x104501881b085a 0x1bf4500859d13ea 0x1c4450145fd8aca)) (q (w 0x28042ce89f50082 0x1bf450046078dfa 0x1dcc68086388caf 0x89231cc5ef0aa2) (w 0x54c133815d1766 0x18e449580ed01de 0x27d42f78b2b0802 0x196c5018a010b3a))) (q (q (w 0x27cc2a88b510dfa 0x27dc2c985fd0c0e 0x27b4407865682a7 0x8964ce89b902bb) (w 0x1d8427284931569 0x27d42f784010c6a 0x1dcc37e8a010b3a 0x27dc2c98551044a)) (q (w 0x27e433789fd0cee 0x184a112c1530cea 0x18fc08f81890966 0x6b418b82db023a) (w 0x5742b487731d4a 0x267402482250ffa 0x19dc33a89fd13f2 0x164c4dc81530cde))))))) (q (q (q (q (q (q (w 0x3f208fc9f709d6 0x47a0a9c4f50f0e 0x168c104411f8e02 0x3ca08fc39d023e) (w 0x61439740f3830e 0x1c045cf89b882bb 0x1bf450086ff13e2 0x22444fc422593ee)) (q (w 0x26e405d811f1082 0xb6e37f89f10e02 0x27e470a86c313f5 0x27c44fb86fd1402) (w 0x27bc16d88a50dfe 0x77415d42db92fe 0x18cc4f68c7f02da 0x36c442388050ffa))) (q (q (w 0x1c042a889b913e6 0x47c4bf804705b6 0x1bf450086ff13e2 0x27cc38a810a83bb) (w 0x7760ee85590577 0x7760ee85550575 0x1e5c29c8db113e5 0x3a74305880313de)) (q (w 0xc0c4fc897f13a6 0x1cac4ce8a95062e 0x1c043b880071372 0x19bc37f89f1023e) (w 0x47c21842bb83ba 0x26e405d86fd1402 0x27c415d89ed0e02 0x2a543b542db8dfe)))) (q (q (q (w 0x1cac16d89d3060e 0x894380876f1372 0x1bf4500866f023e 0x77615d89ed03ba) (w 0x8964e9824f0ab5 0x10ac16dc53913e5 0x37ac42089f70de6 0x95c4ce88a50a86)) (q (w 0xb4403a8b910862 0x47c4a28901069e 0x1bf450086ff13e2 0x25fc11289f913da) (w 0x26e203ac2bb03ba 0x27ba03ac0750e02 0x27dc624853912ce 0x27f437f89f11bae))) (q (q (w 0x10da0eec07513f2 0x27c429c81ff0daa 0x312c03a89fd0dfe 0x27b455488a510ce) (w 0x1d44fe89f903ba 0x77630d8657056e 0x229437e852d1401 0x26e405d88911082)) (q (w 0x27c408f89ef0e02 0x7744bf80750dfe 0x776624853913f2 0x8220ffcb891401) (w 0x47c38089b908f6 0x1d44fe86ff13e2 0x27bc33b899d13f2 0x88a0eec1dd0cea))))) (q (q (q (q (w 0x1bf40ff42098606 0x47c4fc84050cba 0x1d44fe86ff13e2 0x42c16d407593de) (w 0x2cca03ac1dd00ea 0x42e0f68ba105fe 0x47e216852b1549 0xc3a0eecb330589)) (q (w 0x7fe30f8621091a 0x88e2a384350a29 0x50667e81810281 0x5060a081810021) (w 0xbdc1cf8b391556 0x14c257422586c6 0x6ac14b80648577 0x1dd41b683df07ba))) (q (q (w 0x263c34e898c85b7 0x273c38084ae861f 0x265417482f5073b 0x27244e3442b9366) (w 0xbd430d84ae886f 0x10ac187874d05d2 0x12bc380843685eb 0x2844215c2f105c6)) (q (w 0x283a23dc74d0d3a 0x10ae3a6847b0856 0x285c17882e30739 0x32178c42b1366) (w 0xaea1cec3a70752 0x10454343a78e02 0x2ac70b832b0e22 0x293429184f109ea)))) (q (q (q (w 0x1e5c1278a3d059e 0x28f42058ad510d6 0x12451586ff0cca 0xbac20d84af1c42) (w 0xe9c4e78b4305a6 0xbd42a68a711366 0x1a7451142eb85e2 0x1a7451a43a7944a)) (q (w 0x30e42b8442b946e 0x153421b82d30836 0xbac3a682f105ea 0x1a7452242eb8e02) (w 0xbac15d42f1948e 0xbd634e8a6085d7 0x213223dc7110825 0x297a246c6a50d3a))) (q (q (w 0x39433142f585ea 0x104a249c5190a2a 0x13963ad84b38e26 0x106a295c6ff0855) (w 0x15641278e6d09ca 0x14aa272c90f0e5a 0x139418785411b2e 0xc3a1d3c539074e)) (q (w 0xe9e27283a705ca 0x3542272c6cb121d 0x1bc2d184110bb2 0x1bfc28f84c30856) (w 0x1dc400386090df6 0x243c33e86950532 0x1394209871105e2 0x29c208406f8e5a)))))) (q (q (q (q (q (w 0xbc4037844f074e 0x1cb427284130e22 0x2e7c127830e80df 0xbc420d86ff0856) (w 0x10420987110e26 0x1b2c31b43a78e5a 0x10ac0b584670afa 0x24744b086a30dfe)) (q (w 0x7143ff87cf14d6 0x227c00f8249039e 0x165c5738257114a 0x185448783a70822) (w 0x1bc175874d068a 0x139423d416b8e5a 0x1cb430482f1038b 0x10aa124c90f0ee2))) (q (q (w 0xbac1a286ff1bce 0x113c124830f0e5a 0x243c337806f02d6 0x5ae39681c480df) (w 0x14645cf854b0855 0xb341818655089e 0x1bc03a83b3058e 0xc3c21b837d05ea)) (q (w 0xbc4077824f0e02 0xaec487857102d6 0x17ec006406f8e5a 0x1b2c259416b8bee) (w 0x1cb4037841b121e 0x716270867e80df 0x368a124c4b50c65 0xaee03084df093a)))) (q (q (q (w 0x1d6c36986d10015 0xbae6ea87328017 0x26f2178c5fb15e9 0x288c4d08a05020a) (w 0xe9e3a18202861f 0x1c444528beb1349 0x32ec66186a700ae 0xe9c03a8743111a)) (q (w 0x106e37085fe8827 0x270221bc75d0d5a 0x229439a83450e02 0x2da420284f11082) (w 0x147c30a859d00de 0x1045208565143a 0x1d42a8855d145e 0x1b8428b444f886e))) (q (q (w 0x113a259c75d08f7 0x1b542a88ea70e2a 0x113c46389da889f 0x13fc25985510dfa) (w 0x1e24502444f8966 0x145e635898689cb 0x2922295c6a71bf5 0x2c9224ac9a5092a)) (q (w 0x1d743a8452d84ea 0x125405d85168a87 0x276c5178a4d0342 0x1c2c4638cb31412) (w 0x3439583bd059e 0x1b2c36f86750a9a 0x113c3ae80750daa 0x1bfc2a1827516a2))))) (q (q (q (q (w 0x68621b861b0dfa 0x1142e7849d08ad 0x6f431a88c50356 0x2db413a800d09ae) (w 0x1bfc37e87511606 0x1d742278c570082 0xcbc03a41a18342 0x6820dec339068a)) (q (w 0x2043f441a18836 0x12cc2ff800d04eb 0x1d7436586e10dbe 0x26d20d0c1a1089e) (w 0x16745c443bd901e 0xe9c38982b08837 0x29cc1de8a808563 0x272a1deca871432))) (q (q (w 0x10de52b84d31b7a 0xda173c61b05cd 0x1bfc272444f8dfe 0x168c67c44578a72) (w 0x267c1278456892b 0x1ecc38989d5040e 0x158222bc2a30e86 0xdca24ec5d50bbe)) (q (w 0x1b0c21544b38cf2 0x35c223866508e2 0xdc03a834508fa 0x26fc174872d0656) (w 0x14bc2d189a3130a 0x15542ac82070e02 0x14fa06bc5510a96 0x1cb41b5842b8e26)))) (q (q (q (w 0xdac103842a89af 0x2fe423e442b8e5a 0x26a44e282e9068a 0x135c06b8a331316) (w 0x10ac01b80750a5e 0x112c38085550ab2 0x3206bc5510a96 0x32223ec39d1ade)) (q (w 0x22a4420885f09e6 0x207c23544d7914a 0x1de1a2807689cb 0x277228bc5db0c45) (w 0x1bfc518452f8e2a 0x176434688a88a7f 0xf0a2a1c5970e5e 0x6440b743c38b2a))) (q (q (w 0x1c3c646416f872a 0x2ec5c241919722 0x229439780328a9b 0xce577884110b6) (w 0x29122adc6fd0fc5 0x28745268a2f17da 0x158627f8e5e8abb 0x245a2fec4ff1aed)) (q (w 0x167452e80370e02 0x1a6439684eb0e5e 0x1532303ca7b1502 0x181c09c454d8a76) (w 0x2f3453446078d82 0x35e4539460b9502 0x181c45288670c47 0x1c044e88a7b1502)))))))) (q (q (q (q (q (q (q (w 0x18e62b5811e8c6f 0x2f741fa84c3012d 0x15ac31c8a4f0996 0x29c52e8dbd132e) (w 0x217c4528841147e 0x274454386071152 0x26d43408a690e02 0x182a31bc6ff0c6e)) (q (w 0x30dc31b8a2d0366 0x2a1c34c8607114e 0x27420d9ca7b1502 0x1a0408f460b831e) (w 0x15445408d79136a 0x219c3058a2d14e6 0x1c044e88607114a 0x3c437f81b314f6))) (q (q (w 0x18de38089d1077a 0x18dc25a86231369 0x219c53d8a81145a 0x1c044e88607114a) (w 0x229437f818f0366 0x1bf438089d10c0e 0xaec37f84188367 0x1142dd845f07da)) (q (w 0x13843b7867b0aca 0x18c250829a8577 0x17c35f829a87db 0x3436185f50b9e) (w 0x18f425e83ed0d9e 0x335c6df81110c7e 0x1dbc39584e10dfa 0x1bfc15d85650cf6)))) (q (q (q (w 0xc2400a8c9287db 0x19ec3b7872b0576 0x16ea00ac3ed0aca 0x546d981111876) (w 0x159433d876f0e56 0x561f686ff0576 0x54031849f0535 0x19ec3b784e107da)) (q (w 0xecc1d8800c802b 0x1a9c71d4111865e 0xaee52d8a0b134e 0x18fc70b84530091) (w 0x94c032816902ca 0x6b41f183df057e 0x248a0b4cdd7062e 0x15c4213845f1926))) (q (q (w 0x1384710832d008a 0xafe33a8565002a 0xef2196c5391899 0x1bf430d832d0412) (w 0xef615f85650cea 0x182a1f6c0e506f9 0x167439788a50e02 0x1a9c51f803714ba)) (q (w 0x10661de8a2d0dfe 0x186c30588a500ad 0x1d41de8a2d0e02 0x4e435384190dfe) (w 0x1c04760413994e6 0x286220cc3bd0ad2 0x28b47608dd71bca 0x1c0451f86fd150e))))) (q (q (q (q (w 0x19bc39582cf077a 0x1dbc20c861b14e6 0x1bfc4da81391502 0x1d41a28bf48273) (w 0x10660c788a4877b 0x14cc380819713a1 0x3145398a69145a 0x13ac09c86fd06d6)) (q (w 0x65e36089b516be 0x1bfc5438495147d 0x29a44cb82e90dfa 0x1c044e881cf0272) (w 0x572229c9b514e6 0x2a1c1b5865f0d4e 0x388437e86ff1502 0x1c044e8813908a6))) (q (q (w 0x5760cb89b514e6 0x2a1c37f836b0451 0x4e40ae8a190dfa 0x26d4539870113a2) (w 0x5762b282fc8273 0x65e3588b870e91 0xb1a17ec55305e1 0x32229cd6f1a36)) (q (w 0x39c16681f305fa 0x117e3f081d285fb 0x187a24ac5db0a1d 0xb1a24fc4c70bae) (w 0x4e069801301c2 0x173a069c3050e75 0x2452031c06300be 0x81c4a044a18082)))) (q (q (q (w 0x143e17480771272 0x375c4a081f51291 0x73c49c8677040e 0xaac2878935109a) (w 0x12c0268345054e 0x1a4033804f0116 0x1a9c47441f580d6 0x19dc6f58dd70382)) (q (w 0x385c22182088a1f 0xb3c16989491282 0x143c49c88d71956 0x15a45968b0d0546) (w 0x2ac05d893512c2 0x2574029896d03ea 0x2c346068b2d0b46 0x14c37f896c83eb))) (q (q (w 0x117a0fac1f512a2 0x6e426987a91552 0xaac17182e5003e 0x15e45bc4443854e) (w 0x20540368aeb025e 0xe9c3878ccf0442 0x4be5c8814d0716 0x88651c8b8d09a5)) (q (w 0x4be0dc812f03a5 0x32f44c680cd14a5 0x112437c89a483a7 0x1c440e9851118e6) (w 0xb9405f89531b96 0x2aa409782a505c6 0x1ef43e886ff0442 0x1e943d087e10fea)))))) (q (q (q (q (q (w 0x110c00e809d0f52 0x7d459683450546 0x18b469a83c70e86 0x2d340a68aa70922) (w 0x2c345c887d70716 0x4be361806e817f 0x2fe5868aa7017e 0x1cb40a6c32b1819)) (q (w 0x277410389a683a7 0xd144c480771aa6 0x8ac52b42219462 0x8846eb866f14a6) (w 0x3612110cb2d161a 0x70402b8e130d4e 0x110e1a28dd70cde 0x11265868e131469))) (q (q (w 0x18cc39585510ba1 0x8ac1d380090cde 0x1dcc1a282a30892 0x2658682210886) (w 0xa8c46b8cef088d 0x117e1a282a715ae 0x2416783150892 0x2c341a282210886)) (q (w 0x2658681d3165a 0x1cb400483851819 0x2602004c0bf161a 0x15a45028a090a36) (w 0x26020e9c5650aa2 0x235c05d899f0a1e 0x74c39582cf054e 0x8ac509866f0ede)))) (q (q (q (w 0xc8412c8a07141e 0x2bbc1a2872d0546 0x2fe05f8b2d161a 0xa9c22f80bb1319) (w 0xd141678315062e 0x70c6c889aa83a7 0x21846a9804713c2 0x1cac4c6856500ee)) (q (w 0x8863b983451bae 0x32ec4c68e450561 0x19dc4d58d5300ae 0x2c341a282210cde) (w 0x2fc0048b2d03a6 0x134c6a989ae8013 0x2682110c66f0cee 0x18cc4f24259977a))) (q (q (w 0x1dc6a9825904ce 0x147c57782a30176 0xd14110872b0aca 0x198459681d30ee6) (w 0x8846eb872b0aa2 0xd140e980090456 0x2fc3b98b2d161a 0x117c17489a28013)) (q (w 0x375c1248077930a 0xa8c1158a390cde 0x2405f8b2d161a 0x28e2004c009146a) (w 0x28d411587310d86 0x2458683450e5a 0x1cb43618730817f 0x74e5868009068a))))) (q (q (q (q (w 0x74c39687791819 0x74e58680090456 0x2fc0e98dcb14bd 0x2637f8b0d0012) (w 0x4e205fc22b1501 0x29ca0e9c0410a92 0x2c3402081d3017e 0x6840a640bf8012)) (q (w 0x53605f8b0d0e5a 0x4fe33e813f0e55 0x53452e8e13147d 0x2fc0048b0d068a) (w 0x29620a6c6ff017f 0x239454f41d380a6 0x167452942219252 0x1b140374249946a))) (q (q (w 0x29f212ccb0d00ae 0x9640a680571afe 0x122a12cc053161a 0x2c340a680570d4e) (w 0x99c12c820284cf 0x2c3402b806f0d86 0x99e07680a884b3 0x45408c85670091)) (q (w 0xbfc0f6807a822b 0xfd4282407b8cda 0x2a1c1b58b908233 0x286438d88a50dfa) (w 0x6ec0d842b18dde 0x19f42f98701042a 0x6c618a87710532 0x29cc0d889671501)))) (q (q (q (w 0x2a1c5168a690272 0x1bf402382b1147e 0x1cd40898b748377 0x210445286030362) (w 0xa64543836b0c1e 0xc542ad86fd0ee2 0x6ec2ac81390562 0x4e41038e5a8227)) (q (w 0x1bba089c1130aaa 0x1bfc08941bb871a 0x130c04b860e8227 0x293c2658bdd07ea) (w 0x28fc37e8a8714d2 0x19f437f813d14ba 0x229442081130272 0x28b204bc8a910be))) (q (q (w 0x229404b818f0c72 0x1c50c8a871722 0x4e433e86fd06d6 0x6ec37786ff0226) (w 0x1bf400386ff147e 0x1e0898a690272 0x204a04bc6770279 0x1c10386fd065a)) (q (w 0x25c53486e9147e 0x1e37f81390226 0x1c09c876f027d 0x274420c8aa68227) (w 0x1c6eb87011432 0x4e433b86ff145a 0x4f40428996827b 0x28b45438a730d4e))))))) (q (q (q (q (q (q (w 0x1c044e886ff147e 0x293c1a78db8810b 0x15444f582d51432 0x1b244cb89d10c66) (w 0x2a046f587010226 0x1c37e8a87010a 0x4e437f80c5147e 0x10c405587f0810b)) (q (w 0x81c16189eb034a 0x265c2ce81b30db2 0x297470988a50666 0xd3c0898a3f012e) (w 0x286437e8a870dde 0x159437f8139096a 0x13f4003c007010a 0x25e1138334810b))) (q (q (w 0x13d2062c30b07c9 0x3bc5d941138c86 0x4f6029896c8273 0x33fc59388810dd5) (w 0x25c44a886a7080a 0x1bf437f8969129a 0x23c30d866f0cea 0x25b209fc659011a)) (q (w 0x220a0c7c0530dfa 0x1bfc4a841b39b56 0x85635e81408377 0x213432f86a70365) (w 0x19c034806b0096 0x1b0c4b4804d009e 0x1bc40c78971127a 0x25a442686a70cbe)))) (q (q (q (w 0x12c047804d0d86 0x1ac0348067009e 0x1c040c78971011a 0x1c0409e418f827a) (w 0x13c025848c8367 0xac6035806900ce 0xd3c1718e371c7d 0x251401b89588587)) (q (w 0x1f1c57781f51b86 0x254405d853b0202 0xafc37f8935129a 0x19bc044808b1bae) (w 0x168c6ae88b883eb 0x25820ddc1bb0a42 0x6ec4ae8dd7027e 0x250449a824f12aa))) (q (q (w 0xb0c4a482d305d2 0x219c6bc8960827f 0xc2e4b486ed1106 0x7dc046808f03ea) (w 0xac409f82c31292 0x12c033818f0f5e 0x134035804f00d2 0x25740dd895483eb)) (q (w 0x19c3d782b103ea 0x1ac02780690096 0x6ee0c7893d009a 0x1ebc046808f0615) (w 0x13c034804b00ce 0xc2e0c7804d00d6 0x168c08087b90e5d 0x24d44a883130176))))) (q (q (q (q (w 0x1dc430486ff0a72 0x25740dd830b0cde 0xb0c4a4813f03ea 0x1ebc044808b0562) (w 0x13c034804b00ce 0x6cc49e804d00d6 0x1bf44b84089831e 0x22609e80890117)) (q (w 0x34e16280d30599 0x220458686ff12ed 0x1b543d786990dda 0x13c025808f009a) (w 0x234035806900ce 0x25b40d0895d0082 0x1b2c4b4897500a6 0x14c4b6808b12ea))) (q (q (w 0x81c38989408097 0x14c4b680891272 0xd6c1f4404b8096 0x13e4a389e0809b) (w 0x394395837d0ef5 0x1cba033c6fd0ab2 0x19c626406997f6 0x19e36186d7001a)) (q (w 0x2e4403a844f0895 0x1bfc30d8b0d029a 0x19dc18c806680d7 0x19e10386d50db2) (w 0x2a421580ab17e9 0xdc46183d518fe 0x1102044cb7f0306 0x135c42f80c90176)))) (q (q (q (w 0xcac6d780691152 0xa7c74a408b8626 0x79c00b842b04ae 0xdc04483d518fe) (w 0x186c00386d90116 0x19dc29c80470306 0x1bf438086ff0406 0x399a00bc2070daa)) (q (w 0x5ec0f38e1d0e3e 0x17ec2a8837d16fe 0x3402386c3002e 0x19dc21984350a72) (w 0x81c62680670db2 0x1b5462640678daa 0x2f4445a4089840e 0x156404580170c0a))) (q (q (w 0x22429c83650aa2 0x1b0c10186d7001a 0x1c36c867700ce 0x1bfc10387010c36) (w 0x2dfa00bc6fd0daa 0x2c1430289571602 0x2267328c2280cf 0x275c4ef837919e5)) (q (w 0x22a442f871312fa 0x298a044c32b0112 0x308a045c6ff03d6 0x22603a8089068a) (w 0x2362e28adf0661 0x210445287331845 0x23c3ef8690811f 0x224560808d0672)))))) (q (q (q (q (q (w 0x1544033832b0116 0x341b2807d0a3e 0x1b6456686c30dae 0x1bfc103861b000e) (w 0x14e400b86fd0daa 0x1a9c0ed40678cee 0x1bfc37e8a3d1b0a 0x1c4c01e89de8113)) (q (w 0x13c4f4408d8112 0xcac1898713009f 0x36143538542811f 0x28f45198a311436) (w 0x1bfc045808f130a 0x1dcc70e408f8dfa 0x69c2fd80c98aa2 0x18cc0d8408f811e))) (q (q (w 0x3260d380c88203 0x357c38983f70d5d 0x22c37f842b0112 0x181406486fd1846) (w 0x10d40068101011e 0x1c36c804700ce 0x5c10387010daa 0xcac04640678a72)) (q (w 0x375c3b8808b019a 0x19dc29c80670c12 0x1b5437f8207000e 0x81c62680170dfa) (w 0x1bf452c40178daa 0x22e39c89c480cf 0x2462046c0531251 0x17942ea80070342)))) (q (q (q (w 0x3262fb850c811f 0x23e2066c71311f9 0x4f648e880f0e02 0x23d2066c2070199) (w 0x24b448280cd027a 0x1d9c3b98931124a 0x2f9209ec1a10ede 0x245463288a7186e)) (q (w 0x24641e3877b0082 0x24b435386e5027a 0x243209fc91d0cbe 0x2c345e1818f8dfe) (w 0x24642a08cc7104e 0x24b448e86a7027a 0x1c4c49841b39212 0x23c412788fd0ebe))) (q (q (w 0x4fc48285310366 0x63a09fc91d0cbe 0x4f448c891d12ce 0x47c484418f925a) (w 0x23d433b818f0367 0x1ac3f3413f827e 0x4f4017802b04ca 0x241448e870111f2)) (q (w 0x19940d9406b8ee2 0x1ae48e866f00d6 0x24c403580cd11e9 0x24b409f89250eb6) (w 0x24145cf88f880d7 0x259c49287710e02 0x23c4484892d121a 0x1ac2a585590aaa))))) (q (q (q (q (w 0x1bf409e8919123a 0x33633b8de080d7 0x1bfc5938ad51219 0x4f669c81cf0fce) (w 0x33447a82d30cca 0x156438088fd11f2 0x14e4484891d049e 0x387c48640cd80d6)) (q (w 0x4fe3f38b270dfe 0x1c0447c82e90279 0x247433280cd11e2 0x4f647a85391212) (w 0x197448a830d1231 0x24b403780a70aa2 0x1bf400b872b124a 0x1c0433b83150202))) (q (q (w 0x11c484891d027a 0x1ae0358539019a 0x14ec20280bb02a5 0x23e437f8183121a) (w 0xac0168701040e 0x23c429c8909123a 0x992066c06b019a 0xbc01588f9027e)) (q (w 0x14e4484891d0cca 0x1ac48280cd11ea 0x1c44498406b8e02 0x187a09ec1a1019b) (w 0x1284498413f90b6 0x23e2858711011e 0x24b4379883d1092 0x148c01680310dfa)))) (q (q (q (w 0x2474202806b1222 0x4f448c4153921a 0x1bfc035891102a6 0x1bcc320827682a7) (w 0x23d449682650b46 0xac48e82070dfa 0x20f40358911005e 0x1bfc48687e5113e)) (q (w 0x2472017c9190c36 0x5455389250d4e 0x1c04103892d11f2 0x54c484802f0dfa) (w 0x23f2017c3c7113e 0x1ac488802f0e2a 0x1ac0668910805f 0x60e18b83b6819b))) (q (q (w 0x1bfc4868dbd11e2 0x1c043af891511f2 0x242448c80cd0082 0xbc482883d02a6) (w 0x2ec29380fc819b 0x82448688f11a92 0x1bfc6eb88f511f2 0x33425a815d0aca)) (q (w 0xb43e2802f120a 0x19d403589110056 0x2442015c1531212 0x23a017c06b027a) (w 0x246437f890d0a42 0x24440158849005e 0x234016803100d6 0x10b42ab84928057))))))))) (q (q (q (q (q (q (q (q (w 0x1b4c006402d8cf2 0xc6131829c805f 0x1ae16480f30589 0x29c451e840b0c91) (w 0x23e037872e811b 0x3365938b0d011a 0x52046cdf10119 0x2822079cdeb1c42)) (q (w 0x1e8209eca0d093a 0x12c3d141538096 0x146025805082bb 0x1c20c7c04b0f51) (w 0x1e9a038c02b0096 0x1e3a0d9c02b0096 0x1eb20ddc02b0096 0x2a720edc04b0056))) (q (q (w 0x1e020f3c02b0096 0xac00141eb8056 0x7d6015878a8007 0xfea131c02b193d) (w 0x332a132c02b0096 0x13e213bc04b0056 0x168214ec04b0056 0x12c0fc429f8096)) (q (w 0x12c01341f98056 0x12c60540278056 0x12c4af42b18056 0xac02587aa8587) (w 0x12c015815485a7 0xac025828482ab 0x12c0158292850b 0xac02588d88527)))) (q (q (q (w 0x72e02581ca8617 0xc9a141c04b0505 0x374a193c04b0056 0xff2199c02b0096) (w 0x1f5219ac04b0056 0x7fa1b2c04b0056 0x1ad2015c02b0096 0x12c11041ff8096)) (q (w 0x8860ed81528097 0xcda0f5c1eb02a5 0x279a1b5c3e30062 0xde665689b11916) (w 0x13142ea804114b1 0x9b21c2ca651496 0x10d470e426d9a06 0x654185438d8a2a))) (q (q (w 0x57e1dd815e87ab 0x2922054c2c10151 0xe241b2426984d2 0x86c10c83648583) (w 0x19c4366853c8777 0x1cf21f2caf115b6 0x21640cc437186e2 0x1a5c1f741999a82)) (q (w 0x11c0ea43e98cd6 0x282c3c984d883ab 0x2ec68b43ef8176 0xfee10389dc87ef) (w 0x287a1fbc3f705aa 0x224452083fd8a72 0x2ec52988411b62 0xf741d186c68817))))) (q (q (q (q (w 0x1a9c52b82990ee2 0x296c529872f011e 0x1d420588a5062a 0xfbc1fb8339068a) (w 0xfea18ac6fd14b6 0xe8e0d080070e26 0xc5618a853714a2 0xc541f7c7011385)) (q (w 0xfde3888006862b 0x1c5c03343fb9482 0x14ba20cca5b0817 0x259c50f442b840e) (w 0x294c2158a41005a 0xe8c52883151312 0x294a215c40b14b6 0x21041d18a511866))) (q (q (w 0x1c044e18b91114a 0x10ac52b87711416 0x3c2218c40b14b6 0x1d6c2188a1f005a) (w 0xc544c4842b14ae 0x39b42ac86528857 0xe8c20584eb09d2 0x26242158c6b143e)) (q (w 0x1b5452a4431862a 0x13c442088a5171e 0x2944299840b14b6 0x31ac50f84050746) (w 0x294c18a89890856 0xc5629f8431000e 0xcaa215c713000d 0xc5637f83150746)))) (q (q (q (w 0xc521d1c43f000d 0x18741fe43158dfa 0xfec12789890c36 0x10fc18a89a714a6) (w 0x11a21fdc53f000e 0x1fbc417821f0002 0xd5c13c84a702a6 0x31d46868d81090a)) (q (w 0x22045678d131852 0x2ae45938ac5114e 0x16fc6bc889910c6 0xc8418a89a711aa) (w 0x6529840b14b6 0x294c33282bf143d 0x262213cc315134e 0x19bc5188dd71aea))) (q (q (w 0x269c52981cf0dfe 0x21b440283fd862a 0x452b82790a8a 0xc544d383fb14a2) (w 0x10c6529840b14b6 0x229c2188aa71415 0x295c13c85451572 0xc544d38a530002)) (q (w 0x295452d83fb14a2 0x630d840b0822 0x104635382811c71 0x10c63b981ad1735) (w 0x2ce41cf8215036d 0x1dcc1d182158606 0x294c52b880f1416 0xfec5288315134e)))))) (q (q (q (q (q (w 0x1c044e1840b14b6 0x636180008747 0x1a9c23843a38746 0x296c0008a570b7e) (w 0x1c044e181cf0816 0xce418a89a714a6 0x61411540018746 0x294c2df81858d4e)) (q (w 0x403a8315134e 0x638089c30832 0x200450f8ab91c3d 0x269c52983fd057e) (w 0x295c1fd8a51062a 0xfbc00086ff1462 0x270c09781048747 0x296c1d18a0b0e02))) (q (q (w 0x1c5c0008a5700ce 0x618a89a714a6 0x42df827914ad 0x618a83fb14a2) (w 0x16fc52b80678d96 0xe940de4105862a 0x2b3c06f8c75042e 0x218c55c8ac5114e)) (q (w 0x269c1518d790576 0x6843968105062a 0x295452b8a530002 0x2033c61b00ce) (w 0x620c80670daa 0x944109406783a6 0x60408e40df8422 0x2ac08c410582f2)))) (q (q (q (w 0x12c45e689a08233 0x3ee1d780fa82f3 0x74e3a886d10759 0x2108c6ad1951) (w 0x177c2ea80070082 0x9a43538a450427 0x9446ac8a6284a3 0x29841098a4684a3)) (q (w 0x8462e9821084f3 0xa8e020844d000d 0x104a108c44f0421 0x1c38082bb802e) (w 0x9e4108872d0082 0xc5436a8ca8862b 0x15ec1b7431584f2 0x57c071833f036a))) (q (q (w 0x4f42e987510dbe 0xc54108807504a2 0x367a0dac0410002 0x1a1405387110e02) (w 0x13bc0038ca9062a 0x26a410989a48423 0x6d60da82108427 0x6d4108c6cb1951)) (q (w 0x992128c685014e 0x186410d821d1082 0x205c13e814f016a 0xef41758825114a) (w 0x178c2f0814d05c6 0x290c4e086931b96 0xe2c3888cc111a2 0xdc003807518fe))))) (q (q (q (q (w 0x536109813d0082 0x1c0412881b50422 0x1bfc0a6414f8dfe 0x846380808a829b) (w 0x53c13c86c30369 0x1042a4877a829f 0x5320dac14f0e5a 0x9e20a6c1b50e02)) (q (w 0x1cb43bd814d0d86 0x7aa0a6c041029e 0x28ba05ac0b5017a 0x6e405a81b58dfe) (w 0x30842318467047a 0x9e434c87150d0e 0x172c4538875069e 0x38c1688ae31bda))) (q (q (w 0x64445287ff040e 0x126c09e80010116 0x1b54396814f0eb6 0x2d6380814d1952) (w 0x298a071c15b0281 0x203c108419184d2 0x32a43ad8191027a 0x53405a8213029e)) (q (w 0x330205ac14d198a 0x290c2f181550dfe 0x197c13c871111a2 0x1d0c65480a70426) (w 0x1cb415d40a78322 0x1c65480370e02 0x1b0c05a85d30972 0x29c243413d8dfe)))) (q (q (q (w 0x1dc40e940a7827a 0x53600380b50ba6 0x87424183eb064d 0x192c15585e3013a) (w 0x75c28986871a4a 0x21d440488d11486 0x33040e788670ffe 0x227c10987110e8a)) (q (w 0x1424388a5114e 0x22c1a2873100de 0x15d401b870100ea 0x1cb40a687431952) (w 0x53637f813d04f2 0x76c5728d0702a5 0x2d340ba82930572 0x1ffc65a83c70116))) (q (q (w 0x119444f8809114a 0x4343857b08c6 0x21d434482190436 0x1bfc2258c29114e) (w 0x9e40c886990082 0x1d7c4908075027a 0x174c0a680a7000e 0x29e2045c701016a)) (q (w 0x28f436a8a710a06 0x6845338a7f1456 0x360c1ef40a78dfe 0x29e36580a6816b) (w 0xa84163413d8cea 0x1b5436580f4829b 0x31ac1db8701062e 0x5343a840f5814e))))))) (q (q (q (q (q (q (w 0xc0c1d5814d8dbe 0x1c044e78ddd142e 0x3d44ca871513d2 0xcac51e84e3149a) (w 0x299c02086ff0a72 0x293207ac0a70342 0xcac51e84e31bba 0x299c02086ff0a72)) (q (w 0x1d7c50b80a70342 0x1c044ca89cf01ea 0x47c0a38a4c81eb 0x4f405380f50ad6) (w 0x3d64f4842f014f 0x12f4164818b11b9 0x51e028883a827b 0x3ab20a7c0a71119))) (q (q (w 0x2a1c442824f0e02 0x1bfc0fb80a701ea 0x29c10389b2814f 0x1c0420940a781ea) (w 0x29a07ac037040e 0x10a2053c14f0a72 0x12d415f414f8bee 0x64637e80a682eb)) (q (w 0x119c231821903d5 0x8460d08c4c83af 0xfda0bbc1771341 0x2fb452f42138342) (w 0x13ac189844b1442 0x12dc3db423d8082 0x167451084eb14be 0x2aa43538cd084a3)))) (q (q (q (w 0x271452f84b70cba 0x9965068a2109d6 0x9a6389824f13bd 0x298c3658007089a) (w 0x2132c70104ca 0x13d213cc4eb0cce 0x3a4c4018797096e 0xc4c55e8279006e)) (q (w 0x283438089c504ca 0x6c4403426589d6 0x6c6023898b1442 0x1c4c4ef8207100d) (w 0x9e64c58a21000e 0x38b459c84c11739 0x9f63af8303046e 0x6c4531823d04f1))) (q (q (w 0x1c044e241b184ca 0x93c6b341b18362 0x9a613481b0847b 0xd140de83a500e9) (w 0x1c0422589c50e6a 0x85c1348a690082 0x2ae456288a7159e 0x13ac531810d10c6)) (q (w 0xbd452f8a6104ca 0x1dc4337860884d3 0x9a60d8826504d2 0x9a452186cb07ed) (w 0xcac02083f684f3 0x434435879709e2 0x23ac39684b704f2 0x4361348a4309d6))))) (q (q (q (q (w 0x6c415180410479 0x8f41288000847b 0x1b14086423d94c6 0x1824226410d847a) (w 0x1dc408680070cde 0x43613281b1047a 0x6c622686cb14d1 0x6c42aa867b023d)) (q (w 0x3d46af41b1821a 0x1cb4020800709d6 0x3d608685390362 0x103c11ec5390219) (w 0xc0c3af872a84a3 0x27144d4880f141a 0x298c12887010bfa 0x290c1fb8a5f0362))) (q (q (w 0x202c4e2423d847a 0x2d9c2b5898b0e02 0x13ac07a844b047a 0x298c52f86a7021a) (w 0x3d608686750362 0x288c46d8bff03fd 0x1c396803c821b 0x6c6361808e807b)) (q (w 0x1c4c4eb8c3313c1 0xf40d888a51082 0x3d4003832d0b46 0x8f65758746807b) (w 0x36f40868c811319 0xf6c420885b0062 0x15fc0ab88530fb2 0x48463481410e3a)))) (q (q (q (w 0xe7c0db8215037a 0xe40ef83031672 0x16a4397870100d2 0x1a1439983550672) (w 0x42ec85a3011e 0x186c6e58075006e 0x1a6003820309d6 0x4364c0824f0f65)) (q (w 0x93c18483b71439 0x25e20abc0070e22 0x43411a8157040e 0x430d872d0ef6) (w 0xadc00387111a5a 0x1f7c29c8986821b 0x46de84eb03bf 0x1402101c0070e22))) (q (q (w 0x93c0708a1d081a 0x160c19b81bf0406 0xc0c59c8e2d073e 0x186c6de8711021a) (w 0x2104380843717fe 0x1184454885f114a 0x168c2bf81210afa 0x1c01b80010bb2)) (q (w 0xf4034889f0f9e 0x104a070c4eb01ea 0x4363808007040e 0x43412785390fbd) (w 0x186c2d184eb0e5a 0xf403488a51082 0x2f7a034c0e101ea 0x1dc4710815711d6)))))) (q (q (q (q (q (w 0x32f44d2822908ae 0x1a41038711049e 0x372c452884109d6 0x3d42d1861b000e) (w 0x33c438881df007a 0x13ac6e588a51082 0x186c07a80070b46 0x210445281b081c3)) (q (w 0x3d42d185390fbe 0x43603484eb0c36 0x261c4d282e90f35 0x186c07a810d197a) (w 0x38403a80370002 0x81c003871109d6 0x199461740e1807a 0x115c3b88157021b))) (q (q (w 0x93c65e89a50452 0x3d42d1820701c2 0x1c4430d8069007a 0x259c502403d800e) (w 0x532034ca13141e 0x3861d583030ebe 0x55e2698c031425 0x6c620e85fd1c1d)) (q (w 0x25e4013c0270c8d 0x263435385fd0b9a 0x28140d8850a83bf 0x133c0ef819d01f2) (w 0xfd404e884b10ce 0x15f427883eb0906 0x227c3e7857f0292 0x4452884109e6)))) (q (q (q (w 0x130c310803d0082 0x102404583f10c3e 0x168c454885f09d6 0x1b2c0ab409d81ea) (w 0x22a442f803d013a 0x38407a85a30116 0xe4386408b807a 0x4709872d0936)) (q (w 0x38404586cb0082 0x22e09b80f5007a 0x1b7c370805b0019 0x22e01e808b00b7) (w 0x114a04ec6e106b5 0xc2401e86df02be 0x1c542ae408b8116 0x23ac2d1872d009e))) (q (q (w 0x1b84026404f89d6 0x702026c03d0ab2 0x3d402686cb009e 0x2782026c08b007a) (w 0x1c544cd89d5189e 0x367c04788a7186e 0x1b5438085a300de 0xf436581c10116)) (q (w 0x1d7c0c1404f81ea 0x399c32a849881c3 0xc6402186e10dbe 0x19d42b586cb009e) (w 0x47c01e804d01c2 0x13602686750ad6 0x229c1e18c3702f1 0x1bc55b808f0066))))) (q (q (q (q (w 0x3d436a872d0b46 0x14e436580410002 0xf43a7803d009a 0x13c43df848e809f) (w 0x168c396803300d2 0x1832019c4eb09ce 0x1f438080330ebe 0x1b2c36f86e1001a)) (q (w 0x1bc026804101ea 0x1a601e85390daa 0xca03ec75f1561 0x195403e8e670622) (w 0x3d436586e115a2 0x1b5403786770082 0xf40278539008e 0x2e2019c069009a))) (q (q (w 0x22944208b971b7a 0x168c275861b12ee 0x22c020800101ea 0x1b540378033009a) (w 0x1e42019c701007a 0x7427b403d894e 0x1594298401d8042 0x13040d7404d8066)) (q (w 0x36ca027c4e10102 0x17140bf80910ac6 0x1c0401b81a10c26 0x1594079876f009e) (w 0x58c0be8e28809f 0x18f40d780630e6e 0x1c040ba804f0c6a 0x159407984e10ede)))) (q (q (q (w 0xd044c6404f806e 0x2692031c4d312f2 0x36c40b68a45039e 0x229442087ff00c6) (w 0x203c50440639722 0xca034ca45134a 0x1a430d407d8426 0x13402781c100fa)) (q (w 0x1f6019872d09d6 0x1c38880691381 0x284a034c0330342 0x1f403489cb00c6) (w 0x1c0401b80010b3a 0x1cb4275804d009e 0x68402680f10066 0x844019404f8066))) (q (q (w 0x159433a820880c7 0xcc026804f00c6 0x13e2098006809b 0x684380804d01e2) (w 0x13629c872d0066 0xcb2002c0170009 0x1cac0ba8015060e 0x684026876f0cf6)) (q (w 0x191200ac0330aca 0x3a2026c4050cca 0x384c03a8339042a 0x167400a8c0d1722) (w 0xdc10a40638002 0x303439980750672 0xb1a03ec61b09d6 0x3f436b80d5073a)))))))) (q (q (q (q (q (q (w 0x2fc04387c700de 0x1f4124803700ea 0x186c05d84eb0606 0x352c69a81fe80fb) (w 0xdc3428075176e 0x2a9c00085ab00de 0x1c507823b1722 0x93440c880d11b6)) (q (w 0xcc0d0861b114a 0x1f43da408789d6 0x1c45280870ee6 0x13ac0f280330342) (w 0xba400a8a230076 0x1f64d5861b131a 0x401b8d6b00e9 0x1f442087ff1b86))) (q (q (w 0x26340f289ab0176 0x1f630d801509d6 0x21043ff8d5302ed 0x1d41a2807d002a) (w 0x21e30d84eb006e 0x8ac02b812f074d 0x186c01981a1000e 0x15e275803700ea)) (q (w 0x1f402b80871149 0x260c70f8978810f 0x15c4528867010e 0x15e03e861b002a) (w 0x21e0e78cf71305 0xaa402c83550665 0xba427b8023055a 0x5dc0e780870176)))) (q (q (q (w 0x219c42087ff003a 0x1dbc03187b4803b 0x22946ef86a7088a 0x15c000859d003a) (w 0xcc0d0800700fa 0x7630d801509d6 0x2ec389820712f9 0x186c01981a1000e)) (q (w 0x18cc4c84023803a 0x8ec6ef89810d4e 0x52c27b8841114a 0x167430d80150066) (w 0x13ac00e80050002 0x5c03740578046 0x14ec1038e9880b3 0x8c02b80590d16))) (q (q (w 0x5401981a1000e 0x13ac00e80050002 0x2ec02c868a8047 0x4011898d03ca) (w 0x54275801d000a 0x81c357401d8c36 0x8e01981a1000e 0x3a6402bc7130211)) (q (w 0x219c00a8017040e 0x8c3538ddf114a 0x400e8deb0382 0x68400384eb000a) (w 0xd7400940018066 0xe7c2188e1703e2 0x9ac20980691c5a 0x1c275872d0612))))) (q (q (q (q (w 0x12401985690342 0x740e080150002 0x2d54082836a800b 0x39bc3b981ad062e) (w 0x684396804f00d2 0x402480330ad2 0x1400e81c1002a 0x15a419b81688027)) (q (w 0x34137852d0ee6 0xe3408e8c690bee 0x1dcc0d687f31c2e 0x15a00bc0490ad2) (w 0x2d54717402390ce 0x1402485690342 0x740008013002e 0x1cb42758033002a))) (q (q (w 0xc3c01188a4809f 0x2adc36c806f0f2a 0x7040d080070047 0x40098017000a) (w 0x13ac0198015003a 0x186c02781bd0e5a 0x13e2fb8400802f 0x13c006826f002d)) (q (w 0xcc00e801307da 0x9bc0de8022802f 0x5c18b87230566 0x4c1f6804f001a) (w 0x68400381c1000a 0xcc00e861b002a 0xfb42b880018002 0x1caa002c033003a)))) (q (q (q (w 0x1dbc002866f0f1a 0x68400e85690002 0xb6a000c7010066 0xbdc26f84db073a) (w 0x196c0768518800b 0x4e216867117ae 0x5600d801f0401 0x2d6a009c54f0025)) (q (w 0x449d401784fe 0x6e37f871713b2 0x279a00ec0010321 0x189200fc01b00a6) (w 0x2c34047402384c6 0x15e02080668067 0xcba011c8210045 0x2c0c23f405981c6))) (q (q (w 0xe841e240638dc2 0x1dd463d837080d3 0x1f6071833680df 0x62400b40878222) (w 0x42045c7591612 0xbdc162401182b6 0x2e63b181d28123 0x2e605c86d306b5)) (q (w 0x2e8205fc1b310a9 0x1d52070c6d7073a 0x38e3ac86e10dbe 0x43c05480791195) (w 0x172466d82cd188a 0x39c673851d0866 0x119c23181ea80f3 0x3a60038a848153)))))) (q (q (w 0x882078c07513fd 0xb441e9827b0696 0xe541e740f38616 0x466040f5832a) (w 0x93c66040f9814e 0x2e4207ec0a70002 0x36341be88a50656 0x261407c857101de)) (w 0x203c51c86cb01fa 0x111c4d180370c36 0x1bf405380011b0a 0x7cc701040e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16711131221),(1,1842008533760098308),(2,8892344068356080853173),(3,17047691390),(4,15385706023608358756405),(5,1148554810352132283),(6,13825851550),(7,29319808815912930834153497),(8,981888633555632283),(9,1085491219684466871),(10,10920940896786848227333),(11,77380661303737836281192606),(12,3726625148993387438105),(13,16711598134),(14,2039893),(15,1490998),(17,3925084978690034150387713733381479297221566468),(18,106115422937257),(19,7220805245384278207657705856008210),(20,8892344063958369992840),(21,479135685323750418125338273659642421018628),(22,118210990252185),(23,140203907465374),(24,131953275003048),(25,229263878889564),(26,873798943896756375),(27,136903896236219),(28,14020088508101866299483),(30,37783101313563760603553867),(31,145140366901257),(32,2089179),(34,11275534473),(35,13423018121),(36,13423149193),(37,614054530138126393590352691218),(38,13134568224771998818345),(39,136904298913999),(40,1842014031989407748),(41,121),(42,11476992165),(43,2089050),(44,8043636202882311872663),(45,17114521783),(46,15680241428791418167337),(49,17114603713),(50,13691617436),(51,1785946),(52,113262651236539),(53,7896035226495579611288),(55,626470506366910835274355843232),(56,222656339492894),(57,1117009269243183173),(58,16711630906),(59,6247507095281864288830628062257205),(60,999917327327092889),(61,9372063014656144646308),(62,8043636203982964474007),(66,2080894),(67,65894058083342404176658583),(68,75264487717082321988059220),(69,5172640914299128470678191757254822),(70,881489478120146743375359156260),(71,208922913775708),(72,869299193969549478),(73,968374537346662553),(74,1148520721666203814),(75,1058449279075852442),(76,1117009269243445337),(77,1144046262452601023),(78,17114587351),(79,127557174870174),(80,968383334245195959),(81,693273021504083733080027897864),(82,116558635663509),(83,16913473660),(84,264946674236677399775751061508),(86,1085485720448458918),(90,5192891128091365998975965111582880),(92,140203907539137),(95,192969525542942),(96,13577312604388529406025),(97,873797844385079445),(98,72846082535912671397937305),(99,132504104657065),(100,1013428127551381657),(101,819754098429468729),(102,1032518163724673970479091646500),(103,118210990366889),(104,986394983572717723),(105,7896062248093545185435),(107,9372067505063108517981),(108,27506272422468054115672089),(110,10256632915856673923090),(111,8560118007651766681736),(112,129205569773737),(113,140204712902849),(116,17046683768),(117,1630414673122517093),(118,968380584794800279),(120,12483231802),(121,435580206586457830787699883951266627551236),(122,96718751479049958212435999),(124,1121512867998654529),(125,77380661164105355500970137),(128,75264524502480234556498056),(129,136355549347945),(131,8228216240208503832759),(133,127556302332073),(134,30528956027997586175991849),(136,927844889882189994),(137,102762716512363495112876052),(138,68008866511834724789567636),(140,990910679572062229),(143,127557846098121),(151,16174260333),(152,9150269673678358126647),(153,132505581052055),(156,129207046168727),(158,8228144178216016732310),(159,15348127970173423124560),(160,119857237680279),(161,1013428126611857561),(163,1517754858818732036),(166,77380661303737836079874231),(167,1013428677844263113),(168,9445881497456609804470),(169,1747438439814627332),(170,2535581007247940351311090005819396),(172,8855446078258770772049),(174,1769956437951479812),(179,1153061707440644271),(181,123710025162926),(183,792320013149394923604786012185),(184,1459212463790161989),(194,37783101295547710611824681),(199,1823999633479925764),(200,2039932),(201,106390158035981836895903769),(203,4612154448320146350157),(204,29319919523416563444326425),(207,1148536116775297198),(208,17114800353),(212,1053939631262097570),(218,136903559659604),(219,869298094726373530),(221,224855362748446),(224,136905305038960),(226,77380144848953015792959657),(229,4326747480118880867212746429271124651578425348),(234,4868352771321688590770074687946904),(235,2170443155347414701820859834843140),(236,56826302738952798155849876),(237,213860246470686),(238,127555698352294),(243,215509513912350),(247,6490925734386287186057427394478139),(250,1823994135250616324),(252,30528513202539431115063314),(258,1044953324003516599),(259,16711606441),(261,64986551998831897546621080),(273,1013431976379195599),(274,981890834189705397),(277,14020088508101865988149),(280,132503500677289),(283,1153061707239088311),(286,227057674731582),(289,77380144655275690619691168),(290,1053964920901877919),(291,314470926080948848466913116201),(295,136903627563161),(299,4612100382582213353508),(300,229256563482677),(303,1148536666665377990),(304,11806208974138999431207),(305,279803768318201326599764410372),(307,7932973750639003910292),(309,8302007728898659770521),(310,918837140468916378),(314,633897843965326329546087587999),(315,314460346836157933512206548996),(318,1148554807130677431),(319,123160269340830),(321,188186230592479744849797677060),(322,225328059175747842285173432324),(323,50516667710399487297460785818942865416),(324,9150449850652828827709),(333,633898146602654634422681567400),(334,3791264173945116504610920044943353515581014020),(335,14499577742232557813764),(344,1022571117394880322776852815876),(352,17780270328607835364028268547213066244),(353,973113960970617084836604772356),(357,1117009267968376921),(361,71952436469305585431718447393812955140),(363,7822284278442500808763),(365,72846082585455016682127541),(366,819747499278868537),(367,864791195288543289),(368,102815747006615),(371,1474612),(374,13171389647628798599236),(376,1013428677844066463),(377,16644751542),(382,8302003220351632728217),(389,279798025736176287515788148740),(390,37783101313563760939196489),(405,1135030266031145053),(410,973051398801103024706472263684),(419,1711436584656003117),(429,140202699579566),(433,869297544702107805),(434,264946674236686412472698241028),(435,9445602263834016809135),(436,139101912670395),(438,112163139592373),(439,8855000164714815242300),(441,8560118013149794607240),(443,139101912670389),(444,1116992775226982457),(445,14228742341),(447,16913465468),(448,6937391249767489132686006022586390),(450,1117015867252473951),(455,96717644530285399425548319),(456,9372062987717371166783),(462,113262651236535),(476,76773873942032803559751850),(477,264946674236744958718098243588),(480,1144028117692047546),(484,7464206541237527701206335371026465),(485,75264487572959441022066772),(486,1715923141249425434),(488,8633932013241286017178),(490,2292152469157117802024758612819972),(491,139103322218668),(498,132505581297865),(500,34156102462261941607243817),(513,13134644787616005333065),(520,309519165702284252952962465833),(522,4612172460519766843466),(523,4612194980716792545321),(525,37783101295547712759570500),(527,14056905428457476399145),(528,136352864542825),(529,1468220762355195970),(530,32342603052375556594769997),(533,17047691319),(547,7822230227551531991077),(552,41875225666782005251897739189076607032),(553,927845989192491161),(554,240188780772721990179609911321),(557,99139259521503218467774537),(558,34156102462244348481675305),(568,4612172464368527048740),(573,140754602959038),(574,927847638459932830),(586,106389051204313617334280223),(591,106389641527147773230252111),(593,16644964464),(596,457394001761455872600189615078820624539673),(597,13577312604388730855503),(598,15938410262035792740422),(599,1135043461243666541),(601,7416419880579802407048),(612,132505581199513),(616,12396644407632502292552),(618,42540326499454122751438858546780045464),(622,1117002666804420677),(626,11990861072357764194370),(630,1032473428561960299613580075044),(637,37783101313563759798083637),(639,17114325175),(640,111064164892867),(641,4169446101350334767177),(646,1013431976378949785),(651,106389051208818865893277727),(658,1117010369560379481),(660,1117015867253129305),(661,14020088508101866037307),(662,13825990807),(666,1117015867118518361),(668,16711868617),(674,107599010113662765448470569),(678,32644834507272615811784729),(688,140200014946473),(695,999917328266420377),(696,1974430),(699,1148557009375469751),(706,1148557009912258747),(707,136355549610089),(716,1013431976379097238),(717,12544195846072802320452),(731,810731503931039785),(732,968378385771700377),(736,123709890928812),(738,122608164495519),(750,9150566961835326505053),(767,140202833862830),(772,9445854489604284489881),(776,74961665957369359715467414),(781,2039860),(782,30528955996465790372356121),(792,1925278),(793,75264524615074074403963049),(813,1044958823105355971),(820,16644489343),(822,17047683254),(837,4612172457220829257748),(845,17114325179),(857,1711436584656314445),(861,138554573168874),(867,16175161502),(912,4612172458870365184074),(915,100616455331999),(916,7600927854263769931926),(925,117658147291287),(950,12080578612),(958,9150512907099087233144),(961,6641336832123982061609),(968,4612194984565888745552),(971,3514709),(972,3547457),(984,1896029738250698771),(992,17047683286),(996,3449113),(997,1139534415615500477),(998,3514649),(999,3383643),(1001,1535779156154605642),(1003,3416379),(1004,3416411),(1005,118210990252195),(1014,3547433),(1019,14020088508102268952667),(1023,3449141),(1026,3547445),(1028,3383611),(1031,4612194980714980483113),(1032,128656552321218),(1044,3449161),(1045,3481929),(1046,3514697),(1047,3187019),(1055,111225344855152482161532969),(1056,3449173),(1060,3383639),(1064,873803341943267476),(1068,2892123),(1071,3514721),(1074,1116998272918429749),(1075,3449189),(1076,2924885),(1079,968375087236718745),(1080,3416427),(1082,3481963),(1091,9445818463007429746864),(1097,41210956487186993291531205094705529025),(1100,4612167960768899620909),(1102,5030631850959552173713070651957352),(1105,1139516821147672730),(1110,314470926117842338263599636521),(1117,11363649248705603084329),(1119,11584848046354197815322),(1121,986394981894971547),(1125,968383333573910686),(1134,113262516822174),(1137,29319919505400516070252573),(1142,1589821251902939156),(1147,4612172440176251281428),(1149,37783101282013821784203305),(1165,1117015866313211993),(1179,1116993324109987880),(1183,1004407182790541471),(1185,77076917053675704140742808),(1191,30528513220560428238020649),(1201,968387181864665239),(1203,4612194980717128228937),(1207,13134563722822712467501),(1209,4169446101348388446249),(1348,1117015867253227609),(1353,972895730301067417),(1355,3121509),(1357,94909827262544455701856282),(1363,1711436585125814325),(1364,14020088508101866037301),(1372,3481957),(1375,11363460092572981239833),(1378,3383659),(1381,1630371791766331466),(1383,1630365194696564778),(1387,11363757331797856657444),(1397,3383679),(1399,3416405),(1400,122060220833993),(1405,1711436584656052269),(1411,1148541614467752086),(1413,869299193969549462),(1414,3416445),(1415,1148541614937350327),(1416,122060220686486),(1427,3416421),(1430,3416373),(1434,100617462030486),(1435,1148521271623344282),(1436,869297544769233046),(1449,819754096348921913),(1451,9445818463005818880169),(1457,1715930838636208164),(1458,121510263562434),(1461,8892375600701774520488),(1465,104465886945430),(1467,11363649259700249501721),(1468,1720444882952659003),(1469,32644723700696387932299305),(1470,32644834507272614469509145),(1471,968380583385489559),(1476,4612194982366664163396),(1478,11363577191111565156377),(1480,1711436584052072501),(1489,837759151493054619),(1492,140200686051497),(1493,84628386424216047893815318),(1494,842274297670394025),(1496,104465886994582),(1497,15771877527),(1498,29319919527918514207105049),(1501,563008784071884842),(1505,1711436585126076501),(1508,999917878961758361),(1509,111225344855152483302449200),(1510,13577312604388730871881),(1511,76473450434700799750308000),(1515,127556637876387),(1518,12986944727088997507152),(1520,4612172457770585071684),(1526,37783101282031965873807433),(1529,1148524020133863590),(1530,4612100382582213353492),(1531,8302003213204337139848),(1532,30528513220557679190515753),(1534,106389641527147773230243913),(1536,11363577186163292930073),(1537,106389051217826615239647257),(1539,13134568226422339837993),(1540,968391031162069145),(1544,3121505),(1552,563012083009421354),(1557,1148557008100139191),(1560,257522056942901639629588832297),(1561,12544240887017348177993),(1563,3481969),(1564,106115154305177),(1569,9371950397727291424942),(1570,104465886896278),(1575,13577312604388529283113),(1576,104465954169001),(1577,4612194984565888647228),(1580,4612194982366663901232),(1581,123156108107928),(1587,855787295844130979),(1591,117661971939383),(1595,11363757330148387692569),(1596,1139539911093215405),(1601,8892344071655152599094),(1604,96717644530288698296016921),(1618,17114054807),(1619,9150593986731625611357),(1621,11363649248705535975465),(1632,139652339761236),(1638,13577312602188096593961),(1642,13134824943146375118949),(1644,1116998272919437369),(1645,968378385838825625),(1646,968380035508920473),(1650,309517654766546325379436159044),(1651,999917878961954969),(1652,999917329071923353),(1659,13134536690777708634148),(1660,29319845709401078253256729),(1662,106663500800151),(1663,107598382910851808959569961),(1670,13577366650333239771184),(1672,954870333856481429),(1673,1630365194696564810),(1674,118210990366873),(1675,27808540860932401333182484),(1681,12544200349672429494291),(1682,11363577187812560371741),(1689,792320013149539043741067051033),(1695,812120101089475198925517692953),(1696,12765583799854018551837),(1701,96718751551107552183230505),(1703,29319587364915352709799961),(1713,123709958054089),(1714,1116998264529788969),(1719,104465954169007),(1724,13134590746069744132137),(1725,96718234826099057001693231),(1728,13577366650333038420048),(1730,16710926420),(1735,11363464596172608577555),(1741,1711436584655953965),(1748,37783101282031965806698569),(1755,26599504284292136235868180),(1758,12544222869319833788441),(1767,13134590746069744394313),(1768,14020088508102268952661),(1771,1121523865665151129),(1774,240188780772717486579781115929),(1775,1711436585126027349),(1780,37783101309053563638030404),(1784,13134644789265474297892),(1800,1139516821349032106),(1809,927845989125177494),(1813,8322482276),(1814,869297544769233062),(1815,1144019871287656606),(1816,68009198652322638539915417),(1827,8191322743263447990422),(1828,968380035307593881),(1829,1080969476504428716),(1830,12544200349672429494301),(1831,11584848044704527540250),(1833,864791194214801465),(1834,954876382378442836),(1839,104465887043753),(1841,1878069771338784859),(1850,13577312604388730609711),(1859,13577312603838773469225),(1864,7822284278447064383545),(1886,15570952358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475908 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcac3f38bb30199 0xec332804f03fa 0x261450d8e5505d2 0x4127853901de) (w 0x38b40f08cc1014e 0xc0c59c839f1ade 0x268c6c28701088e 0x281c13e861b040e)) (q (w 0x1bf4053800101f2 0x1f4633404f806e 0x1bfc027407d837e 0x336389801a809f) (w 0x1b5407cc007009e 0x286c29c8c6e81fb 0x13c00d865d020b 0x31ba084ca39146a))) (q (q (w 0x424027801b0016 0x2e027801b0856 0x28e434c830d0209 0x3e40d08a330d96) (w 0x19c027801b0016 0x2e07e8a37006e 0x2c053858518dd 0x6c215804f0036)) (q (w 0x6a005c01d009e 0x72405440378e2a 0x2e37f800a809f 0xc6c07cc2f10ae1) (w 0x19bc3b785510e56 0x352c51c80f71982 0x6840038009102e 0x281c4d18701137e)))) (q (q (q (w 0x437f800b00ea 0xc2406640f78322 0x3dc4c285690e56 0x352c51c876f0cde) (w 0x1c044df8009102e 0x437f8a071346 0x1d40d080070322 0x81c00d40098016)) (q (w 0x240d080070e26 0x1d416b84508013 0x29c00080090016 0x1a241dd868681ef) (w 0x4160cd83d481fb 0x29c07b80011d21 0x93c40b81ee81ef 0x281c66082590716))) (q (q (w 0x1c4c00d86ff137e 0x4380800b00ea 0x2400386fd014e 0x41e541098d96) (w 0x2c10386fd014e 0x2240e0410f8212 0x29c19580f70002 0x42400480410dfa)) (q (w 0x10ac37f8539021e 0xda004c10f0036 0x40da4037821e 0x2401b86fd014e) (w 0x429c8cc08013 0xde37f86fd014e 0x14e40c8800118dd 0x9cc1ad40898dfe))))) (q (q (q (q (w 0xeac0a68751058a 0x1d7c044801b0606 0xde00480370342 0x1bfc01b801d1435) (w 0xde04e80e2803b 0x332044c0b507c5 0x95a04ec0090606 0x35c22389a305d2)) (q (w 0x11c4c281010ada 0x1d41a2801d0872 0x28d4337872b0016 0x1dc44df8007013a) (w 0x1bf405380010012 0x18cc004409d8dfe 0x28da05ac01d0872 0x200455c86c3011a))) (q (q (w 0x28d422380770cca 0x26fc00580750872 0x375c00e80b51346 0x29c00080090cde) (w 0x330203bc6ff0dfa 0x1dc365809d0c12 0x1dc433780a70002 0x2637f80090dfa)) (q (w 0x5646c286a70181 0x96400088811472 0x1d437e861b014e 0x1bfc00e84390016) (w 0x81c4d140778012 0x361400d865d030a 0x7400580750e26 0x28e44df81a1000e)))) (q (q (q (w 0x1bfc03b81910002 0x2a2000c7010012 0x27fc53b812d0252 0xdfa003c00111ca) (w 0x4419b40098002 0x502005c2e1065e 0x461e8823300be 0x6e000889d14ed)) (q (w 0x27343fb8a970a89 0x29dc53789b114ca 0x16200ec0011506 0x29ba008c3d10022) (w 0x45418a771776 0x388c137808680b3 0x1fc04183b50082 0x17fc1ad827e80bf))) (q (q (w 0xb340f98c45048a 0x8943bf4075876a 0x40c0208067003a 0xca03bc00114fa) (w 0x313c38388810bba 0x1dc3b28a150036 0x40c53e8075046e 0x29bc54180410d96)) (q (w 0xb340f689b1095e 0x6e0298001076a 0x29f42ee8073082d 0x240298a6f1362) (w 0x12fc12f877f0a9e 0x6041ad800d046e 0xbe41578b371286 0x1b2c112870705f6)))))) (q (q (q (q (q (w 0x17c008807d012a 0x402083b50036 0x29f41448c208067 0x17fc58740758002) (w 0x1dc081801c80ef 0x29dc53e807517e6 0x85c03e86cb00ce 0x6c02f80110016)) (q (w 0x40198041076a 0x2e000837f00a6 0xe145418ca70af9 0x46000804100ce) (w 0x394c4f381311429 0xec143401b8002 0x216c240861e803b 0xce3588e63082a))) (q (q (w 0x1060008bb10cd9 0x29ba02fc0010d05 0x44c940758002 0x1f60008a3a80ef) (w 0x2a2203fc0010ae5 0x452540838002 0x2360008a28810f 0x1c2204ec0011505)) (q (w 0x43bb40a78002 0x3060008a7c816b 0xc72066c00113cd 0x453b40d78002) (w 0x3de0008a1481c7 0x2992080c00111c9 0x44d841098002 0x476000831e821f)))) (q (q (q (w 0x3592098c0011235 0x449b41378002 0x52600085288283 0x14920a5c00105e5) (w 0x454d414d8002 0x56600087c082af 0x19b20afc00110c9 0x433441638002)) (q (w 0x5b6000889282d3 0xe420bac0010511 0x43be41778002 0x5fe00084ae82f3) (w 0x10820c0c0010945 0x426e41838002 0x1ce00080728323 0x2620cac0010a69))) (q (q (w 0x416540998002 0x68600085868337 0x12a0d7c00109a9 0x4308404b8002) (w 0x1ee000807a8363 0x40a0d9c0010709 0x41bc41038002 0x60008cd8836b)) (q (w 0x7a407383050591 0x31420dec50d02d6 0x7b425980df1c96 0x6fe2c8806681bf) (w 0x37a0e0c58d00cd 0x43a021c0430cf2 0x2d4c03a40df80a6 0x77e029810083a7))))) (q (q (q (q (w 0x21ba0a7c54f029d 0x4c64141e1860a 0x7a62ca8c3283cb 0x1ca20f5c55304d5) (w 0x19e408541ef85ee 0x8601083348217 0x33920fec18b04e9 0xb940b741ff8d3a)) (q (w 0x61632f818482df 0x72a101c6651861 0x169c0194015802a 0x72e23980668067) (w 0x19a103c47900cd 0x1804033420988de 0x84e23b80668423 0x19a10ac5af00cd))) (q (q (w 0x16cc03342218b62 0x8a62da8066844b 0x19a119c5ef00cd 0x17d403342358be2) (w 0x8ee3028066846f 0x19a122c5bd00cd 0x4d4033413b8276 0x92623a8066826b)) (q (w 0x19a068c0d100cd 0x162c033424d9186 0x9462c48066849f 0x88a033c58f00cd) (w 0x9c42dc42238bee 0x53c006425f8126 0x9960f881dc829f 0x43a0eec67103b9)))) (q (q (q (w 0x9a616e80cd05b2 0x9ae1c4812b0649 0x1d2138c75708f5 0x9ce07180c10d2e) (w 0x1c0c03e42758d96 0x9ee38980cc84f3 0x1da13ec27902fd 0x190c692427f85d2)) (q (w 0x2f442087ff09ee 0x73c03d810e850f 0x434046407b8386 0x4360f08d15021e) (w 0x78408741c380ee 0x3dc6a78cab00ee 0x345404642898212 0xa8607781b08527))) (q (q (w 0x13ac66e85710476 0xa8e1c580f70706 0x165414388531a81 0x36f41b287d2850f) (w 0x16540868077050e 0x4041cc839b0546 0x43a143c6a10212 0x13d45bb8191019e)) (q (w 0x13ac03b81950176 0x43c67b808c8553 0xaa403d81e11a2a 0x20f43fd82898512) (w 0xa1c074823d10c6 0x8f60b180e902b2 0xa1e2ca88ed1805 0xaa611d82110019))))))) (q (q (q (q (q (q (w 0x8f4156c7050ed9 0x5fc139827504fa 0x11840df423d81c6 0xabe194868f0242) (w 0xa8e1cb82a30199 0x12c12283e71021 0x484092824f037e 0x79c0ae834302ae)) (q (w 0x38c080821b043a 0x21cc157876d0642 0x58a092c0e3101a 0x219c42087ff0512) (w 0x1c143b682a3024a 0x6cc2ec85e30bc2 0x1a7c084823d0ba6 0x3a4139817f0d42))) (q (q (w 0x49613e80e304ea 0x1dc0d880d51755 0x23211ec4eb0212 0x4240ca85330992) (w 0x44c600428989d6 0xcc2089c0bb05ca 0x15c403482a38276 0x58a034c35f0d9a)) (q (w 0xec402042af821a 0x58c03c80e70552 0x2bbc59681128083 0x1b3c154823d0f8e) (w 0x1a407b804100ee 0x49407882750eda 0x9cc13e828902fe 0x39c5d882a880d3)))) (q (q (q (w 0x1c14034411380f2 0x1a613a815902fe 0x345403b80bb0559 0x7a4279808d02c6) (w 0xe4c01542b38b2a 0x48445180f70e8e 0x15f42bf816308ca 0x2bbc57587cf10b6)) (q (w 0x1a8408082b3107a 0x165407485d901e2 0x58a015c1590212 0x654299808d1a2a) (w 0x42403481590056 0x9f427580e304ea 0x20a015c17f024a 0x6a2034c51f19ce))) (q (q (w 0x38b41b383dd18ce 0x1ada092c39f065e 0x1d20d4c05110f6 0x284083402b8056) (w 0x5641808c0919d2 0x8ec2b840a182c6 0x204213acb6b020f 0x9f60df824f092e)) (q (w 0xace2be88590c41 0xae60848c0301ed 0x58a15dc6cb02c5 0xaec13942bf80ae) (w 0x58c05c814a8577 0xb2e16a8076858b 0xb4628f8bc90131 0xb5626d82350c75))))) (q (q (q (q (w 0x5aa16bc57702b1 0x5fc2bb81590d9e 0xb7601582d98576 0x5fa170c5c302fd) (w 0x69c2b842eb8f96 0x1a540bf806f05e7 0xac17582dd0056 0x884114806480df)) (q (w 0xf84366839c85bb 0xa5c15d806f0eea 0xbcc015817f07ae 0x1d040bf42eb8056) (w 0x1a54015877505d6 0xb84015406f80de 0xbae21983f285c3 0x2d5a17ac6651a7d))) (q (q (w 0x20ac17a810f052a 0x18bc20e84f11086 0xbc428e82d100ee 0x23403e85930a1a) (w 0x1cc2b880ef0026 0xf5c3b480750026 0xac34a817f05a3 0x5fa170c2e10576)) (q (w 0xb8415d802b05ae 0xa6a16bc02b05b2 0xac03787690dea 0x5f45b9429b8d2a) (w 0x2dca0bdc63b02f6 0x340bd818b0312 0x1b3415d829b051e 0x5ee015876905ae)))) (q (q (q (w 0x1c9c31d818b127d 0x5ec37d85710ca2 0xb5c01587690576 0x18ac0c6417b8d2a) (w 0x4740068049022e 0xb3416381f303da 0x1dc00c8074822f 0x7b415e811502fb)) (q (w 0x1d208ac76d0282 0x234087818b97f2 0x6a2147c2cf0eda 0xc8c27a823f080a) (w 0x200c24888090f2e 0x2ec5c68d170ff6 0x6a618280770132 0x45416482cf051e))) (q (q (w 0x1cb43728101022e 0x514270808d09d6 0x3dc1c584df00ca 0x4563b6857701d2) (w 0x13ac08082cf0351 0x14b46284117811a 0x45e3b686e5022e 0x45c08781370315)) (q (w 0x3c43b6838b022a 0x5140ad816102ca 0x234032836906ee 0x3dc0bd84e109be) (w 0x15dc07483390e5a 0x1bc3a086cd0576 0x1a5416b802b0ed2 0x2340f28158822b)))))) (q (q (q (q (q (w 0x11a08bc13717f2 0x19cc106820f060a 0x45c0878141038a 0xdd4129876d00ea) (w 0x1bc15b811504aa 0x1d0419c82bb0aee 0xb5c34a802b0ed2 0x93a037c17f04f2)) (q (w 0x258c163411581a2 0x1bc13941459ade 0x56e0e5825080df 0x5866cd81d116c5) (w 0x84c0b2c23504a1 0xa64443802e82f7 0xb40a5402f8ec6 0xdc36a86ba82ff))) (q (q (w 0x4fa0c5c14b0002 0x52426785971cc6 0x23406081090366 0x2c40a9413f813a) (w 0x12e08081db0096 0x1db2058c18b02c5 0x7e00f80cb0596 0x2c605882c50001)) (q (w 0x1d2065c673110d 0xc3408441498d4e 0x402b808d00c6 0x74c353818302c6) (w 0x62e029809d0182 0x62c00080370295 0x7c0da817f02c6 0x3ec339802e8317)))) (q (q (q (w 0x2c400f81630ec6 0x6d4000818b0532 0x1c19e83248003 0x1bc343810101fa) (w 0x13200fc0f101c6 0x1d403e807305da 0x442017c06f011a 0x138436686fb0496)) (q (w 0x5e417e40b18ce2 0x21c04c80c98192 0x1d403e802f0406 0x34c19840fb811a) (w 0x1bec0bc862905a2 0x50414a86730196 0x164c05880fb021e 0x1da42e383690b86))) (q (q (w 0x1c143b683d70d72 0x2c63a1868502c6 0xb42065c74302b1 0x1bec065828b02d6) (w 0xf5c35c85c30ed2 0x20f427840d382d2 0x21c2f285230562 0x1384046807305a2)) (q (w 0x1bc08080d30c52 0x1f41eb86b90b26 0x2c407882250b86 0x1db2069c68502d2) (w 0x3dc08d8b7b05f6 0x147c04c8bf701ce 0x1e5c27b84f10156 0xbc026808710d6))))) (q (q (q (q (w 0x43c024808d00e6 0x1d406986730ce2 0x1f405880f102d2 0x1a1403785930b86) (w 0x1a1c0eb86888163 0x34e342806f0202 0x1aa07dc6e1033d 0xb7c07b406b83e2)) (q (w 0x1c44074411184d2 0x59612481648237 0x10a0c5c5610205 0x4ec3634043860a) (w 0x10f421d8644833f 0xb8c0a080948353 0x25617382cf0002 0x38a05fc0bf0bd9))) (q (q (w 0xb042c040d381a6 0x404069812d117e 0x3f2069c0e31a82 0xe1c6bd406d80da) (w 0x1b40e480d2836b 0x21c4323896f1a82 0x40459387d70fb2 0x1892036c0e300de)) (q (w 0x1b442d88810792 0x1b6267807500de 0x5a2069c12b1c9d 0x1db42a6807703c2) (w 0x1d44b9810f0e0a 0x3dc0ac81a10322 0x30404680e300de 0x14c074870300fa)))) (q (q (q (w 0x71602980e28257 0x320e9c4070b35 0x3bc5b941d7846e 0x51400682fd023a) (w 0x5e208ec6d90dae 0x58c08e81e58dae 0x4ac0ac80530e0a 0x2ec1728db6823b)) (q (w 0x58c0de812b80ee 0x6f40b142038eda 0x43a0dec2030132 0x3c43b6833b129e) (w 0x1db419d81bd0407 0x3dc08e80f10e0a 0x1c0c03e8191011a 0x4760ac805300ea))) (q (q (w 0x3b41378e2f066d 0x5ac32d851919fa 0x358c3ed86790bf6 0x43a0dec42d0a9e) (w 0x3dc07180750f06 0x6f4106c18100a6 0x6f608e81590e0a 0x26e72f83c10135)) (q (w 0x43c45685d31ac5 0x30403781690136 0x1d407480f701e2 0x4740de815900a6) (w 0x43c06781688137 0x3c404d876d08ba 0x38c07480c100ea 0x6f40ac805301ee)))))))) (q (q (q (q (q (q (q (w 0x10c087409b823a 0xb940af813700ee 0x4e42cc415f81ee 0x4e436c816a8273) (w 0x5ae0ac81630273 0x93a04dc11d0136 0x171208ec13b046e 0x6945e7863f0e7e)) (q (w 0x6f63b4851f029a 0x3932056c1ed0159 0x3af40bc420f8b3e 0x43c0a08659015a) (w 0x32403b80190a9a 0x564056c013011a 0x1bc381807d02c6 0x1c143b6872d1c56))) (q (q (w 0x45a064c0530136 0xab208bc0f70676 0x784095414180a6 0xadc08b8405021e) (w 0x4c04680f70676 0x58c0a0815900ea 0x3c404d870300fa 0x32064c0530192)) (q (w 0x138436686cf037a 0x2b40438523011a 0x1cb43828e2b0eda 0x15c2056c06f00fa) (w 0x234270863f034a 0x1da4043814d0a46 0x1d2095c51f00fa 0x7843b6810f022e)))) (q (q (q (w 0x4ac00980990e0a 0x58c15b80ad01e2 0x38c058870300fa 0x32402980e90136) (w 0x83204cc09b0d86 0x140c04680cf0e0a 0x58c381807d00ea 0x2140718711010e)) (q (w 0x14c04c81090182 0x1b5c4b181b08137 0x70a056c0790db2 0x562058c595176a) (w 0x326087807703c2 0x3dc000813705ca 0x3454101808c822f 0x3c46a7807703c2))) (q (q (w 0x1f40b480ad0eda 0x4ae08481b30ba6 0x5dc1c580ad01e1 0x174c07b809b0e06) (w 0x26402980850366 0x3dc04287030256 0x26c02980750132 0x44c15040ad8e0a)) (q (w 0x1b6436b82a9001a 0x1f408481590162 0x2de41c1817701e2 0x21438180ad0e8e) (w 0x26c03a80f70132 0x2b602987050eda 0x15bc28e845b0119 0x18c4154823d01ca))))) (q (q (q (q (w 0x3dc04d81590db2 0x1f406080990212 0x1c143b680750e06 0x22c441487c900a6) (w 0x3454066409b815a 0x56404680770e26 0x21404d81e91b7a 0x1c0c03e80990212)) (q (w 0x14c382876d00ea 0x21605688b11082 0x43a04dc24502b5 0x13240f0808d009a) (w 0x43c0678072815b 0x1dc05d8b7709ea 0x2c9c5778b2d015a 0x8f2058c07500fa))) (q (q (w 0x41e3b680f7020e 0x2340878b7b01e1 0x41c68a81e10082 0x1c143b680b10f8e) (w 0x3a407b816902b2 0x264381802b00fa 0xae0298075010a 0x26401582890105)) (q (w 0x1c0c029807d010a 0x2f5c09082668057 0xbac338842d0afe 0xfd403984610fb2) (w 0x115415980ab10b6 0x3dc0ce82870572 0x106084807d0b2a 0x1db45da82af00ed)))) (q (q (q (w 0x1d407b81590e0a 0xac2ca80e90bb2 0x14c084870300fa 0x1b0c042402b8132) (w 0x13fc138402b8056 0x7a44348dce810b 0x2c634d82708133 0x7f42a6855300ed)) (q (w 0xefc2cc808d0342 0x17e40b386cb0a5a 0x9c405881510296 0x1f403a875705ce) (w 0x1bc382802b0e06 0x21401586d500a6 0x1b5403740858056 0x191c0bf81028163))) (q (q (w 0x1d40fc8b270162 0x127c06e83808163 0x1fac424885f092a 0x21c0d982010fca) (w 0x1f0c411805b007e 0x40c14082c30f3e 0x2c415b8043021e 0x1dc04681f907fe)) (q (w 0x36f40f48d2309e2 0x2bbc596820f03a6 0x165403a80f70202 0x2c606080570212) (w 0x5403b802d021d 0x3cc04681db033a 0x109404c8e750616 0x1b54080806f01c6)))))) (q (q (q (q (q (w 0x127c24a80750296 0x30402b807d0b2a 0x345a04cc0cd0212 0xae205ec0bd069a) (w 0xb403b823d0ba6 0x2640c181030296 0x1f42ca80f7017a 0x26606080570212)) (q (w 0x9843cf834b02b9 0x540fd803f03b6 0x10c08781cf0402 0x23403b84cd020a) (w 0x2ff46ee8bdd0c42 0x125408080870366 0x3042ca849f01ee 0x10c08140158212))) (q (q (w 0x377400a808d00ee 0x21c0d988e317fa 0x216c440809900b6 0x2c43e387e7102e) (w 0x165403a80f70182 0x1b2c02b810900fa 0x14c381870505ce 0x1b200ac02b010a)) (q (w 0x30404681a10daa 0x1dc36581b30086 0xb9406f80f100b6 0x5404a8001026e) (w 0x42407b870505ce 0xac02b8053010a 0x1b60e784ec802b 0x1bc0ed84c7107d)))) (q (q (q (w 0x78c01f86d50f3a 0x22040fd8201071e 0xa0403687e7102e 0x3340878103039e) (w 0x3dc02d815f005a 0x14cc046853700ea 0x20c0ca82e70182 0x234264810900fa)) (q (w 0x540ca80830a66 0x214029807d0212 0x5601587050e06 0x26a015c207037d) (w 0x4d400680650982 0x31e4708822d0276 0xfe00a839f1146 0x1b636b839d08a5))) (q (q (w 0x22a041c39d0289 0xbfc615803703da 0x3840b14085802a 0x131c256408b802a) (w 0xa7204cc74704ee 0x178c2f08617199a 0xffc211846d0132 0x1e5c411882f0c92)) (q (w 0x3c455c8c3715d6 0x20142d2829f02a6 0xfc40087fb1006 0x300467c86a90d56) (w 0x2ec174861d001e 0x40403b819516fa 0x1a1407481090182 0xfe029807d039e))))) (q (q (q (q (w 0x345402f820519b9 0x40c2838015007e 0x1c0c029810f00ea 0x22c029876d02c6) (w 0x7840238372807f 0xea41f1404785fe 0x15343b6408b834e 0x684046807d00ee)) (q (w 0x1c0c0f0870500de 0xdc0b180e1019e 0x2660298075002a 0xb1433980cf008d) (w 0x26604c80150532 0x52c0ac80630109 0x9f2042c0150132 0x9d45eb823b049a))) (q (q (w 0x1b34338842d013e 0xe741088e468133 0x4f466e409b8592 0x1a454980e70602) (w 0x232034c51f032a 0x5f204fc66507ca 0x1f4024808d17ee 0x15dc0ac87030026)) (q (w 0x541628085021e 0x562024c0530eda 0x6402b808d0132 0x5436182c5001e) (w 0x73c17480490212 0x14c3b68085021e 0x1dc03a805304f2 0x30e404d40b180a6)))) (q (q (q (w 0x434073859519ba 0x4243b686cb02b2 0x2c418080530092 0x1f403a8015058a) (w 0x5402980b10142 0x5aa024c7050d96 0xfc0ac409b8daa 0x124084800f00ae)) (q (w 0x1db4042810f05d2 0x234037809b00a6 0x124081801916fa 0x2140878075039e) (w 0x14c13c80530eda 0x5640a18014801f 0x58c029800f00ee 0x38c1f482928033))) (q (q (w 0x56400c8109007e 0x304042810f02c6 0x1dc03a876d0092 0x22200cc053001e) (w 0xc041d580170346 0x18c01b86e10296 0x21400a80190eb2 0x14c00780770092)) (q (w 0x8cc6b1400f8e0a 0x9441038114802b 0x6600780a6802f 0x56201bc5ab032d) (w 0x63201fc0771a2a 0x3bc11d83b30e4e 0x1260f685710276 0x272042c5f915e1))))))) (q (q (q (q (q (q (w 0x3c05a4089801e 0x2600780088137 0x2a02cc00f00b1 0x3c008400b801e) (w 0x3e007813e8023 0x276029812f0111 0x3c41a2807b08e1 0x14c3b680750112)) (q (w 0x43c00e8076814f 0xf1c02980c71c92 0x1fe41f2808d0dca 0x1fb445386b3031e) (w 0x11c44368ab906ae 0x29c0b1807b1be2 0x1b0c03780e31132 0x1d404481010032))) (q (q (w 0x7602981090eda 0x43a03dc0c702c5 0x6400e807b013e 0x23200ec05300ea) (w 0x58c067807b979a 0x96447d8881021e 0x27e04480c10d4e 0x27c078802502c5)) (q (w 0xf82053c0750212 0x6dc1978c5b0062 0xce413d839f1c92 0x29c08781cf08e2) (w 0x4243b6809f01e2 0x304353809b01d2 0x14c0448075003a 0x6840678162813f)))) (q (q (q (w 0x56400e809f0206 0x2b2c0548048803b 0x34cc6c780b701e2 0x7440e481e100ee) (w 0x1e6445d82a5021e 0x229c45587ff10ea 0x38c55388f7114a 0x58c0ac86c300de)) (q (w 0x4243b680750202 0x2240ba80f701d2 0x47a024c01d00a6 0x360428f81310cb2) (w 0x1d141c982630046 0x1dc0ce8c89016e 0x23dc15281e103a2 0x1e6407a816302b2))) (q (q (w 0x43c3ff8c3710be 0x229445388a91156 0x3043538aa9101e 0x7407b81750092) (w 0x1d4044810101d2 0x7602981090eda 0x120c1f584e502e1 0x12ac01e84148047)) (q (w 0x30dc5e640498b2e 0x27e3538039114e 0x23407d810b0295 0x219c603810f013e) (w 0x3043538039114a 0x22402b876d0d8a 0x30407d807a813f 0x1ee04f806f0172))))) (q (q (q (q (w 0x442bf8025000d 0x72403d81b30296 0x1f3c6038647021e 0x229c44f8867186e) (w 0x38c0478899114a 0x1d400c809f00de 0x7402b85970eda 0x1ee02981090112)) (q (w 0x2f2c08285170095 0x3040248e75099e 0x23420183f90d96 0x7445fa810101f6) (w 0x229c61b82570392 0x1bc32288a910be 0x165c5c888a510ce 0x27e044810900ae))) (q (q (w 0x442bf800b000d 0x1b5404f81b30296 0x227c0e881c90f9e 0x3dc0ba8b9104ae) (w 0x1db403a801900f6 0x22400e80570b2e 0x13a003c0530212 0x2b5c094812d03a2)) (q (w 0x442bf800b01e2 0x165c08081b30296 0x38c084808900ae 0x3ec36581a0809f) (w 0x227c3ff87cf009e 0x1c36a808f114a 0x165c3b680750032 0x424044801d00ae)))) (q (q (q (w 0xe7c197400780a6 0x58c2a380f8809f 0x1b2c003801902b2 0x1dc050801880f7) (w 0x31c06f876d05d2 0x1b2c029807b0002 0xb9436580c8813f 0x14c07b876d05c6)) (q (w 0x1ee03d8001013e 0x27e2db827f0ed9 0x29e2ce83cd0e5d 0x2a608e817b0019) (w 0x1932058c2330a19 0x7442e082ab0232 0x68466a40b58472 0xa34105886701c6))) (q (q (w 0x2294070810b05fe 0x2240c2822b021e 0x2de0f980750182 0x85c1168acf01c5) (w 0x218c19c8ac5065e 0x40c0e78c0708e2 0x2dc0788025021e 0x1a9c178839d001a)) (q (w 0x1d405085470446 0x3043b680890032 0x56400e807b00a6 0x119c025401d82c6) (w 0x7403180068097 0x345404f810e803b 0x740008053019e 0x9427d80f0816f)))))) (q (q (q (q (q (w 0x133c050809f021e 0x1db405b808d0342 0x64084801d0002 0x1ec06080750d4e) (w 0x27e0ac80530112 0x28600e805b0001 0x35e467f803d0045 0x13ac3b6810f0206)) (q (w 0x30403a86a70032 0x2ff45d4808900f6 0x217c05080870022 0x227c45488670f9e) (w 0x15c2cb8039114a 0x3040448075013e 0x42403d801d0002 0x88c041401180a6))) (q (q (w 0x400882cf0032 0x440318159003a 0x44c1d882a88023 0xf4390401d80f2) (w 0x79c2c982150bd2 0x363c1fa80210a0a 0x1dc322816f18ee 0x219c3ff879904b6)) (q (w 0x72400680ab03c2 0x23dc08788a51156 0x2aa4238816105e2 0x151c11186a7101e) (w 0x1db400c800700ea 0x224008817501ee 0x5a403d80530182 0x40c06781a08043)))) (q (q (q (w 0x32c0b4802100f6 0x1224232804a8043 0x21d461b8d811a26 0x1db40448aa9114e) (w 0x14c07b807b0182 0x1a9c32280e30022 0x15c06988a510ce 0x227c404802101d2)) (q (w 0x22ac3cc80f1036a 0x3043b680751552 0x440ba80f700f6 0x72436a80530112) (w 0x1ffc15382a503a2 0x229401080e902ea 0x1db404480751552 0x14c07b807b0182))) (q (q (w 0x1b5400540238022 0x14c01080e90046 0x36455f80fc8047 0x38c005807701e2) (w 0x8c0d086d50086 0x1ffc43a805b010e 0x2aa408788a5114e 0x40403a86a7101e)) (q (w 0x22400880f70eda 0x3a402b807b0182 0x752011c0530042 0x394327865501ae) (w 0x17e41118ca50a2a 0x3a458380850a8e 0x1c00c80230042 0x22403a880f021e))))) (q (q (q (q (w 0x3dc3b6807b0182 0x8c0a580530022 0x1db40088117000f 0xe0c628402180a6) (w 0x7241fc828502ae 0x2d432386450806 0x157c43387ff1012 0x2aa400788a5113e)) (q (w 0x6403a81a10d4e 0x404078802100ae 0xb3c060808902ea 0x78403d815f011a) (w 0x407b82e500ee 0x1db40038137021e 0x562007c0530022 0x1dc0f0800f012a))) (q (q (w 0x409b82e5021e 0x14c3b680f7000e 0x1e38380018022 0x8a416d82d50739) (w 0x1dd417b80610356 0x2e8c0e0400f8002 0x262008c081046a 0x8dc0d740198d86)) (q (w 0x772010c775034e 0x8e00081ed05f2 0x3401a81890055 0x35bc0a2873b03e2) (w 0x1b5c1ce81ef0122 0xbdc036800105ee 0x30c428402b8002 0x16e404981f111ba)))) (q (q (q (w 0x1b5c0a2403d8002 0x10e00082f7040a 0x1dd400282f30c75 0x11f2025c0010466) (w 0x140b68237046a 0x232a02dc00105ee 0xb24585851d0752 0x16a030c00105ee)) (q (w 0x38402f404b8096 0xb40cd405b8086 0x75a016c00101f6 0xa5c0624063846a) (w 0x18ec11082dd06da 0x1dd40d6824300c6 0x762002c001000a 0x8240e08011014a))) (q (q (w 0x6bc01083d9001a 0xa5c03182dd00ca 0x1400787750522 0xa64023400f8002) (w 0x20a008c673019e 0x109c01440218d9a 0x7bc16d8035081a 0x42b880810752)) (q (w 0x39c588803c8053 0x336c12f83c11886 0x3b42c98164806b 0x16c0308265011e) (w 0x20c2fb801500be 0xd601a8000807b 0x19c05481cb04d9 0x11e16e8001033e))))))))) (q (q (q (q (q (q (q (w 0x2032c2fb0001 0xd64000406785f2 0x1e61b0800080db 0x203dc2b50001) (w 0xd8c000408185ee 0x22672f8000810b 0x2048cb350001 0x16e400040938336)) (q (w 0x60c58000812b 0x1e40cf8097008d 0x2040924047808e 0x11e023806d0eea) (w 0x19c1788bad029d 0xcfc13540678a9e 0x4400c40798012 0x38a008c05702b2))) (q (q (w 0x43c33281ff0056 0x42403a807d018e 0x1c0088073011a 0x12a008c00900a6) (w 0x1b1c014802f0b26 0x3c08780450116 0x1404380c700d6 0x443ba80470042)) (q (w 0x58c02980070102 0x2b40b1400580ae 0x2294433806f00ea 0x1f408485a3011e) (w 0x14c00386c300ae 0x8c0b1400f8012 0xdec5b282508023 0x440228b6b08b2)))) (q (q (q (w 0x300c2e98671085a 0x1dc0ce86270986 0x217c0ac8289001e 0x1f42d1808f1152) (w 0x15c00280f70d86 0x240298109000e 0xb3c118801a8023 0x1340d4810f01fe)) (q (w 0x6c406a8011011a 0x67460186270ba6 0x564007828900ee 0x22a443387c910be) (w 0x168c037808f114a 0x1c03e81090d86 0x15c00280f700ea 0x9ea007c00900a6))) (q (q (w 0x3c02b80e90162 0x4602b815900a6 0x51a00cc1330121 0x229c05184a915f6) (w 0x21ac55c87cd105a 0xec332804d006e 0x1bc00c810f05de 0x1d403e86e50d86)) (q (w 0x1dc30a800501ee 0x1cc04680110126 0x77c003800f002a 0x15c0b180530012) (w 0x82002c05702b2 0x3e3a181590102 0x3c008c6cb01d1 0x79401a400f80a6))))) (q (q (q (q (w 0x6e0298065012a 0x174c0d88b6b01d9 0x1dc0498bd70082 0x1c68a8013085a) (w 0x3c0118671000a 0x1b2c08d400f80a6 0x3e0078053010e 0x64397841f021d)) (q (w 0x3c046807d0b3a 0x1c03a8005013a 0x2f82009c00900a6 0x1cc00980870a46) (w 0x167404e800f011a 0x14c003807d000a 0x1c4c00840058012 0x160298005019a))) (q (q (w 0x1cc20d400f8302 0x24007807500fa 0x14c0a4401180a6 0x18c2009c00f0012) (w 0x58c0488089030e 0x14c0bc80888033 0x6636a80188043 0x3a4029802b04f5)) (q (w 0xbbc01f402380a6 0xe2c19f84110222 0x1d400c810f01ee 0x14c00480f101d2) (w 0xffc0134029801e 0x13c40198199015e 0x1a403b85d90d16 0x43c09c8d150212)))) (q (q (q (w 0x219c2ce80190206 0x1a9c6ef88a51082 0x3c004807d00ea 0x3c40b1800500a6) (w 0x3a400380290046 0x2fb2013c15900a6 0x16c15f40298b26 0x7ac03b402b800a)) (q (w 0x1044167811105de 0xac07b838b067e 0x42400c80f1021e 0x1f403a808d12ce) (w 0x564007800900a6 0x14c003802701d2 0x40c00380270022 0x229a013c0050032))) (q (q (w 0x1a9c0848bc300ba 0x8c07b807d00ea 0x3c00c810f000e 0xa8a015c00900a6) (w 0x1d43188c590672 0x6408782810206 0x14029800f0012 0xce02981e4805f)) (q (w 0x89c11782dd002d 0xce436c80630772 0xe0c01981110822 0x8c07b802b005e) (w 0x9c03a8019021e 0x5e029800f0012 0x20cc001812700a1 0xffc23581c7039a)))))) (q (q (q (q (q (w 0x12420b80370c8e 0x1c03e80a7082a 0x398c452888110ce 0x1a1401c85970bb2) (w 0x1a9c00c8103021e 0x240ef80e900ea 0xe0028053001e 0x4240ac813904f5)) (q (w 0x14c07480170006 0x24c021801a8007 0x16746d48bed010e 0x23403a800700fa) (w 0x5c00c800300be 0x3c0048053000a 0x714001c6d502c6 0x168c6088192802f))) (q (q (w 0x42408181551ba2 0x1d40748015019e 0x1dc21a85150a3e 0x20c108806101ce) (w 0x3c00b80090102 0x66029800503be 0x343410d81f70505 0x2204344803d068e)) (q (w 0x2c9c2d68ac5114e 0xdc5c488631572 0x68403f80731b9e 0x14540738019011a) (w 0x20c108843500c2 0x2041e3807d00ea 0x24007801703be 0x660298013000a)))) (q (q (q (w 0x2de409085d3037d 0x2bac4048461064a 0x14ac19f889f06de 0x56400c80f70716) (w 0x3c40748075000e 0x1400b800f00a6 0x314a00cc0130012 0xd2441d810309a2)) (q (w 0x118c1b281bb019e 0x1764046821b0432 0x373c3448d130bd6 0x227c43388750562) (w 0x16746ef88a5114e 0x20c00384a500fa 0x56403a80e90102 0x2400780f10032))) (q (q (w 0x5c0ef80050026 0x1e400f401b80a6 0x21d4404821d0432 0xcfc453889f00b2) (w 0x6c07b838b0a56 0x6407880e900ea 0x2400b80530006 0x344403d4019801e)) (q (w 0x154068809b1c62 0x13c0db81250062 0x2140368025000e 0x6471681f1073e) (w 0x6e00180050102 0x118404382eb01d9 0xfd443a8d130e22 0x16746ef8417114e))))) (q (q (q (q (w 0x7c400d800700fa 0x204716810f1672 0x1d400c80e9004a 0x24007801700a6) (w 0x3744084401b8026 0x22040c88b0d002a 0x14c03a8e8712e6 0x560078009002e)) (q (w 0x33c12880290119 0x43c01082110976 0x1d400e8093002a 0x1c03e801b01ee) (w 0x14c00780090032 0xd94689401582b2 0xe541a8835310e2 0x91c62c88810726))) (q (q (w 0x43c08182811d0e 0x5c007807501d2 0x14c002800903be 0x17640338108803b) (w 0x2bac6e78747011a 0x229444f808710ce 0x1c03e8ddf0e22 0x5400e80890706)) (q (w 0x3a403a801b01ee 0x3c00b80530032 0x560b180130012 0x15c00a40198e86) (w 0x179c16981e68037 0x176c0aa401d8a12 0x240ef800f0036 0x5cc169401f802e)))) (q (q (q (w 0x7c26880bf1072 0x3c415884ab043a 0x22ac44f84390a0e 0x2e241ff87910912) (w 0x90443a8acf04ba 0x37c44538c371a1a 0x167404788a510ce 0x14c03a800700fa)) (q (w 0x4c00b801903be 0xc004801b001e 0x48c05987b08033 0x1c40c781f501b6) (w 0x2c10f80cd0fea 0x640dc84650642 0x2b3c689825d0482 0x30dc43a8df11a1a))) (q (q (w 0x229c24483ff10ce 0x23c3c88b89114a 0x1d4003807d0b3a 0x5402981df0036) (w 0x2400780170006 0x21d407540198026 0x2dfc45383f50a02 0x167428e808f1bd2)) (q (w 0x1b8403e835b001a 0x3ec3ed802d0dbe 0x1d421680190206 0xc0048017001e) (w 0x1402980150036 0x6840038010801b 0x3600d8005001a 0xac2005c00b0295))))))) (q (q (w 0x3404380f1003a 0xffc3c884891156 0x9740dc889f1712 0x30dc6868241159e) (w 0x119445288671be2 0x23c45388751a26 0x1d4003807d0b3a 0x4c004801b03be)) (q (w 0xc0078053002e 0xc00a800d0016 0xc000814a8007 0x28015001a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  intro h58 h59 h64 h114 h115 h119 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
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
  have good : Claims4 f s2475908 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z977,Z4088,Z977,Z977⟩,Z1704,Z2419⟩,⟨⟨(R u71 Z312 71),Z3827,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1181,Z4164,Z1181,Z1181⟩,(R u6 Z1909 6),Z2693⟩,⟨⟨Z553,Z3951,Z553,Z553⟩,Z1407,(R u122 Z2160 122),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z723 71),Z4019,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1533,(R (R Z2302 u41 41) u61 61),Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3635,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1027 u5 5),Z4105,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1769 u51 51),(R Z2458 u64 64)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3874,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1214,(R u70 Z1951 70),Z2760⟩,⟨⟨Z580,Z3969,Z580,Z580⟩,Z1428,Z2224,(R u122 Z3092 122)⟩,⟨⟨Z761,Z4036,Z761,Z761⟩,Z1562,Z2340,Z3372⟩⟩,⟨⟨⟨Z164,Z3710,Z164,Z164⟩,⟨(R u6 Z1069 6),Z4123,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1823,Z2553⟩,⟨⟨Z446,Z3907,Z446,Z446⟩,Z1356,(R u119 (R u71 Z2004 71) 119),(R Z2805 u114 114)⟩,⟨⟨(R Z628 u69 69),Z3985,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1486,Z2241,(R Z3208 u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4053,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1584,Z2366,Z3422⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3763,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1127 7),Z4142,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1852,Z2661⟩,⟨⟨Z503,Z3930,Z503,Z503⟩,Z1385,Z2054,(R u119 (R u115 Z2850 115) 119)⟩,⟨⟨(R u70 Z673 70),(R Z4001 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1512,Z2263,Z3298⟩,⟨⟨Z898,(R Z4070 u114 114),Z898,Z898⟩,Z1637,Z2390,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z995,Z4092,Z995,Z995⟩,Z1715,Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3832,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1191,(R u6 Z1918 6),(R (R (R Z2722 u49 49) u55 55) u61 61)⟩,⟨⟨Z563,Z3955,Z563,Z563⟩,Z1411,(R u59 Z2189 59),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R u71 Z730 71),Z4023,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1537,(R (R Z2323 u105 105) u125 125),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3654,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1041,Z4110,Z1041,Z1041⟩,Z1777,Z2463⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3878,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1293 u25 25) u58 58),(R u7 Z1965 7),Z2765⟩,⟨⟨Z590,Z3973,Z590,Z590⟩,(R (R Z1454 u25 25) u61 61),Z2228,Z3096⟩,⟨⟨Z777,Z4040,Z777,Z777⟩,Z1566,Z2345,Z3378⟩⟩,⟨⟨⟨Z190,Z3716,Z190,Z190⟩,⟨(R u6 Z1076 6),Z4128,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1829,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z463,Z3912,Z463,Z463⟩,(R (R Z1372 u89 89) u123 123),Z2022,(R u119 Z2836 119)⟩,⟨⟨(R u6 Z638 6),Z3989,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1491,Z2251,(R u119 Z3245 119)⟩,⟨⟨Z854,Z4058,Z854,Z854⟩,Z1604,Z2371,Z3434⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3780,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u119 (R u71 Z1146 71) 119),Z4146,(R u119 (R u71 Z1146 71) 119),(R u119 (R u71 Z1146 71) 119)⟩,(R Z1874 u5 5),Z2665⟩,⟨⟨Z512,Z3936,Z512,Z512⟩,Z1389,Z2062,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4007,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1517,Z2268,Z3304⟩,⟨⟨Z929,Z4075,Z929,Z929⟩,(R u1 Z1644 1),Z2396,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3611,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4097,Z1001,Z1001⟩,Z1730,Z2433⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3860,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1198,(R u6 Z1925 6),(R u119 Z2742 119)⟩,⟨⟨Z570,Z3959,Z570,Z570⟩,Z1416,Z2205,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z745,Z4028,Z745,Z745⟩,Z1541,(R (R Z2328 u105 105) u125 125),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3663,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1051 u69 69),Z4114,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u115 Z1784 115),Z2473⟩,⟨⟨Z427,Z3883,Z427,Z427⟩,(R u122 Z1310 122),(R u71 Z1991 71),Z2770⟩,⟨⟨Z610,Z3977,Z610,Z610⟩,(R (R Z1477 u89 89) u125 125),Z2233,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z787,Z4045,Z787,Z787⟩,Z1571,Z2357,Z3386⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3735,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1095 70),Z4132,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1839,(R u119 (R u115 Z2627 115) 119)⟩,⟨⟨Z472,Z3919,Z472,Z472⟩,Z1376,Z2033,(R u119 Z2840 119)⟩,⟨⟨(R u6 Z651 6),Z3993,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1496,Z2255,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z863,Z4062,Z863,Z863⟩,(R Z1612 u64 64),Z2381,Z3441⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3803,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1153 71),(R Z4151 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,(R u115 Z2679 115)⟩,⟨⟨Z521,Z3943,Z521,Z521⟩,Z1393,(R (R Z2138 u41 41) u58 58),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z697 7),Z4011,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1522,Z2273,Z3308⟩,⟨⟨(R u115 Z939 115),Z4079,(R u115 Z939 115),(R u115 Z939 115)⟩,(R u65 Z1679 65),Z2410,Z3519⟩⟩⟩,⟨⟨⟨⟨Z35,Z3616,Z35,Z35⟩,⟨Z1013,Z4101,Z1013,Z1013⟩,(R Z1744 u114 114),Z2442⟩,⟨⟨Z368,Z3864,Z368,Z368⟩,Z1207,(R u70 Z1944 70),Z2755⟩,⟨⟨Z576,Z3963,Z576,Z576⟩,Z1421,(R (R Z2220 u105 105) u123 123),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z752,Z4032,Z752,Z752⟩,Z1549,Z2333,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1057,Z4119,Z1057,Z1057⟩,Z1799,Z2484⟩,⟨⟨Z434,Z3901,Z434,Z434⟩,(R u59 Z1329 59),(R u71 Z1999 71),Z2794⟩,⟨⟨Z619,Z3981,Z619,Z619⟩,Z1481,Z2237,(R u122 Z3196 122)⟩,⟨⟨(R u1 Z798 1),Z4049,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1576,Z2361,Z3405⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3758,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,Z4137,Z1105,Z1105⟩,Z1848,Z2647⟩,⟨⟨Z481,Z3924,Z481,Z481⟩,Z1380,Z2043,(R u119 (R u115 Z2845 115) 119)⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1508,Z2259,Z3294⟩,⟨⟨(R Z894 u114 114),Z4066,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1627,Z2385,Z3462⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3809,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1170,Z4160,Z1170,Z1170⟩,Z1895,(R u115 Z2683 115)⟩,⟨⟨Z528,Z3947,Z528,Z528⟩,Z1403,(R Z2143 u58 58),Z2903⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1529,Z2280,Z3312⟩,⟨⟨Z952,(R Z4083 u114 114),Z952,Z952⟩,Z1696,Z2414,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3569,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z978,Z4089,Z978,Z978⟩,Z1705,Z2420⟩,⟨⟨(R u71 Z313 71),Z3828,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1184,Z4165,Z1184,Z1184⟩,(R u6 Z1912 6),(R Z2699 u114 114)⟩,⟨⟨Z556,Z3952,Z556,Z556⟩,Z1408,(R u122 Z2163 122),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z726 71),Z4020,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2304,Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3644,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1032,(R Z4106 u114 114),Z1032,Z1032⟩,(R Z1770 u51 51),(R Z2459 u64 64)⟩,⟨⟨(R u65 Z396 65),Z3875,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1269,Z1952,Z2761⟩,⟨⟨Z584,Z3970,Z584,Z584⟩,(R (R Z1450 u25 25) u61 61),Z2225,(R u122 Z3093 122)⟩,⟨⟨Z771,Z4037,Z771,Z771⟩,Z1563,Z2341,Z3373⟩⟩,⟨⟨⟨Z187,Z3712,Z187,Z187⟩,⟨(R u6 Z1071 6),Z4124,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1824,Z2560⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,Z1365,Z2011,(R u119 (R u115 Z2833 115) 119)⟩,⟨⟨(R Z630 u69 69),Z3986,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1487,Z2242,Z3211⟩,⟨⟨Z845,Z4054,Z845,Z845⟩,Z1585,Z2367,Z3424⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3775,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1139 71),Z4143,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1860,Z2662⟩,⟨⟨Z506,Z3932,Z506,Z506⟩,Z1386,Z2059,(R u119 Z2856 119)⟩,⟨⟨(R u70 Z674 70),(R Z4002 u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1513,Z2265,Z3299⟩,⟨⟨Z903,Z4072,Z903,Z903⟩,Z1638,Z2392,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z4093,Z998,Z998⟩,Z1718,Z2425⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3854,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1193,(R u6 Z1920 6),(R (R Z2723 u49 49) u55 55)⟩,⟨⟨Z564,Z3956,Z564,Z564⟩,Z1413,(R Z2192 u41 41),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u71 Z732 71),Z4024,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,(R (R Z2325 u105 105) u125 125),Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3656,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1043,Z4111,Z1043,Z1043⟩,(R u115 Z1778 115),Z2466⟩,⟨⟨Z421,Z3879,Z421,Z421⟩,(R (R Z1294 u25 25) u58 58),(R u7 Z1967 7),Z2766⟩,⟨⟨Z596,Z3974,Z596,Z596⟩,Z1457,Z2229,(R Z3103 u123 123)⟩,⟨⟨Z781,(R Z4041 u114 114),Z781,Z781⟩,Z1567,Z2346,Z3380⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3719,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1086 70),Z4129,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1832,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z468,Z3914,Z468,Z468⟩,(R Z1373 u123 123),Z2023,(R u119 (R u115 Z2837 115) 119)⟩,⟨⟨(R u6 Z641 6),Z3990,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1492,Z2252,(R u119 Z3246 119)⟩,⟨⟨Z856,Z4059,Z856,Z856⟩,Z1608,Z2377,Z3436⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3782,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1148 71),(R Z4148 u114 114),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1875 u5 5),Z2666⟩,⟨⟨Z513,Z3937,Z513,Z513⟩,Z1390,Z2117,(R Z2882 u55 55)⟩,⟨⟨Z686,Z4008,Z686,Z686⟩,Z1518,Z2269,Z3305⟩,⟨⟨(R u115 Z931 115),Z4076,(R u115 Z931 115),(R u115 Z931 115)⟩,(R u1 Z1647 1),Z2398,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,Z4098,Z1002,Z1002⟩,Z1741,Z2434⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3861,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1200,(R u70 Z1935 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z571,Z3960,Z571,Z571⟩,Z1418,Z2214,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z746,Z4029,Z746,Z746⟩,Z1543,Z2329,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1053 u69 69),Z4115,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u115 Z1786 115),Z2479⟩,⟨⟨Z428,Z3897,Z428,Z428⟩,(R u122 Z1313 122),(R u71 Z1993 71),Z2771⟩,⟨⟨Z612,Z3978,Z612,Z612⟩,(R Z1478 u125 125),Z2234,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z789,Z4046,Z789,Z789⟩,Z1572,Z2358,Z3388⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3737,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1097 70),(R Z4133 u114 114),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1844,(R u115 Z2630 115)⟩,⟨⟨Z473,Z3920,Z473,Z473⟩,Z1377,Z2035,(R u119 Z2841 119)⟩,⟨⟨(R u6 Z653 6),Z3994,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1497,Z2256,Z3291⟩,⟨⟨Z868,Z4063,Z868,Z868⟩,(R Z1613 u64 64),Z2382,Z3445⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3805,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u119 (R u71 Z1155 71) 119),(R Z4152 u114 114),(R u119 (R u71 Z1155 71) 119),(R u119 (R u71 Z1155 71) 119)⟩,Z1886,(R u115 Z2680 115)⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,Z1394,(R (R Z2140 u41 41) u58 58),(R u119 Z2890 119)⟩,⟨⟨(R u7 Z704 7),Z4012,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1523,Z2275,Z3309⟩,⟨⟨(R u115 Z942 115),Z4080,(R u115 Z942 115),(R u115 Z942 115)⟩,(R (R Z1687 u105 105) u113 113),Z2411,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1019,Z4102,Z1019,Z1019⟩,(R Z1745 u114 114),Z2444⟩,⟨⟨(R u1 Z370 1),Z3866,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1210,(R u70 Z1946 70),Z2756⟩,⟨⟨Z577,Z3964,Z577,Z577⟩,Z1422,(R Z2221 u123 123),(R u122 Z3089 122)⟩,⟨⟨Z755,Z4033,Z755,Z755⟩,Z1550,Z2334,Z3341⟩⟩,⟨⟨⟨Z161,Z3696,Z161,Z161⟩,⟨(R u6 Z1060 6),Z4120,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1812,Z2485⟩,⟨⟨Z437,Z3902,Z437,Z437⟩,(R Z1343 u25 25),(R u119 (R u71 Z2000 71) 119),(R Z2800 u114 114)⟩,⟨⟨Z622,Z3982,Z622,Z622⟩,Z1482,Z2238,(R u122 Z3197 122)⟩,⟨⟨(R u65 Z821 65),Z4050,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1578,Z2362,Z3410⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3759,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1110,Z4138,Z1110,Z1110⟩,Z1849,Z2658⟩,⟨⟨Z486,(R Z3925 u114 114),Z486,Z486⟩,Z1381,Z2045,(R u119 Z2846 119)⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1509,Z2260,Z3295⟩,⟨⟨(R Z895 u114 114),Z4067,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1634,Z2386,Z3469⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3817,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1172,Z4161,Z1172,Z1172⟩,(R Z1901 u69 69),Z2690⟩,⟨⟨Z550,Z3948,Z550,Z550⟩,Z1404,Z2154,Z2911⟩,⟨⟨(R u71 Z717 71),Z4016,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1530,Z2291,Z3314⟩,⟨⟨Z973,Z4085,Z973,Z973⟩,Z1698,Z2415,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z4090,Z988,Z988⟩,Z1707,Z2421⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3829,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1186,Z4166,Z1186,Z1186⟩,(R u6 Z1914 6),Z2700⟩,⟨⟨Z557,Z3953,Z557,Z557⟩,Z1409,(R Z2165 u105 105),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z727 71),Z4021,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1535,Z2306,Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3645,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z4108,Z1035,Z1035⟩,(R Z1772 u51 51),(R Z2460 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3876,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1291 u25 25) u58 58),Z1958,Z2762⟩,⟨⟨Z586,Z3971,Z586,Z586⟩,(R (R Z1451 u25 25) u61 61),Z2226,(R u122 Z3094 122)⟩,⟨⟨Z772,Z4038,Z772,Z772⟩,Z1564,Z2342,Z3375⟩⟩,⟨⟨⟨Z188,Z3713,Z188,Z188⟩,⟨(R u6 Z1073 6),(R Z4125 u114 114),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1825,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z451,Z3909,Z451,Z451⟩,(R (R Z1370 u89 89) u123 123),Z2016,(R u119 Z2834 119)⟩,⟨⟨Z633,Z3987,Z633,Z633⟩,Z1488,Z2243,(R u59 Z3230 59)⟩,⟨⟨Z847,Z4055,Z847,Z847⟩,Z1586,Z2368,Z3432⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3776,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1142 71),Z4144,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2663⟩,⟨⟨Z507,Z3933,Z507,Z507⟩,Z1387,Z2060,Z2859⟩,⟨⟨(R u70 Z676 70),Z4005,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1514,Z2266,Z3300⟩,⟨⟨(R Z924 u51 51),Z4073,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1639,Z2394,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z4094,Z999,Z999⟩,Z1720,Z2427⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3858,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1194,(R u6 Z1921 6),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z567,Z3957,Z567,Z567⟩,Z1414,Z2201,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z735,(R Z4025 u114 114),Z735,Z735⟩,Z1539,(R Z2326 u125 125),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3658,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1045,Z4112,Z1045,Z1045⟩,(R u115 Z1780 115),Z2470⟩,⟨⟨Z424,Z3880,Z424,Z424⟩,(R Z1295 u58 58),(R Z1979 u55 55),Z2767⟩,⟨⟨Z599,Z3975,Z599,Z599⟩,Z1468,Z2230,Z3158⟩,⟨⟨Z784,Z4043,Z784,Z784⟩,Z1569,Z2348,Z3382⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3722,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1089 70),Z4130,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1834,(R Z2567 u58 58)⟩,⟨⟨Z469,Z3916,Z469,Z469⟩,(R (R Z1374 u89 89) u123 123),Z2025,(R u119 (R u115 Z2838 115) 119)⟩,⟨⟨(R u6 Z642 6),Z3991,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1493,Z2253,Z3247⟩,⟨⟨Z858,Z4060,Z858,Z858⟩,(R Z1609 u64 64),Z2379,Z3437⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3783,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1150 71),(R Z4149 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1877 u5 5),Z2667⟩,⟨⟨Z516,Z3938,Z516,Z516⟩,Z1391,Z2132,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4009,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1519,Z2271,Z3306⟩,⟨⟨(R u115 Z933 115),Z4077,(R u115 Z933 115),(R u115 Z933 115)⟩,(R u65 Z1670 65),Z2407,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3614,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,Z4099,Z1003,Z1003⟩,(R Z1742 u114 114),Z2435⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3862,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1202,(R u70 Z1938 70),Z2753⟩,⟨⟨Z574,Z3961,Z574,Z574⟩,Z1419,(R (R Z2217 u105 105) u123 123),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z749,Z4030,Z749,Z749⟩,Z1544,Z2330,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3683,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1054 u69 69),(R Z4116 u114 114),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u115 Z1789 115),Z2482⟩,⟨⟨Z431,Z3898,Z431,Z431⟩,(R Z1316 u89 89),(R u119 (R u71 Z1994 71) 119),Z2776⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,(R (R Z1479 u89 89) u125 125),Z2235,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z792,Z4047,Z792,Z792⟩,Z1573,Z2359,Z3390⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3754,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1100 70),Z4135,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1846,(R u119 (R u115 Z2639 115) 119)⟩,⟨⟨Z474,Z3921,Z474,Z474⟩,Z1378,Z2037,(R u119 (R u115 Z2843 115) 119)⟩,⟨⟨Z656,Z3995,Z656,Z656⟩,Z1499,Z2257,Z3292⟩,⟨⟨Z872,Z4064,Z872,Z872⟩,Z1617,Z2383,Z3446⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3806,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u119 (R u71 Z1156 71) 119),Z4158,(R u119 (R u71 Z1156 71) 119),(R u119 (R u71 Z1156 71) 119)⟩,Z1889,(R u115 Z2681 115)⟩,⟨⟨Z526,Z3945,Z526,Z526⟩,Z1395,(R (R Z2141 u41 41) u58 58),(R u119 Z2892 119)⟩,⟨⟨(R u7 Z706 7),Z4013,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1525,Z2276,Z3310⟩,⟨⟨Z945,Z4081,Z945,Z945⟩,Z1693,Z2412,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1022,Z4103,Z1022,Z1022⟩,Z1746,Z2450⟩,⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1212,(R u70 Z1949 70),Z2758⟩,⟨⟨Z578,(R Z3965 u114 114),Z578,Z578⟩,Z1424,(R (R Z2222 u105 105) u123 123),(R u122 Z3090 122)⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,Z1559,Z2335,Z3351⟩⟩,⟨⟨⟨Z162,Z3707,Z162,Z162⟩,⟨(R u6 Z1063 6),Z4121,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1818,Z2486⟩,⟨⟨Z440,Z3904,Z440,Z440⟩,Z1353,(R u71 Z2002 71),(R Z2801 u114 114)⟩,⟨⟨Z625,Z3983,Z625,Z625⟩,Z1484,Z2239,Z3200⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1579,Z2363,Z3415⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3760,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1113 7),Z4139,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1850,Z2659⟩,⟨⟨Z495,(R Z3926 u114 114),Z495,Z495⟩,Z1382,Z2048,(R u119 Z2847 119)⟩,⟨⟨(R u70 Z668 70),Z3999,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1510,Z2261,Z3296⟩,⟨⟨(R Z896 u114 114),Z4068,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1635,Z2387,Z3470⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3823,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1174,Z4162,Z1174,Z1174⟩,(R Z1902 u69 69),Z2691⟩,⟨⟨Z551,Z3949,Z551,Z551⟩,Z1405,(R u122 Z2155 122),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z720 71),Z4017,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1531,(R (R Z2297 u41 41) u61 61),Z3315⟩,⟨⟨Z975,Z4086,Z975,Z975⟩,Z1699,Z2416,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z4091,Z992,Z992⟩,Z1710,Z2422⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,⟨Z1187,Z4167,Z1187,Z1187⟩,(R u6 Z1915 6),(R (R (R Z2721 u49 49) u55 55) u61 61)⟩,⟨⟨Z560,Z3954,Z560,Z560⟩,Z1410,Z2170,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z729 71),Z4022,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1536,Z2317,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3653,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1039,Z4109,Z1039,Z1039⟩,(R u115 Z1775 115),(R Z2461 u64 64)⟩,⟨⟨(R u65 Z405 65),Z3877,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1962 7),Z2764⟩,⟨⟨Z587,Z3972,Z587,Z587⟩,(R (R Z1453 u25 25) u61 61),Z2227,Z3095⟩,⟨⟨Z775,Z4039,Z775,Z775⟩,Z1565,Z2343,Z3376⟩⟩,⟨⟨⟨Z189,Z3715,Z189,Z189⟩,⟨(R u6 Z1074 6),Z4127,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z457,Z3910,Z457,Z457⟩,(R (R Z1371 u89 89) u123 123),Z2019,(R u119 Z2835 119)⟩,⟨⟨(R u6 Z635 6),Z3988,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1490,Z2250,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨Z849,(R Z4056 u114 114),Z849,Z849⟩,Z1587,Z2369,Z3433⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3778,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1144 71),Z4145,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2664⟩,⟨⟨Z510,Z3934,Z510,Z510⟩,Z1388,Z2061,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4006,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1516,Z2267,Z3302⟩,⟨⟨(R u115 Z928 115),Z4074,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1640,Z2395,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,(R Z4095 u114 114),Z1000,Z1000⟩,Z1721,Z2430⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3859,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1196,(R u6 Z1923 6),(R (R (R Z2726 u49 49) u55 55) u61 61)⟩,⟨⟨Z569,Z3958,Z569,Z569⟩,Z1415,Z2203,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z739,Z4027,Z739,Z739⟩,Z1540,(R (R Z2327 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,Z4113,Z1048,Z1048⟩,Z1783,Z2472⟩,⟨⟨Z425,Z3881,Z425,Z425⟩,(R u122 Z1308 122),(R u71 Z1988 71),Z2768⟩,⟨⟨(R Z602 u5 5),Z3976,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1476 u89 89) u125 125),Z2231,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z786,Z4044,Z786,Z786⟩,Z1570,Z2356,Z3384⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3733,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1091 70),Z4131,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1837,(R u119 (R u115 Z2626 115) 119)⟩,⟨⟨Z471,Z3918,Z471,Z471⟩,Z1375,Z2028,(R u119 (R u115 Z2839 115) 119)⟩,⟨⟨(R u6 Z644 6),Z3992,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1494,Z2254,(R u119 Z3257 119)⟩,⟨⟨Z860,Z4061,Z860,Z860⟩,(R Z1610 u64 64),Z2380,Z3439⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3801,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u119 (R u71 Z1152 71) 119),(R Z4150 u114 114),(R u119 (R u71 Z1152 71) 119),(R u119 (R u71 Z1152 71) 119)⟩,Z1880,(R u115 Z2678 115)⟩,⟨⟨Z519,Z3942,Z519,Z519⟩,Z1392,Z2135,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4010,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1520,Z2272,Z3307⟩,⟨⟨(R u115 Z937 115),Z4078,(R u115 Z937 115),(R u115 Z937 115)⟩,(R u65 Z1673 65),Z2409,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3615,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,Z4100,Z1004,Z1004⟩,(R Z1743 u114 114),Z2437⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3863,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1204,(R u70 Z1940 70),Z2754⟩,⟨⟨Z575,Z3962,Z575,Z575⟩,Z1420,(R (R Z2219 u105 105) u123 123),Z3052⟩,⟨⟨Z751,Z4031,Z751,Z751⟩,Z1547,Z2332,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3688,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1056 u69 69),Z4118,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1794,Z2483⟩,⟨⟨Z433,Z3900,Z433,Z433⟩,Z1322,(R u71 Z1997 71),Z2779⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,(R (R Z1480 u89 89) u125 125),Z2236,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4048,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1575,Z2360,Z3403⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3756,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1102 70),Z4136,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1847,(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,Z1379,Z2042,(R u119 (R u115 Z2844 115) 119)⟩,⟨⟨(R u70 Z661 70),Z3996,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1500,Z2258,Z3293⟩,⟨⟨Z873,Z4065,Z873,Z873⟩,Z1626,Z2384,Z3456⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3808,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,Z1892,(R u115 Z2682 115)⟩,⟨⟨Z527,Z3946,Z527,Z527⟩,Z1402,(R (R Z2142 u41 41) u58 58),(R u119 Z2894 119)⟩,⟨⟨Z709,Z4014,Z709,Z709⟩,Z1526,Z2278,Z3311⟩,⟨⟨Z951,Z4082,Z951,Z951⟩,Z1695,Z2413,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3632,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1025 u5 5),Z4104,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1751,(R Z2456 u64 64)⟩,⟨⟨(R u1 Z379 1),Z3873,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1213,(R u70 Z1950 70),Z2759⟩,⟨⟨Z579,(R Z3966 u114 114),Z579,Z579⟩,Z1427,Z2223,(R u122 Z3091 122)⟩,⟨⟨Z760,Z4035,Z760,Z760⟩,Z1561,Z2336,Z3352⟩⟩,⟨⟨⟨Z163,Z3708,Z163,Z163⟩,⟨(R u6 Z1067 6),Z4122,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1820,Z2487⟩,⟨⟨Z443,Z3906,Z443,Z443⟩,Z1354,(R u119 (R u71 Z2003 71) 119),(R Z2804 u114 114)⟩,⟨⟨(R Z627 u69 69),Z3984,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1485,Z2240,(R u122 Z3203 122)⟩,⟨⟨(R u65 Z830 65),Z4052,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1581,Z2365,Z3417⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3762,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1116 7),(R Z4140 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1851,Z2660⟩,⟨⟨Z500,Z3929,Z500,Z500⟩,Z1384,Z2051,(R u119 (R u115 Z2849 115) 119)⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1511,Z2262,Z3297⟩,⟨⟨(R Z897 u114 114),Z4069,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1636,Z2388,Z3491⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3826,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1178,Z4163,Z1178,Z1178⟩,Z1905,Z2692⟩,⟨⟨Z552,Z3950,Z552,Z552⟩,Z1406,(R u122 Z2157 122),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z721 71),Z4018,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1532,(R (R Z2299 u41 41) u61 61),Z3316⟩,⟨⟨Z976,Z4087,Z976,Z976⟩,Z1701,Z2418,Z3566⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
