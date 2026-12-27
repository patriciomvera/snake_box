import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1866953 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 139648178307096) (lf 17314136068) (lf 17314136068)) (lf 1499191) (lf 69825498701911) (lf 141304358969569)) (node (node (lf 12147957909) (lf 16913465468) (lf 12147957909) (lf 12147957909)) (lf 139100905971885) (lf 1062977070778040484) (lf 3244337)) (node (lf 12013838499) (lf 127008023109831) (lf 68726792478797) (lf 3539301)) (node (lf 129204361732267) (lf 1008921229322190992) (lf 137454121795762) (lf 15435874309))) (node (node (node (lf 1613957) (lf 125356405981236) (lf 1613957) (lf 1613957)) (lf 855785096552530086) (lf 106389051217826615441096736) (lf 3416479)) (node (lf 18143619768341) (lf 17248542905) (lf 1071984270166999238) (lf 3391803)) (node (lf 125905692565667) (lf 936859236700815496) (lf 1135037413930598572) (lf 3482023)) (node (lf 15906250925) (lf 120960373522580) (lf 140754200363192) (lf 12214255623))) (node (node (node (lf 368645) (lf 123158724870216) (lf 368645) (lf 368645)) (lf 12416639145) (lf 6913040483) (lf 3293455)) (node (lf 101715631349909) (lf 13624713411) (lf 128108608659657) (lf 3490121)) (node (lf 100617059377319) (lf 5436448837) (lf 1076488969238724782) (lf 3473789)) (node (lf 3288703017) (lf 122060220711062) (lf 141304224653501) (lf 11275477032))) (node (node (node (lf 401425) (lf 128657893703776) (lf 401425) (lf 401425)) (lf 4228358187) (lf 59930162274341) (lf 3277089)) (node (lf 14966595743) (lf 15369576645) (lf 131407546245323) (lf 3359067)) (node (lf 89464347826477860678582308) (lf 13893198023) (lf 958563) (lf 10200743941)) (node (lf 33538661834789) (lf 1810525) (lf 141304358985919) (lf 2031633)))) (node (node (node (node (lf 1335443) (lf 117659019165736) (lf 1335443) (lf 1335443)) (lf 34638307680295) (lf 123710025162911) (lf 17249050873)) (node (lf 47832447000599) (lf 8523341879) (lf 1892455) (lf 3424565)) (node (lf 15235080355) (lf 1646665) (lf 7315693613) (lf 3457383)) (node (lf 3288703019) (lf 1761491) (lf 1675407238955302964) (lf 2031749))) (node (node (node (lf 319495) (lf 138550545711156) (lf 319495) (lf 319495)) (lf 855784546461073558) (lf 106390194929469984315408416) (lf 3547567)) (node (lf 48930482233367) (lf 17248526521) (lf 1071983720075411622) (lf 3547567)) (node (lf 125906229502117) (lf 1663051) (lf 1957999) (lf 3424627)) (node (lf 8707709976289488486564) (lf 52232641470535) (lf 17114816747) (lf 15033171975))) (node (node (node (lf 1679517) (lf 16644636744) (lf 1679517) (lf 1679517)) (lf 136901614297257) (lf 15504023779) (lf 3227925)) (node (lf 828746454143238280) (lf 15235342531) (lf 128108608430249) (lf 3244363)) (node (lf 127005875298467) (lf 13758980293) (lf 7449976913) (lf 3383707)) (node (lf 797232803100295312) (lf 48934106505241) (lf 1153060609606779068) (lf 12215001142))) (node (node (node (lf 1450129) (lf 126459138850916) (lf 1450129) (lf 1450129)) (lf 417835) (lf 107598382910851810972958756) (lf 3260711)) (node (lf 1318945) (lf 56630687899719) (lf 9224444023324234498218) (lf 3375457)) (node (lf 128104447402149) (lf 16040714439) (lf 974931) (lf 12080021509)) (node (lf 93091568007182266614972436) (lf 68725987057741) (lf 1153061709118554302) (lf 17046839422)))) (node (node (node (node (lf 1089541) (lf 128654135607336) (lf 1089541) (lf 1089541)) (lf 65424633159703) (lf 140202699579551) (lf 3187075)) (node (lf 100615985504407) (lf 17114325167) (lf 108203214755541699262988326) (lf 3359031)) (node (lf 29140078370853) (lf 99135754491495030974873608) (lf 139104127639781) (lf 3391851)) (node (lf 4094009381) (lf 14430134419) (lf 7986798679) (lf 17046741118))) (node (node (node (lf 1368199) (lf 123157516910646) (lf 1368199) (lf 1368199)) (lf 31339772715033) (lf 141302345474257) (lf 3244301)) (node (lf 84628054252200188107210772) (lf 17248428193) (lf 7047274569) (lf 3162439)) (node (lf 8412526040113556504708) (lf 129206509461699) (lf 69826438324327) (lf 3252619)) (node (lf 11745452199) (lf 103367511432038939215151126) (lf 14020102025498824900700) (lf 2031623))) (node (node (node (lf 1302663) (lf 125358687682646) (lf 1302663) (lf 1302663)) (lf 16711622837) (lf 15772475619) (lf 3277079)) (node (lf 12684894365) (lf 1459208065542299652) (lf 136904835670185) (lf 3408215)) (node (lf 8486322024707295297670) (lf 14832771277) (lf 8657936433) (lf 3506559)) (node (lf 450611) (lf 6376104019) (lf 69826975227999) (lf 14362484822))) (node (node (node (lf 12013723795) (lf 139653278580836) (lf 12013723795) (lf 12013723795)) (lf 8389107765) (lf 128108474425541) (lf 3457321)) (node (lf 10805829785) (lf 118210990497987) (lf 9224444022773874507946) (lf 3490145)) (node (lf 128104447385737) (lf 53331750395977) (lf 679987) (lf 13422362629)) (node (lf 99517816152213) (lf 139103322218701) (lf 2105473) (lf 109961363914776)))) (node (node (node (node (lf 565253) (lf 100067638165556) (lf 565253) (lf 565253)) (lf 93696104730989123407757334) (lf 1144037465621381278) (lf 3252619)) (node (lf 6715326495144419672198) (lf 1144019320927797406) (lf 131407277777095) (lf 3506487)) (node (lf 10773348923201055662084) (lf 128106595147973) (lf 139104127639725) (lf 3375473)) (node (lf 12684992683) (lf 14832672917) (lf 17181909224) (lf 10200743943))) (node (node (node (lf 7379382255801213173892) (lf 16644489270) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12416639157) (lf 1153045214564941984) (lf 3162383)) (node (lf 88520954929301) (lf 1153025970829394080) (lf 7047258153) (lf 3375433)) (node (lf 1324114368224616454) (lf 5436448843) (lf 140203773485263) (lf 3375485)) (node (lf 16040452263) (lf 122609976533143) (lf 14020088509751603462204) (lf 17046757502))) (node (node (node (lf 927837191354318982) (lf 138552827412566) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711622825) (lf 15772442787) (lf 3473689)) (node (lf 14832607389) (lf 13758931139) (lf 13355938164705535475786) (lf 3539287)) (node (lf 57727649128487) (lf 15906611405) (lf 13577380159482921353264) (lf 1089543)) (node (lf 12282388643) (lf 761931) (lf 14093889002893308969022) (lf 15302008932))) (node (node (node (lf 10268876947) (lf 139653412798566) (lf 10268876947) (lf 10268876947)) (lf 12685058205) (lf 130307766132901) (lf 3309867)) (node (lf 15100813465) (lf 127008023060679) (lf 7315742797) (lf 3391845)) (node (lf 8560118009301034107016) (lf 12396644407632368042000) (lf 2056371) (lf 15033171973)) (node (lf 846777897163571348) (lf 1135030266232406172) (lf 8658067553) (lf 126454038577176))))) (node (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 34638441930775) (lf 8523604055) (lf 17249067257)) (node (node (lf 12147990677) (lf 17047683198) (lf 12147990677) (lf 12147990677)) (lf 139100905971869) (lf 1044961022799544484) (lf 3309873)) (node (lf 15235063971) (lf 7896134315035445444742) (lf 68726792478765) (lf 3359079)) (node (lf 129204227498147) (lf 1008921229187940496) (lf 8389566565) (lf 15436128358))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 855785096552530070) (lf 106390194929471084095537184) (lf 3449251)) (node (lf 13745439023113) (lf 17248542897) (lf 1071984270166999206) (lf 3440955)) (node (lf 125906229436579) (lf 1044945627757707400) (lf 1067481769849749676) (lf 3506545)) (node (lf 12684992677) (lf 14765555860) (lf 140754200363192) (lf 13422362631))) (node (node (node (lf 630789) (lf 125357748158536) (lf 630789) (lf 630789)) (lf 12416639129) (lf 7181475939) (lf 3326223)) (node (lf 101715094446217) (lf 15235326147) (lf 128108608659625) (lf 3539273)) (node (lf 127005338443943) (lf 6241787981) (lf 1144045712696787118) (lf 3506557)) (node (lf 1369121227708629008) (lf 999917328870719638) (lf 139104127525053) (lf 12080021521))) (node (node (node (lf 663569) (lf 16644833376) (lf 663569) (lf 663569)) (lf 516157) (lf 64328208785445) (lf 3309861)) (node (lf 12819095703) (lf 15369609413) (lf 131407546245291) (lf 3391835)) (node (lf 89464347826474012186542088) (lf 14966972619) (lf 958547) (lf 10201636888)) (node (lf 93089501971846011145191444) (lf 6510321741) (lf 140204578824415) (lf 2031761)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 34638307680279) (lf 140202833862863) (lf 17249050849)) (node (lf 1252030384833748998) (lf 12819292335) (lf 61029942616163) (lf 3473717)) (node (lf 12013887651) (lf 44535120453701) (lf 8389501005) (lf 3506535)) (node (lf 3288703013) (lf 1728707) (lf 8523800679) (lf 16912449541))) (node (node (node (lf 581639) (lf 139650057355316) (lf 581639) (lf 581639)) (lf 1515577) (lf 141302345490653) (lf 3383707)) (node (lf 48932092846103) (lf 17248526513) (lf 1908841) (lf 3178821)) (node (lf 6641602578041397330052) (lf 7181279307) (lf 7449960551) (lf 3473779)) (node (lf 11879702695) (lf 47834326425623) (lf 139654890217706) (lf 15301640199))) (node (node (node (lf 1679533) (lf 138551887888456) (lf 1679533) (lf 1679533)) (lf 136901614297241) (lf 15772459235) (lf 3277077)) (node (lf 828750302635278472) (lf 8338874188302428700867) (lf 136904835899593) (lf 3178833)) (node (lf 127005875364007) (lf 14832738507) (lf 7449976881) (lf 3408255)) (node (lf 1466419) (lf 53332287234073) (lf 1139548160517701820) (lf 13422362641))) (node (node (node (lf 1712273) (lf 128658162139236) (lf 1712273) (lf 1712273)) (lf 1414164371881738282) (lf 107598678058756990325784612) (lf 3375401)) (node (lf 158331889188880) (lf 1468220762355195910) (lf 8781713157805590528170) (lf 3408225)) (node (lf 128104984289447) (lf 16040845519) (lf 974899) (lf 12080685108)) (node (lf 93091568025196665124454420) (lf 15101305037) (lf 1153061709118423230) (lf 92369177608216)))) (node (node (node (node (lf 73733) (lf 16644374568) (lf 73733) (lf 73733)) (lf 93696104730989123407855654) (lf 1144037465621446862) (lf 3195139)) (node (lf 118209782161559) (lf 17114325151) (lf 108203214782563847118569510) (lf 3408183)) (node (lf 55528357437477) (lf 99135754527523827993837576) (lf 130307900350669) (lf 3441003)) (node (lf 7315234853) (lf 14832787653) (lf 7986798647) (lf 139271))) (node (node (node (lf 1630343) (lf 125356540198966) (lf 1630343) (lf 1630343)) (lf 31339638497305) (lf 141302345474209) (lf 3260685)) (node (lf 84628054252196339615170568) (lf 855787295642878112) (lf 7047274537) (lf 3211591)) (node (lf 1368103) (lf 113263389532354) (lf 140203773485287) (lf 3449251)) (node (lf 12819226795) (lf 103367511405016791359471638) (lf 14020102025498824900668) (lf 2031751))) (node (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 101716973658265) (lf 15504007363) (lf 3375385)) (node (lf 14832378013) (lf 1459221259950268420) (lf 1049465172316979368) (lf 3424599)) (node (lf 1384489) (lf 15906513101) (lf 13577380159482921549904) (lf 3539327)) (node (lf 12282405043) (lf 6376104011) (lf 69826975227967) (lf 15033171985))) (node (node (node (lf 1220629) (lf 128658296356966) (lf 1220629) (lf 1220629)) (lf 8389107757) (lf 128108474425509) (lf 3506473)) (node (lf 15100813471) (lf 127007083520195) (lf 1941613) (lf 3514795)) (node (lf 6789194545579406164104) (lf 5436448841) (lf 13651122103079349665842) (lf 13422862408)) (node (lf 101716973625493) (lf 139103322218653) (lf 8658083965) (lf 117657945423896)))) (node (node (node (node (lf 1122437) (lf 109963242962996) (lf 1122437) (lf 1122437)) (lf 93696104730988573316399126) (lf 1843297) (lf 3285391)) (node (lf 7895918115861830975622) (lf 12819341489) (lf 131407277777063) (lf 3522871)) (node (lf 99517145063587) (lf 128107132035271) (lf 139104127590605) (lf 3408241)) (node (lf 15906218155) (lf 14765670596) (lf 140754200363192) (lf 11274616839))) (node (node (node (lf 7379454313395251101828) (lf 138550679928886) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101717107974313) (lf 1153045214564843680) (lf 3211535)) (node (lf 101715094462613) (lf 1153025970560958624) (lf 57731139051561) (lf 3408201)) (node (lf 1324114369164140550) (lf 5167996997) (lf 140203773485231) (lf 3391869)) (node (lf 16040583343) (lf 122060220809414) (lf 141304224768237) (lf 10200743953))) (node (node (node (lf 1187857) (lf 139652339056726) (lf 1187857) (lf 1187857)) (lf 16711622809) (lf 8634112179769926238370) (lf 3490073)) (node (lf 990895282853224596) (lf 15369543875) (lf 13355938164705535475754) (lf 3178841)) (node (lf 31339370061861) (lf 14027448519) (lf 13577380159482652917808) (lf 139269)) (node (lf 12282388627) (lf 6376022091) (lf 14093889002893308837950) (lf 15435874321))) (node (node (node (lf 99516339626131) (lf 16644915306) (lf 99516339626131) (lf 99516339626131)) (lf 16980091061) (lf 128108474179749) (lf 3522861)) (node (lf 8264866511433774596240) (lf 118211393151171) (lf 7315742765) (lf 3424613)) (node (lf 1400875) (lf 123709085573321) (lf 1859795) (lf 15033475168)) (node (lf 828761849185206420) (lf 1826911) (lf 141304359002361) (lf 128653061865496))))) (node (node (node (node (node (lf 1335431) (lf 100066832859176) (lf 1335431) (lf 1335431)) (lf 31339772698647) (lf 123710025162959) (lf 17249067233)) (node (node (lf 6641530511650192507012) (lf 139654889193596) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1135011022027194524) (lf 1062975421309026468) (lf 3375413)) (node (lf 11476983971) (lf 8486430125394151096454) (lf 8389501029) (lf 3408231)) (node (lf 95669055742114) (lf 1728595) (lf 8389566517) (lf 15704342533))) (node (node (node (lf 73735) (lf 128654940913716) (lf 73735) (lf 73735)) (lf 828762948696850582) (lf 106390194929471084095471648) (lf 3482023)) (node (lf 48929945346069) (lf 17248542881) (lf 1044962122311188646) (lf 3522875)) (node (lf 99517413531813) (lf 1044949476249747592) (lf 1135037413930401964) (lf 3359091)) (node (lf 15906218149) (lf 1761367) (lf 17114833147) (lf 14362001415))) (node (node (node (lf 1207006484530069508) (lf 126457259802696) (lf 1207006484530069508) (lf 1207006484530069508)) (lf 16711622839) (lf 7181492323) (lf 3178773)) (node (lf 720660063086346376) (lf 13624729795) (lf 136904835915977) (lf 3162443)) (node (lf 127005875314855) (lf 6241755205) (lf 1144045712428351662) (lf 3539325)) (node (lf 11879702701) (lf 53332287348809) (lf 1153060609606910172) (lf 12080783412))) (node (node (node (lf 1187977) (lf 138553498501216) (lf 1187977) (lf 1187977)) (lf 499755) (lf 107598678076773038304280644) (lf 3211559)) (node (lf 14966579351) (lf 8412634141899923931268) (lf 138004616011947) (lf 3490139)) (node (lf 89464347826477860678582280) (lf 16040714443) (lf 958515) (lf 11274616837)) (node (lf 93091568025198314593337380) (lf 8389402717) (lf 140203773386943) (lf 16912449553)))) (node (node (node (node (lf 1597603) (lf 125355600674856) (lf 1597603) (lf 1597603)) (lf 30239992635415) (lf 140202833862815) (lf 17249018081)) (node (lf 10256777044238889312262) (lf 12819292319) (lf 108203214782563847118798918) (lf 3506485)) (node (lf 8338730055520019054755) (lf 48933703852101) (lf 8389500973) (lf 3539303)) (node (lf 4094042157) (lf 1728659) (lf 8523800663) (lf 16912523388))) (node (node (node (lf 1122439) (lf 109963377180726) (lf 1122439) (lf 1122439)) (lf 31339772813353) (lf 123710025212065) (lf 3178765)) (node (lf 48930482233365) (lf 17248526497) (lf 7047274597) (lf 3227973)) (node (lf 8412490009117514285188) (lf 181426532745291) (lf 8523735147) (lf 3506547)) (node (lf 12819243183) (lf 103367511432038939215151174) (lf 2072701) (lf 15435874311))) (node (node (node (lf 918828892453732484) (lf 139651399532616) (lf 918828892453732484) (lf 918828892453732484)) (lf 12416622761) (lf 15369789635) (lf 3162391)) (node (lf 828750302635262088) (lf 1613893) (lf 136904835899561) (lf 3342673)) (node (lf 6715398561535624495238) (lf 15906480331) (lf 7449944113) (lf 3441023)) (node (lf 3691421747) (lf 1549287205854838808) (lf 1153060608667254972) (lf 13422960712))) (node (node (node (lf 10134659219) (lf 16644866148) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 107598678076773038304034852) (lf 3408169)) (node (lf 158336117121040) (lf 1468229558448218118) (lf 9224444023324234301610) (lf 3440993)) (node (lf 128104447402121) (lf 8781650092566125297862) (lf 811091) (lf 12214255621)) (node (lf 93091568025198314593222676) (lf 16980386013) (lf 1153061708313116862) (lf 98966247473176)))) (node (node (node (node (lf 172037) (lf 138549740404776) (lf 172037) (lf 172037)) (lf 93696104730989123407855638) (lf 1008928926440472734) (lf 3219847)) (node (lf 118209782145171) (lf 140200551833775) (lf 108203214782563297027211302) (lf 3424567)) (node (lf 55528894308389) (lf 99135754527527676485877768) (lf 130307900350637) (lf 3457387)) (node (lf 90673421238059478307651620) (lf 14832787605) (lf 7986667575) (lf 1187847))) (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 1405154423445291032) (lf 1153045214564942032) (lf 3293453)) (node (lf 84628054252200188107210760) (lf 1153025970829459632) (lf 57731273269289) (lf 3227975)) (node (lf 56628540153895) (lf 128656686547147) (lf 131407411994831) (lf 3187075)) (node (lf 16040452267) (lf 103367511432038939215052822) (lf 14020102025498824769596) (lf 16912449543))) (node (node (node (lf 1695903) (lf 128657222615126) (lf 1695903) (lf 1695903)) (lf 136901614280873) (lf 15504007331) (lf 3408153)) (node (lf 12684861589) (lf 13490495683) (lf 1925227) (lf 3473751)) (node (lf 26940786663461) (lf 14832738501) (lf 13577380159482921549872) (lf 57349)) (node (lf 12148170915) (lf 778333) (lf 69826438225983) (lf 15033573472))) (node (node (node (lf 151734215417860) (lf 16644882534) (lf 151734215417860) (lf 151734215417860)) (lf 68723570810925) (lf 130307497681093) (lf 3522857)) (node (lf 10805813401) (lf 118211393167559) (lf 7315742821) (lf 3195235)) (node (lf 8560118005452542083208) (lf 6510223437) (lf 2056419) (lf 14362001413)) (node (lf 103915996881045) (lf 16980353229) (lf 70927023841377) (lf 123155503644696)))) (node (node (node (node (lf 1220741) (lf 117659824472116) (lf 1220741) (lf 1220741)) (lf 101717107859607) (lf 53332690051153) (lf 3326211)) (node (lf 7896026205551422750854) (lf 17248542909) (lf 128108608413863) (lf 3178809)) (node (lf 125905424130211) (lf 128107132035269) (lf 139104127590573) (lf 3441009)) (node (lf 11879686309) (lf 14765670548) (lf 17181909176) (lf 12080021511))) (node (node (node (lf 368657) (lf 139650191573046) (lf 368657) (lf 368657)) (lf 101717107974297) (lf 1153045214430625952) (lf 3244303)) (node (lf 101715631349911) (lf 1153024871049330848) (lf 7047028777) (lf 3424585)) (node (lf 100616656707747) (lf 6241755211) (lf 140203773452495) (lf 3416479)) (node (lf 8781505959783715651750) (lf 122060220809366) (lf 141304224768221) (lf 10201735192))) (node (node (node (lf 139273) (lf 125359358771296) (lf 139273) (lf 139273)) (lf 136901614182553) (lf 1876069) (lf 3522841)) (node (lf 10805829783) (lf 13758963909) (lf 13355938164705535279146) (lf 3227993)) (node (lf 57727649128485) (lf 14966989007) (lf 13577380158383141290032) (lf 1187845)) (node (lf 819754100241744018) (lf 778315) (lf 14093884494345342271550) (lf 15436226662))) (node (node (node (lf 12147925139) (lf 138554169589866) (lf 12147925139) (lf 12147925139)) (lf 16980091053) (lf 130307497435301) (lf 3178801)) (node (lf 11208532131) (lf 127007486173379) (lf 68726792478821) (lf 3457381)) (node (lf 7181017131) (lf 123709085556937) (lf 1859763) (lf 15301640197)) (node (lf 846776247694688404) (lf 6510338135) (lf 141304359002337) (lf 16644243480))))) (node (node (node (node (node (lf 1597575) (lf 109962437656616) (lf 1597575) (lf 1597575)) (lf 65424767508503) (lf 140202833862871) (lf 141304224751841)) (node (lf 1237015) (lf 1564735) (lf 1062977070777794724) (lf 3391797)) (node (lf 12013854883) (lf 8486466157489704943750) (lf 7315693645) (lf 3424615)) (node (lf 1417261) (lf 712787) (lf 7852564533) (lf 2031621))) (node (node (node (lf 188423) (lf 16644472884) (lf 188423) (lf 188423)) (lf 855785096552431766) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 31338296188951) (lf 12685090977) (lf 1071984270166769830) (lf 3350935)) (node (lf 125906229469349) (lf 1044949476249731208) (lf 1135037413527748780) (lf 3391859)) (node (lf 15906349229) (lf 48934106488855) (lf 16980599019) (lf 14362402902))) (node (node (node (lf 1417373) (lf 128656283091016) (lf 1417373) (lf 1417373)) (lf 101717107875993) (lf 1594332549051351139) (lf 3195157)) (node (lf 828750302635278484) (lf 14161600707) (lf 136904835915945) (lf 3195211)) (node (lf 100617059360931) (lf 7315628109) (lf 8657952877) (lf 3359103)) (node (lf 11879686313) (lf 53332287348761) (lf 1153060609606910140) (lf 12214255633))) (node (node (node (lf 1319057) (lf 139653010145376) (lf 1319057) (lf 1319057)) (lf 516139) (lf 107598678076773038304280612) (lf 3227943)) (node (lf 14966841503) (lf 1630279) (lf 9224444023324234498250) (lf 3318163)) (node (lf 89464347826477860678565896) (lf 14966972615) (lf 974947) (lf 11275378728)) (node (lf 93091568025198314593337364) (lf 8389369933) (lf 1153061709118554334) (lf 17046683665)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 34638307581975) (lf 140202699579599) (lf 3162371)) (node (lf 1252047979033059334) (lf 17114325175) (lf 108203214782563847118798886) (lf 3522869)) (node (lf 1351717) (lf 99135164195684672269221896) (lf 68726792429613) (lf 3359083)) (node (lf 7315267629) (lf 14430134467) (lf 8523800631) (lf 17046683653))) (node (node (node (lf 1237127) (lf 117659958689846) (lf 1237127) (lf 1237127)) (lf 31339772813337) (lf 123710025113761) (lf 3195149)) (node (lf 84628054144109948558278664) (lf 12416589985) (lf 57731273498665) (lf 3342661)) (node (lf 8412526037914533249156) (lf 113813212455107) (lf 8523735143) (lf 3342709)) (node (lf 16040468655) (lf 103366625961301253300994070) (lf 68727329366109) (lf 15704342535))) (node (node (node (lf 18119524358) (lf 123159664394326) (lf 18119524358) (lf 18119524358)) (lf 12416622745) (lf 15369789603) (lf 3227927)) (node (lf 10805813397) (lf 55530505183301) (lf 128108474212521) (lf 3359063)) (node (lf 8486285992611741450374) (lf 14027432133) (lf 8657952817) (lf 3473791)) (node (lf 434227) (lf 1549291054346862616) (lf 2089087) (lf 14362001425))) (node (node (node (lf 12013707411) (lf 138553766936676) (lf 12013707411) (lf 12013707411)) (lf 4094074925) (lf 130307766132963) (lf 3424553)) (node (lf 10805829789) (lf 1468229559387742214) (lf 9224435015574619766954) (lf 3473761)) (node (lf 128104984289445) (lf 1712209) (lf 811059) (lf 12214902838)) (node (lf 103915996995733) (lf 15101304989) (lf 1148555359906676926) (lf 100065759117336)))) (node (node (node (node (lf 303109) (lf 139649252048936) (lf 303109) (lf 303109)) (lf 93696104703966975552176150) (lf 1144037465621446814) (lf 3227907)) (node (lf 118209782210711) (lf 140200551833759) (lf 128108608643271) (lf 3473719)) (node (lf 55528894341157) (lf 99135754527527676485861384) (lf 139104127639757) (lf 3285391)) (node (lf 11611234469) (lf 14161584277) (lf 141303956185273) (lf 1105937))) (node (node (node (lf 6198790635083801870468) (lf 128655075131446) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1405154423445192728) (lf 1013431976714698912) (lf 3326221)) (node (lf 84628054252200188107194376) (lf 1153025970829459616) (lf 7047258185) (lf 3342663)) (node (lf 1324087979945549830) (lf 1679437) (lf 131407411994799) (lf 3219847)) (node (lf 12819226791) (lf 103367511432038389123694614) (lf 14020102025498287898684) (lf 17046683655))) (node (node (node (lf 1695919) (lf 16644751446) (lf 1695919) (lf 1695919)) (lf 136901614280857) (lf 15772442819) (lf 3424537)) (node (lf 14832345237) (lf 125907571876035) (lf 61030076801099) (lf 3490135)) (node (lf 26940786663433) (lf 15906480325) (lf 13577299093589848621104) (lf 1105925)) (node (lf 12148170899) (lf 6241804363) (lf 14093889002893308969054) (lf 15301640209))) (node (node (node (lf 151736094466052) (lf 138553901154406) (lf 151736094466052) (lf 151736094466052)) (lf 12685058221) (lf 130307766132933) (lf 3195179)) (node (lf 15100813469) (lf 127007486189767) (lf 8389501035) (lf 3375461)) (node (lf 8560118009301034123400) (lf 6510223433) (lf 2056403) (lf 14362386518)) (node (lf 846777897163571364) (lf 16980353181) (lf 8658083937) (lf 125354526933016)))) (node (node (node (node (lf 1351813) (lf 123157382692916) (lf 1351813) (lf 1351813)) (lf 105015642742935) (lf 106390194929471084095537232) (lf 3350935)) (node (lf 1253401) (lf 12819308705) (lf 131407143297191) (lf 3359035)) (node (lf 99517413499043) (lf 128106595131529) (lf 1135037413930598604) (lf 3457393)) (node (lf 12685025453) (lf 14094467220) (lf 16712007864) (lf 12080701492))) (node (node (node (lf 630801) (lf 117661166649416) (lf 630801) (lf 630801)) (lf 136901614297269) (lf 1859683) (lf 3260687)) (node (lf 88520954912905) (lf 13356277955) (lf 136904835916005) (lf 3457353)) (node (lf 127004935774371) (lf 7315497035) (lf 140203773452463) (lf 3441021)) (node (lf 1450033) (lf 118211594469526) (lf 139105067049149) (lf 11274616849))) (node (node (node (lf 270353) (lf 126458870415456) (lf 270353) (lf 270353)) (lf 9150418326558640242840) (lf 59930162520101) (lf 3178785)) (node (lf 12819112095) (lf 125907840344261) (lf 138004750246123) (lf 3277145)) (node (lf 89462576903014139050622984) (lf 16040730831) (lf 974965) (lf 1089553)) (node (lf 1482805) (lf 1558297154291384394) (lf 141304358985951) (lf 15704342545))) (node (node (node (lf 10537345173) (lf 139653681234026) (lf 10537345173) (lf 10537345173)) (lf 16980091037) (lf 1062977070778040516) (lf 3211569)) (node (lf 11476967587) (lf 127008023044291) (lf 59930565189677) (lf 3506533)) (node (lf 163834346438699) (lf 941365585509941392) (lf 1728691) (lf 15301910628)) (node (lf 846777897163456660) (lf 8523620447) (lf 17249067261) (lf 138548666662936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1292443c11b03f5 0x24c1df4889828a 0xe3c1c8800e9117 0x223e311873e911b) (w 0x18ea448c63b009d 0x224e02786130e6e 0xeea44ac5910919 0xa242ec489785f2)) (q (w 0x145c02648998b1e 0x1d2434845198a32 0x183c39a862c9137 0x244ec001008a) (w 0x123a307c6110c1e 0x1854317489f8a56 0x4aa450c0450c5f 0x228e242847f099a))) (q (q (w 0x184e30a86130001 0x852452c1350425 0x189437e48a78112 0x22ae03981e89153) (w 0x1c22449c8930001 0x22be34b88ad8e42 0x1602458c213091e 0xd342e248b3889e)) (q (w 0x1c0c3a4866a916b 0x22e6295885e916f 0x1c3a45dc1bb00b1 0x22fe39c88bd8e92) (w 0x230622184f509b5 0x1aaa45dc3691175 0xef2362c6c50e6a 0xd2c45a48c38712)))) (q (q (q (w 0x2316300859c916b 0x1c0a463c44108cd 0x9c40f248c98e92 0x15ec1df48cb839e) (w 0x233617c84c5094a 0x17e415e827b0f15 0x8fc11248cf8be2 0x9ec15e48d183a6)) (q (w 0xf943c7878b0c06 0x234e128841f0bb6 0xfec46148cf919e 0x9441bb88cf11ab) (w 0x1bb40f1876901da 0x188431187470d0e 0x1ae435d86bd0c56 0x197c35a82ef0626))) (q (q (w 0x18e431e86110c32 0x1d544668771009e 0x6400b80150026 0x9a413380e90eb6) (w 0x1dd43c081bf04ca 0x235e1c483be919f 0x84409a88cf0f0d 0x2a405380870112)) (q (w 0x13a467c1590266 0x236e30c88d98c7a 0xe9446ec08f0c9e 0x199a46fc75b0eaa) (w 0x4ee09d88db91b6 0x1e1a470c75b0eaa 0x238e0f1876911a2 0x239600b80150d0a))))) (q (q (q (q (w 0x181c1d683fd0ef1 0x132c191859905ce 0xc4a473c38705c2 0x239c474c77105d2) (w 0x1df43c586210d76 0x78c2c385850d0e 0x15cc3c388d10ed2 0x185433b817f088a)) (q (w 0x1b3c392804f0c76 0x23842c888e50c56 0x1db446f8775070e 0x4c3aa8159119e) (w 0x1d6c00c8017002a 0x2a405380870082 0x440a980370266 0x9a404f87570eba))) (q (q (w 0x23343c3404184ca 0x185639886b482b3 0x13c177863b8c7a 0x5643b88313119f) (w 0x59c33986270d82 0x6400b80130eaa 0x5663ba87810eb6 0x237e2ec85f10b31)) (q (w 0x238646684bd0ee1 0x2243ba81590f0e 0x4cc05480a7010e 0x1ccc3a648e78f02) (w 0x4ea476c6d311d7 0x1043ad875511ce 0x188434388e28277 0x5400981670cda)))) (q (q (q (w 0x9a40538087002e 0x4d4259876d04ca 0x10609980410276 0x4ee28885a70b8d) (w 0xc4c132c6270d81 0x189e25f859884d3 0x17c415e48e38efa 0x238a469c25111a6)) (q (w 0x7a43c585870c12 0xddc469876904e2 0x9ac13680ed11aa 0x1a7c3a386870dda) (w 0x1af431586210c46 0xbbc18986b90d76 0x184430c865f0d6a 0x1d5402786390c7a))) (q (q (w 0x6400b80150026 0x1dd43c080e90eb6 0x1e1c4668771037e 0x83c09a878102b2) (w 0x29c043820d0422 0x1dd402081330152 0x566170832681db 0xaf232fc2f911ad)) (q (w 0x9c43c582450c12 0x1ad60df80e904da 0x234e1438245044d 0x238e3ad8755009d) (w 0x1824473c2450b39 0x7a42c2878b11df 0x23c60e78017002a 0x193c30c863d11c5)))))) (q (q (q (q (q (w 0x1d540768619811e 0x18f62ff85c481db 0x89c146828b00b1 0x193e3ae8757048a) (w 0x9ac471c62b0d3d 0x1da40e786b511ca 0x4cc3b688d311a2 0x171c28e81c88d6b)) (q (w 0x89402b82bd0af2 0x1df4122864f0c12 0x9b413885870f16 0x540e781e303d2) (w 0x23443b4875d002e 0x78c2b281ec91a7 0x188434388d283c7 0x1e1c35a81670cda))) (q (q (w 0x4c07680890eda 0x29c0748087002e 0x3b602081530266 0x21c09a88e10f01) (w 0x166a0f6c1330f0e 0x238630486b5848a 0x1d543ba81ed11b9 0x199a0f6c0ed0eb6)) (q (w 0x76400746678e62 0x23763ab801103b6 0x1e2a472c6010b31 0x166c135860904e2) (w 0x73c1228227050e 0x18ac34f88d10ed2 0x4cc07488d30d0a 0x7b4044876d0f0e)))) (q (q (q (w 0x54c02080ed0956 0x11aa020c0a7010e 0xf942da40ed8882 0x1a7e399871c83db) (w 0x1a2a469c7490e8d 0x9542cf48f39152 0x23de46986b891eb 0xefa47cc2590b3d)) (q (w 0xc4c1c288fb85ce 0x188439286bb0ae6 0x11ac37b86f90c56 0x23f600c80170026) (w 0x95447fc6070b39 0x161c2c187690f16 0x18242ce490191fa 0x160c482c78b1207))) (q (q (w 0x1aec31086f908d6 0x4c1bb831704b2 0x1de2483c019002e 0x1e0422089071202) (w 0x133426387710efa 0x8443c388f909a2 0x1d940548087041a 0x4da108c7750082)) (q (w 0x23c328861b0cd2 0x23e02087550422 0x23e2108c27d0099 0x1d943c3861b8956) (w 0x1a3a047c08f0082 0x236c09b46698c52 0x1dc2347c75b0eaa 0x224347475b8626))))) (q (q (q (q (w 0xef2020c041011e 0x1a3e1c4808f880e 0x236e0e982390445 0x176a480c3fb0779) (w 0x110447e490987fe 0x134426687710efa 0x7a43b488f50c36 0x84c348862b0d0a)) (q (w 0x1c1247ec017002a 0x1be4247890b8c42 0x23f60e888fc921b 0x84c487c89b0d09) (w 0x5c00a81cd03d2 0x244e26388f49223 0x24443b488fd0f02 0x124417388d691fb))) (q (q (w 0x1a4438182130ade 0x4c0b1866b0c56 0x166a48ac4b3002e 0x2466301891784a2) (w 0x5c00981630956 0x24760e882129237 0x19ac48fc62b0d22 0x246e48887691236)) (q (w 0x12ac2a6c54d11bd 0x19ac3a6815f02c6 0x1a4434a862b0c46 0x167a46fc0170026) (w 0x248e3be8921897e 0x19b431086f908d6 0x6400b801302c6 0x249e255859e924b)))) (q (q (q (w 0x84c2b78251124a 0x1e0448d878f11be 0x1da447e8765122a 0x131c47c48df9222) (w 0x2494255859a91fb 0x12ac2cc491184a2 0x18843368163122b 0x246e3b481e90d0e)) (q (w 0x23f43b286031222 0x163c2c9878f0f02 0x4c46f85670ad6 0xc1246fc017002a) (w 0xe3c1ad85990636 0x101c21d83bd0782 0x237c30c49118c02 0x2a405380870eaa))) (q (q (w 0x237e3ba87870082 0x1df418b854908d1 0x167c26884cd0ee2 0x4c30d848f04b2) (w 0x1bdc35c8019002e 0x189438486910c56 0x58a2a4c2130d2e 0x15243b2861b8966)) (q (w 0x84c348862b0cd6 0x1d5430c80170026 0x1e1c02080a9014e 0x237c2b285610abe) (w 0x1c2630685988a93 0x12ac492c6030b31 0x1d9400b801302c6 0x15343c7492991fa))))))) (q (q (q (q (q (q (w 0x57c0b184ab1252 0x18ac311866b0e9a 0x5c00986910d2a 0x153647e87650abe) (w 0x24a622484bf0941 0x223402c8301077d 0x236c0a58149051a 0x1d743ab801111a2)) (q (w 0x1da42c38922911b 0x84c3b68245111a 0x15942a487810a9a 0x21c3c388df0abe) (w 0x15263ba8041014e 0x241a2a6c73d0e75 0x13343b8877d0882 0x9642cd84ab09a2))) (q (q (w 0x2236128859c8e77 0x19b430d48df8c06 0x1da40f486870c42 0x1de439d876511be) (w 0x5400989110c06 0x12240748757002e 0x1cee144878e8c37 0x9642cd461b8c36)) (q (w 0x180c488c4c7120f 0x1d9446f891a9247 0x5400986031246 0x186c3c0873b002e) (w 0x2a405380870416 0xbc43ad420b8082 0x167c1df84ab05ce 0x7a434386210d76)))) (q (q (q (w 0x1da40e5857f11ba 0x1db412288db0446 0x5400987870416 0x29c0438019002e) (w 0x152414387750152 0x186e28e804c8417 0x17242e383f507ee 0x1d7400885a50bfe)) (q (w 0xfd416c839a8eb7 0x13426584bf060a 0x9f42078599077e 0x1d6c461838904fe) (w 0x161c2c2877d0f16 0x44301888d0ed2 0x24123adc75d0eae 0x91446d87690b0a))) (q (q (w 0x1d6c3c782890eda 0x1524143820b0f0e 0x19c2105c775010e 0x8fc11145498c4a) (w 0x100c2ed475b83a6 0x2416171804c91bb 0x1d9248dc23f0b39 0x57c3b2492b82c6)) (q (w 0x9ec11c82b682bf 0x24be30688e6925b 0x1e1a498c60d0b39 0x722499c76d125e) (w 0x166c13e81ab02d6 0x1d7430482b70576 0x24de2f881ec926b 0x166c0df816b02bd))))) (q (q (q (q (w 0x19b439f89370576 0x1a1c34486210c46 0x1e2c2c2827103d2 0x89c3b481cb126a) (w 0x1e1c122875b0446 0x1db400b80150026 0xcbc165415f8ef2 0x141425688c682d7)) (q (w 0x51409387810efa 0x249c0b14935802e 0x23440fb89350eca 0x4c465876903a6) (w 0xe2c1654935802e 0x3c22982d9065e 0x1f4041814f009a 0x7dc09181270252))) (q (q (w 0xb9c0e988d103f2 0x160c1d687690efa 0xa7449a85630b0a 0xa2c14680590022) (w 0x10042c6875d0eae 0x1674122828f0f1e 0x19ac34286f70da6 0x1d1c3a6862b0c46)) (q (w 0x23bc3c585f50bb6 0x16342008787048a 0x57c143828f0f1e 0x1db407489330ef2) (w 0x2a4020820b0112 0xef2020c087014e 0x23542ed40a98aee 0x82e347877882bf)))) (q (q (q (w 0x1e0246ac4d111e9 0x1d1c0af4933826a 0x4d43b2415f8c56 0x4cc466878109a2) (w 0x1dc41e5820a919b 0x1dc2105c599119a 0x23342cc49358796 0x24ee29884949273)) (q (w 0x247249ec2e10905 0x24fe3a686230d2a 0x1de44a0c60d0f0d 0x24fc2ed49438796) (w 0xe242f883bd07f6 0x1e3c3018786928b 0x21c0558945128f 0x2dc0af8652928b))) (q (q (w 0x1d420afc0150026 0xb9c2ed877104d2 0xefc1fd84ab09a2 0x4c1c488c311ea) (w 0x1d943b487870032 0x17c40af8231045e 0x196e379865a82bf 0x21c4a2815f128d)) (q (w 0x163c4a3415f8082 0x1d9446688f8928b 0x235c17c8781026a 0x250c3b887871293) (w 0x1de448489469287 0x194c31587471282 0x57c1028943016e 0x5400985f1128a)))))) (q (q (q (q (q (w 0x19aa0afc041010e 0x7340b182131136 0x96425587690eca 0x4c2ce859904a2) (w 0x57c0558787002e 0x2dc48f86528157 0x1be248fc0150026 0x16743c346f98e7a)) (q (w 0x104055891f0456 0xbe449a40ab82be 0xe2434783bf0ef2 0x7a444687688d1f) (w 0x2dc32a86210d0e 0x1e043c3878f0d1e 0x15ac2c982070b1e 0x5c00a80130abe))) (q (q (w 0x151c236468f810e 0x1d1c37e85db0bba 0x1a14345862b0c4a 0x12fc3be858703d2) (w 0x1da43b281350f02 0x166412882590956 0x5446183fb0b3a 0x247e3c38019002e)) (q (w 0x247c3c7820b0f0d 0x12ac1bb83168417 0xf0249ac0190026 0xc4c3bc82e7080e) (w 0x1dc42cc84ab126a 0x1e1c00c80131272 0x189435f891f0f1e 0x83410580b70cb2)))) (q (q (q (w 0x57c34780ab040a 0x10404380150026 0x57e301873a8157 0x1e1a102c73d0d0d) (w 0x1344495415f82be 0x82e00b80130956 0x964495420d8b32 0x1c24347c59d0956)) (q (w 0x8343b883cb0ef2 0x78a106c0170026 0x19b4310868704c6 0x544468769041a) (w 0x9642ce420d802e 0x19c434785988e77 0x83405b86590c4a 0x1e1c00b80150026))) (q (q (w 0x2ac101820f02be 0x2ae3ba80410eda 0x1d5405582010c31 0x57e0db80588157) (w 0x2dc0f182050ca9 0x83600b80150026 0x175c30cc8d30dd1 0x19c617c84a08cb3)) (q (w 0x103c347c53d0bcd 0x24ae37c866c923f 0xf1c3c3892f0ef1 0x237249cc0890eda) (w 0x16342ed48dd8b1a 0x1de43c789418802 0x239c2f8860d0c06 0x2dc329862b0e8e))))) (q (q (q (q (w 0x11b24a1c013002a 0x132c3be85830a0a 0xddc3b8859f0956 0x18ac37486f7084e) (w 0x1e2c20085db0e8e 0x17c430686090ef2 0x250c1158019002e 0x23a43c049478b1a)) (q (w 0x64009891109a2 0x158423648e98956 0x23a42cd446988d2 0x246c3b482330eca) (w 0x1242236c22b0d72 0x1df417488e98882 0x134426687810ee2 0x252e2558133028a))) (q (q (w 0x14bc4a6c4410919 0x1dc43be82e9129f 0x12ac26884cd0f02 0x1d942c6859b1222) (w 0x1c0c48d87690466 0x8ac4a3846d0c56 0x2243b689391286 0x1c2a4a3c0410156)) (q (w 0x9a64a582e904d2 0x252e4a585910f01 0x8cc2cd8765098e 0x89c31587690e06) (w 0x180c147846d0eb6 0x250c11589470f1e 0x1db40208939010e 0x1a224a1c0ab0112)))) (q (q (q (w 0x7ac49b8947911e 0x1de43c5858504e2 0x5c00a860d0c12 0x514381894a926f) (w 0x8cc23687650c56 0x24dc131859b041a 0x91411182270396 0x250c143875b0ed2)) (q (w 0x24e4044876d010e 0x236a020c0410156 0xb8423f40ab851e 0x6400b80ec841b) (w 0x106020878681db 0x19ba236c8d30ded 0x4cc105466f8e66 0x193e122864f0b3e))) (q (q (w 0x12cc2cf82590ec9 0x1db44a484930416 0x188c33587070c9e 0x175c3a3874d0c56) (w 0x19d2327c58b0a5e 0x9ec2e446298c52 0x24de49580ec8ceb 0x107a49cc23f0b3d)) (q (w 0x193c3c0494387ca 0xd9c17383fb05f2 0x193e4618389077e 0x24d24a4c2bf0609) (w 0x19ac0b149358d76 0x1d1c0b4862b0eca 0xa7409985db03ee 0x236c46881d3050e)))))))) (q (q (q (q (q (q (q (w 0x9142f880170026 0x252e25586030f1e 0x254638187490d71 0x1dc43c0859104d1) (w 0x6400988d5098e 0x11b42eb42698956 0x254e29780ed08db 0x187e027861f0c85)) (q (w 0x1df2321c2e90919 0x24dc3be495581da 0x3a406549378f02 0x1764312874e92af) (w 0x3b44acc52f0dfa 0x1334263877d0f02 0xec064495b8956 0x20426684cb12bb))) (q (q (w 0x1d5c00885830efa 0x95c2cf80870eba 0x240a4afc0410ec2 0x1d844af878b04ae) (w 0x25543c0495f8082 0x131449b820a92ab 0x1bda105c4ab0996 0x243407649379192)) (q (w 0x1e0410784410a5e 0x1334263895b0efa 0x193c4ae490d8956 0x1d743ab80110102) (w 0x180c3c785f1010e 0x1043b082570b3a 0x17c42cf8945121a 0x1674301878f12be)))) (q (q (q (w 0x193e020876104ae 0x32c105816d0075 0x1d6c46882a50266 0x444af864f0eda) (w 0x1674043875d0eae 0x1043b082570b3e 0x1d1c484464f8eea 0x95c2cf49098c56)) (q (w 0x257612b859c92b7 0x1dc407686f91269 0x131c46a877d0f02 0x82a49ac4ab099a) (w 0x32401d84c51266 0x24d649a87650102 0x131410589330ed9 0x23542cf87651296))) (q (q (w 0x95c04383c50ee2 0x1de420080410ec2 0x180c3c7858d0c1a 0x20406449338c9e) (w 0x1db24b0c03b12bf 0x24cc2cf894b126a 0x1de43c784010b1a 0x1d5c008860d0c06)) (q (w 0x1d8412b80870eba 0x1b3a327c64f0082 0x193c44649338e92 0x24d6304878a8c9f) (w 0x132c4a5c77d0b06 0x252a4b1c2570b3e 0x3244b1803b099a 0x1d743ab80110102))))) (q (q (q (q (w 0x1043b08257010e 0x1043b0895b1297 0x1ccc369464f8c9e 0x256e47683ac8da7) (w 0x25724b1c4011282 0x193e02087610c9e 0x2596020825b0ec1 0xc424b3c7490ded)) (q (w 0x1a1c31086bb06ee 0x184436d83cd11e2 0x1d543b6808d0c9a 0xb9c25580190026) (w 0x1e1c0208389077e 0x58a188c775010e 0x19b43b285db041e 0x18843c7890d0e8e))) (q (q (w 0x1a1c30189450c56 0xc440e681e90d0a 0x17c400b80150026 0x193c3b4859f0956) (w 0x1e1c46183fb12ca 0x1de2107c775010e 0x1e1c10783118c1a 0x72c34581e8841f)) (q (w 0x1db437e82250c4a 0x1e0409988cd01da 0x132c262820b0efa 0x82e2558017002a) (w 0x7a447881cd0ed9 0xc4c35d86210d0e 0xb9c255820b0ee2 0x4c1c483bf0b3e)))) (q (q (q (w 0x83c00c8017002a 0x1da4043877512ca 0x1e02105c7870c9e 0x132c262877d12a6) (w 0x1dc42cf820f8956 0x1846200858d078a 0x1aec31086871195 0x83c3b88377062e)) (q (w 0x4c308859f0956 0x16342008019002e 0x1824301878b0f1e 0x25942f8864f0ed2) (w 0x82e3c3820b0622 0x82c188c5851269 0x82e3c3864f0ed2 0x1d84312c25b0b39))) (q (q (w 0x82e3c3820b0082 0x12ac26584c512a9 0x193c4ac87808c9f 0x80c4868961098a) (w 0x1d743ab8011040e 0x8ac0208761010e 0x80e301878f0be2 0x8d432687350d39)) (q (w 0x1043aa8203011a 0x82c11587690b3e 0xec065408d8f0e 0x23441078269054a) (w 0x163420086110eb6 0x80c3bc878f0eda 0x167c046860d0c06 0x21c3ae87570022)))))) (q (q (q (q (q (w 0x8ac3c380410ec2 0x2363b485f10416 0x167a101c8d30e71 0x1cfc0f642078456) (w 0x9c40f586890c46 0x18243bc878b039e 0x17c400b80150c1a 0x1da2046c787011a)) (q (w 0x234103894b0622 0x1672046c20b0f0e 0x1d1c2ee420f8456 0x23410742358c56) (w 0x132046c7870416 0xa244a0420b8346 0xc460a4822484d3 0x1afa308c1330951))) (q (q (w 0x15fc111464d8e42 0x1afe0e381788c9f 0x7e236dc2f70941 0xf6c2b946fd84f6) (w 0x18ac387872509b2 0x1c3e2dc873907b7 0x120a3aac27f0b91 0x12dc40648cd8892)) (q (w 0x12e442148f1897a 0x21d2478c8f1100e 0x12f4259884905f2 0x22d645a833290eb) (w 0x17142e383f30421 0x3dc1f98438921b 0x243630d890c926b 0x25161f8851b0b89)))) (q (q (q (w 0x904110490d921a 0xd4c1a7847e9297 0x84613f821092a7 0x2620bbc14502ed) (w 0x8740fd495580e2 0xcac44e495981fa 0x25960be83df12c3 0x1124b4c2e90759)) (q (w 0x16c449462d8c5a 0x85a02dc7950eba 0x1a7c32b475d8112 0x1e560e885728d3f) (w 0x194a4b5c3fd0761 0x16ca329c6910e92 0x14c4247496d89fa 0x25c61bb855292df))) (q (q (w 0x25ce11f81d303ed 0x1572447c88f0df5 0x175a4bac3770bf2 0x25e62c689778802) (w 0x14c4246497b8a5a 0x25fe0a484a492fb 0x16c24c0c1490951 0x9542cd498387ca)) (q (w 0x17dc2368466930b 0x11b622184f50a5a 0x8524c3c52d0bad 0x1b3c1d8490f921e) (w 0x1b3e2ca80890c56 0x26262ca80890761 0x262e368873d0e4d 0x1b5c4c6c6f30d31))))) (q (q (q (q (w 0x24c12180ca931f 0x264e39987069323 0x1ccc34a49958e9a 0x84c4cbc74d0d2b) (w 0x242e48587269333 0x266e09a8573091e 0x123a4cec377083d 0x1314192499f826a)) (q (w 0x18ec02749a185f2 0x268e0aa85548c77 0x231a348c9670d21 0xe7a4b3c587022a) (w 0x24c46b49a5859a 0x26a603989a4934f 0x1a1c35e81e9062e 0x1bac37686210c46))) (q (q (w 0x188e0e781e48c43 0x1232343c08711f5 0x32a47dc52b088a 0x9142cf49ab8496) (w 0x26be2a686ea935b 0x3324d8c62902cd 0x1d2438c49b38102 0x154c3a3c747136b)) (q (w 0x26e64648738936f 0x26ee2eb89950925 0x1c0c31587390b61 0x26f649986e88c57) (w 0x108a4dfc2710b69 0x13dc2d849c1937a 0x27161c488969387 0x119a378c6f30de1)))) (q (q (q (w 0x263c10a49c78886 0xba44ad85d69393 0x13d44e3495b8a5e 0x49c26184829397) (w 0xe241dd49cd8892 0x2746390871e939f 0x5624e9c5a50bcd 0x261a0acc06b00ca)) (q (w 0x5624eac52d136e 0x12fc25141598996 0x27664ca85d693af 0x1ca24cec3c51339) (w 0x23ae2b985d711d6 0x12344edc8ad0da9 0x4540f449dd875a 0x27860e9858093bf))) (q (q (w 0x22b424649e38892 0x1a6e354869a93cb 0x253a35ec7330d79 0x1672315c5050c56) (w 0x2634360494f8c06 0x26364f2874e8d83 0x1bea32bc7330cad 0x223c23346fb8e66)) (q (w 0x17e425b85b113cb 0x7cc24149e78b06 0x27ae256846493d3 0x229a4f6c4fd0b61) (w 0x1cfc2dc49ef839a 0x17ec4e949f184e2 0x27d64ed83ac93e7 0x19424eec59113b9))))))) (q (q (q (q (q (q (w 0x13c045863f0e2e 0x15cc4c583ac8117 0x123449b84648ca3 0x27de47981e4926f) (w 0x123231cc7350c71 0x2622485c5731216 0x1e562ca87951316 0x262e220844310e5)) (q (w 0x259a1e1c0e30785 0x224a4fbc11513ee 0x27e63ba87a50f9e 0xe7a4fdc3890739) (w 0x57a4fec01d0042 0x1114458415f8062 0x1c9e39385729163 0x14ac25884f70aa5))) (q (q (w 0xa7411049ff86ee 0xfcc02642a98552 0xfd402643f187e2 0x1d342ec4a0187ee) (w 0x1762383c7070e66 0xf241d9498d931a 0x11544bf4a038112 0x28164db889892ff)) (q (w 0x157c04489c91405 0x12924e4c5650ac6 0x148a503c44905ee 0x8a2504c049008e) (w 0x16344294a0b8292 0x163441e4a0d90f2 0x165442d4a0f905e 0x882507ca0f0b1e)))) (q (q (q (w 0x14bc2474a11828a 0x1ac2509c4410b16 0x12c29046b18e6a 0x1444274451f8a3e) (w 0x1cd62a6871a8a43 0xcc41654a158b66 0x1c0e4da8702942f 0x14c42eb49b58aa6)) (q (w 0xdf61be84369433 0x155250dc8ed1311 0x287e4bb8a1d8e8e 0x79a510c4d10b41) (w 0x1cc43564a2380e6 0x114317867e8d5b 0x28542a9462f8386 0x85c4c783b48cff))) (q (q (w 0x7342ca8089045e 0x1c7c39086ee942b 0xddc4db89768e3f 0x13dc2d949b78be6) (w 0x100c1c383ac944b 0x1143738634944f 0x28a616983168c6b 0x13a515c4070bd5)) (q (w 0x1cf438846398c72 0x1a2639986888e23 0x154a38ac7210e29 0x1d1c2ec47218616) (w 0x28be266859e945b 0x4ba095c01f0255 0x7c096412f803e 0x4c600f8130825b))))) (q (q (q (q (w 0x53a172c02105c9 0xc40a8414f8062 0x276017809c82a3 0x26a0a6c0310299) (w 0xbc04c409b805e 0x22ee01988ba8133 0xe2033c06701f5 0xb401b4039805a)) (q (w 0x1a603481c8806f 0xdfa042c01d0109 0x1ac1c040fb80d6 0x1ae03583828393) (w 0xc12016c02d0075 0xcc181403b8066 0xc1601983068607 0x2522183c02f12a9))) (q (q (w 0x132c2cf437f8066 0xde603183788703 0xb42169c01905a5 0xac17642d18032) (w 0xbbe01582ee85db 0x4da175c02b05d5 0xa409c41378052 0x46600b81188273)) (q (w 0x1da0e1c0610385 0x5403a4077802a 0x3ae02f80ea80eb 0x24d21c1c5851195) (w 0x12bc4b348cb8c16 0x25262c289be926b 0x241a4aac1d91415 0x13045034907899a)))) (q (q (q (w 0x26fe2568a1292cf 0x24ea503c25d1441 0x160c4b6493b888a 0x25660ec895892db) (w 0x27fa501c5951405 0xa444949ff8bf2 0x24de22089369417 0x279a4fbc58713ed)) (q (w 0x16344db49e78a0a 0x18ae256862a936f 0x2509c5f5143d 0x187400046178c2e) (w 0x187631980448003 0x112318c6310089 0x18fc02740458c6e 0x13e320804e8c67))) (q (q (w 0x111a0cac67b0329 0x1cac2b944478dea 0x18fe39285728c6f 0x15ca320c7290ae5) (w 0x1cbc2c445738e5a 0x19ee37986d68b13 0x197236bc6f30dc9 0x1aa4352465d8d52)) (q (w 0x65635481948d4b 0x18fa354c7490dc1 0x1cf4350463f8e92 0x1b8639e86e28d43) (w 0x1902371c73d0e4d 0x1cdc32346418e66 0x19de39b86768c8f 0x111a363c7370d8d)))))) (q (q (q (q (q (w 0x1cc432444478e6e 0x1b7639886dc8c93 0x187230bc7310c2d 0x1c5c319461d8e2e) (w 0x13e373804e8c67 0x112000c6a70001 0xbc00740458d4e 0x1a9e3ab800e805f)) (q (w 0x3a011c023001d 0xcc00740318062 0x146028800e8067 0x3a372c797001d) (w 0x1ee400746e78f3e 0x1bd63d9800e8de7 0x162007c7a7001d 0x1402c40038006))) (q (q (w 0x1e0038058800b 0xda01cc01b0071 0x6c01640378036 0xb600886a68037) (w 0x1b92011c7590045 0x1dac37340598ebe 0x1b963c886f28d4f 0x3a373c7890de9)) (q (w 0x162c49d400f8eee 0x1bd62fa89788de7 0x27da38bc60b1219 0x17cc31544af895e) (w 0x1c962c68a128c57 0x1c9e212871f0ab9 0x13c2394c1970255 0x167a0cdc4e70336)))) (q (q (q (w 0x68c096472b898a 0x1f4396c1fb03f2 0x1cc6256880e8e5f 0x1ca2399c1150705) (w 0x414110472981fe 0x139c0cd85268e6f 0xeae1d582168e7b 0x1d2601980310951)) (q (w 0x7740178031044d 0x1ccc4a385b28eaf 0x1ff23cbc2710a0a 0x1e7e4318857078e) (w 0x25242d885051041 0x240eb872e8f4f 0xb0416c873c8e5f 0x9c41f2881e8e7b))) (q (q (w 0x1ee63d387b38b66 0x1602486c0950445 0xe6a49dc1d7071a 0x16c24bcc39f01ae) (w 0x1ccc40c47b38f66 0xf9442e49f79066 0x1e9c3dc85051427 0x209c3cb886c8f73)) (q (w 0x14144354a1f9026 0x19400d4a3189ee 0x160408181f680cb 0x12e44364a3383aa) (w 0x22e645c8860946b 0xc8251bc2d50641 0xf2c4244a3985ba 0x85a51dc8630ffa))))) (q (q (q (q (w 0x1542094a3d931e 0x7542c04413882e 0xefa51fc459082f 0x14c07285450932) (w 0x2906209836b0832 0x290e1bb80350629 0x219c40b884d0796 0xa242ed4a459002)) (q (w 0x110c2324a478b1e 0x292e43f88711493 0x20da526c52b09b1 0x29465238a4f930e) (w 0x292c43f84fd10e1 0x294e1f288609497 0x25be222858b12dd 0x1fba52ac3c91311))) (q (q (w 0x27fc3f84a57948e 0xbc1df4a598ff2 0xd8c1654a5b8066 0x66c0c24a5d86ce) (w 0x6e4086419b89e2 0xb8c2424a5f836a 0x298e070806694c3 0x2002532c3e510cd)) (q (w 0x2241da4a5794ae 0x20c13c81f894cf 0x29ae1ba889c94d3 0x29b61ae83670649) (w 0x29be1cf82bf077d 0x29c643383fd10b5 0x29c41ff8403109d 0x18cc33080ea94e3)))) (q (q (q (w 0x29d6137889c94e7 0x29de3d887871125 0xff440e4a798fc2 0x1b2253ec81f14f7) (w 0x435b46c98c2e 0x198253fc02b05da 0x1712540c0eb0c3a 0x1b8c3a54a8389e6)) (q (w 0x2a1e2208a47150b 0x1aaa544c1d9029d 0x9fc28c4a8b8c1e 0x2a362d385c50b92) (w 0x12ec167833f08d1 0x224a19fca7f065a 0x2a3e3b4879d0f86 0x2a46438858d10a1))) (q (q (w 0x1e6c3b287bf1125 0x2a5631c86aa9527 0x2a5e42e83fd10a1 0x2a6643183fd10ad) (w 0xfd428c82110b8d 0x2a6e2d38a8d07ee 0x1d2c4738a471061 0x2a6c43084430dc6)) (q (w 0x1f5440f81cf153b 0x2a7e43388650ef6 0x2a86031805f084d 0x18ee015863b05d9) (w 0x2a6a551c4c50b31 0x224a3e4c76f0f92 0xec4015808d1542 0xe1c36886eb075a))))))))) (q (q (q (q (q (q (q (q (w 0x2a9e0e0889c954b 0xa243e4c7c9106d 0x2aae1bb83149553 0x1e443f48a9b10fd) (w 0x98c1078622955b 0x2a9608a8aa5040a 0x7ac311823300e9 0x73c1f1862d04de)) (q (w 0x15e45418466955f 0x9142cd82230956 0x9bc32486309507 0x262431181e900ea) (w 0xf8c541883d045a 0x4540e7838707c2 0x2a0e442808d010e 0x1fec3de87631535))) (q (q (w 0x1d8c4c487c88ec7 0x1b4c22188e70c4a 0x2ab41c389410e9a 0x29d431147bd8886) (w 0x1a243ff87c98466 0x22144a0874d0c4a 0x1ef43da87e50f16 0x2a0a3dec3e3022a)) (q (w 0x1d2c55083b10bb6 0x1bdc37486850cf6 0x1ef431f85730dc6 0xcfa3dec1cf070e) (w 0xf7c015808d0d92 0x1b4c37083ad0762 0xe1c3a6874b0df6 0x2ab219fc4430882)))) (q (q (q (w 0x454221833f0bb6 0x259453a826a8d93 0x176c19c808d155a 0x2a8420f83b107be) (w 0x1b5c3a586a30056 0x190432886e90cf6 0x1b2431f85730dc6 0x1902364c1cf070e)) (q (w 0x22144a0874d067e 0x45455287bd0d92 0x2042364c1cf070e 0x1f0422187bd9536) (w 0x261c40849658ece 0x2594371874b1536 0x205c40a87c10ece 0x2a3c1c381cf0d92))) (q (q (w 0x110c31287628d93 0x2a0e125859c94eb 0xac04687c914e9 0xf8c1d683b11542) (w 0xcfc34486d30de2 0xe1c4a0874d0ea2 0x110c5568115050e 0x12ac233496592ca)) (q (w 0x9142e6859b09e6 0x2624311883d04da 0x45431288010466 0xf7c0c38960954b) (w 0x2ab455283e11402 0x2343c887e9102e 0xac55083b10bb6 0x1a1433d86d70e96))))) (q (q (q (q (w 0x1b8c32886f70dd2 0x73c4b2863f0ae6 0x61e5478287070e 0xf8c3e486250ffd) (w 0x1d343448641067e 0x22140e781151282 0x1ed43f2878b102a 0x1b2414381871052)) (q (w 0x2a720c3c387153e 0x73c433877b0faa 0x15ce3128a56867f 0x15cc3a68a750c81) (w 0xcfc1e381cf11ce 0x744542433f870e 0x110454188190ae6 0x206c3f68aa31046))) (q (q (w 0xcfc40f83c5078e 0x2a1c43b433f870e 0x212c4738aa31076 0x20a444283c5039e) (w 0xe1c0c3833f10ca 0x2840528422830f 0x18c432283e300ea 0x7a413786170c1e)) (q (w 0xa2411682150c46 0x1a5437888e7105e 0x261c3a687510d12 0x4540e78a9b10aa) (w 0x1f3c3d2881d109e 0x216440487750fa2 0x29c40c3877710b6 0x1f8c54d887a8143)))) (q (q (q (w 0x61e22180a58f12 0x1b8c3a589870149 0x61c44181cf070e 0x220442b882714e2) (w 0x1df444940a18142 0x2840c3c7d70f56 0xcfe224847e8143 0xb2a2b9c3870dc5)) (q (w 0x2152364c38b05b6 0x1f443bb8a9b130e 0x2abc088862c8daf 0x1914176899d07c6) (w 0xbb6000860f0d6e 0x1e0c3ee8a9b10e5 0x1e464c3852f0c8b 0x1d2c2eb85291252))) (q (q (w 0x73c32886e305ce 0x189c3224651870e 0x2a6a3e4c5d70a5e 0x1dce42387730f9a) (w 0x168c191825b006d 0x1dcc0ac82e10996 0x14a4553855a82b3 0x267432283e31252)) (q (w 0x56425e837705d2 0x2a8401582e7011a 0x274437883ad0762 0x1d343a787510da6) (w 0xbb20acc3870f92 0x11143c087ad0fb6 0x1a2436986f1075a 0xe1c4c3874d0ea2)))))) (q (q (q (q (q (w 0xda418146518ca2 0x56431386508f93 0x19463a585d682b3 0x1f36222853111d5) (w 0x20143eeca1b148d 0x166c31282450fd6 0x20443e6880f097e 0x5643b387c11536)) (q (w 0x8520acc1cf070e 0x5644fc48eb8512 0x96c2d1415994e2 0x1dcc3b185a38996) (w 0x12fc26588448ec7 0x1d8c3e685991283 0xf141e381cf070e 0x4d4473882e8ec7))) (q (q (w 0x12ac25f885312de 0x286e14488a492cb 0x2a6c42a89650b31 0x1d344c987d10eee) (w 0x5643b188090dae 0x189c42f415994e2 0x1dec54d88610f9a 0x56442783870faa)) (q (w 0x27720acca71039e 0x14b422286d785d2 0x12fc26588231036 0x18943f647638956) (w 0x291c3a686d31312 0x20943b186b51032 0x1d8e3e2876b1536 0x1d8a0c6c18d1139)))) (q (q (q (w 0x168c3f64763870e 0x1d8c1e283c71036 0x29c40ac881f103a 0x1edc3c7889282b3) (w 0x5660ac85a38fce 0x132c43b895b1095 0x4d449f4763897e 0x1dae5238289045a)) (q (w 0x16623b1c7630b31 0xf1442587778996 0x216444283870ec6 0x29c453c815910ca) (w 0x23b42eb40a18142 0x1d8e4de899c82b3 0x175a3e6ca7f0759 0x9b42e647918f22))) (q (q (w 0xe6c039847703ce 0x16643e8c38913f6 0x25024b2c59d0456 0x5c0f44a5786ee) (w 0xd9445a4a75802a 0x121427484ef05b6 0x169c2e381a30332 0x211a0ccc51d0896)) (q (w 0x91441648b586ee 0x25ba542c37714ff 0x107c52b88b51416 0x264c26584ab1542) (w 0x8ac0e7868914ea 0x2a761228830950f 0x2a7e405885f0ed6 0x16c5008199150e))))) (q (q (q (q (w 0x1a24378896507c2 0x27f43c8874d0ea2 0x166425f859d0712 0x8442e64965839e) (w 0x27f41cd82e308ee 0x2a1e2cc87e90712 0x156c0aa81570c41 0x2744222852b091e)) (q (w 0x1bb4377887f1326 0xf84500841f0332 0x21e44268377150e 0x259443387e9102e) (w 0x12fc255838913fa 0x167411585990996 0x96c3fc4157839e 0x259625f89410796))) (q (q (w 0x201c31283cb0fd5 0x239c12d87ee950f 0x2a1c3b58a7f0796 0x166426589650b3a) (w 0x20024b2c1570b3a 0x259442683cb04b6 0x55c2cc84cb0b3a 0x55c54f886682af)) (q (w 0x55e2cc84bf0b3a 0x20644b2c13512dd 0x264c54d8245104a 0x1f1441187910e9a) (w 0x27f40ab882b1006 0x12fc255859d0712 0x28042e241578b32 0x6662d385110332)))) (q (q (q (w 0x22b43a788991539 0x14bc4308445091a 0xffc3ea885f0332 0x99412d8a44950f) (w 0x1114295848d0e16 0x1fa443c819910fe 0xfec4e782e7150e 0x16741c489fd02ae)) (q (w 0x166426584bf0956 0x1dac122883a82af 0x2054442887707fe 0x12fc0ab88651052) (w 0x55e05085990b3a 0x8420ccc0930445 0x1fa61cd85cd05c6 0x120c23f81a50255))) (q (q (w 0xdc61b8841e93fb 0x55c53c4a8787c6 0x2a7604983bc82af 0x26a40f44a9f8712) (w 0x26a637c820508d6 0x2a963ed87ad1139 0x61e0c3811508d9 0x61c25585991469)) (q (w 0xddc2968552830f 0x55c1ff818688db 0x23ac09b41878b46 0x184c1df8665010e) (w 0x264c4b7848d05ce 0x14c42eb874d0d2a 0x1e6c3b281cf0712 0x275209bc22b0886))))))) (q (q (q (q (q (q (w 0x2a8c40384f506ee 0x204c2ce8137101e 0x1664409413787fe 0x61c40681370956) (w 0x4de2d181570142 0x20543e087670f79 0x1d2c3c84187826e 0xe242ce822b1352)) (q (w 0x11042448115039e 0x239c41d4665814a 0x19963b586651102 0x12a402b821d0299) (w 0x273c0728a410832 0xb9400682bf14de 0x1cc4fd839f07ea 0x8144d481e9087e))) (q (q (w 0xbba10ec22b0712 0xd446c83150c2a 0x91455447918796 0x167410e874b0bb6) (w 0x4540e785991546 0x27ea052c0a50c8a 0x1d341f086891156 0xd45238621083e)) (q (w 0x1ffc41d83770796 0x1894122884b0456 0x220443b8aa30b3a 0x73c1c48665014a) (w 0x2961ff84b9022a 0x1f643bf8a9b10d5 0x4dc0c380a510de 0x2a3c2d181570142)))) (q (q (q (w 0xfec04388c2814b 0x291c1448215026f 0x1a4c3a582451062 0x219c1c484431352) (w 0x8ac0e7880b022a 0x2a6c43041878956 0x1dec2ce8599030e 0x217440f88630faa)) (q (w 0x2840ab80a510ca 0xddc1e5841e8143 0x12fc3b587f8814b 0x239c12d87f70fde) (w 0x224a0abc5990b3a 0x53a0c3c7b10fc2 0xbfc17d841900a6 0x7a210ec3bf077a))) (q (q (w 0x14bc44c462191e6 0x1996297885e8c8b 0x14b444c477b897e 0x1f5628c85c68f7b) (w 0x154a3ecc11508d1 0xc5a283c50706ea 0x145424249d5806a 0x18440b14a358896)) (q (w 0x1c00180308c23 0x2a9e53585529483 0x5762a9815d0ab1 0x2aa613781110c45) (w 0x21aa557c6250fed 0x1840b34ab18a5a 0xc045204ab380ba 0x1bdc2334ab58292))))) (q (q (q (q (w 0x21c4804ab78c7e 0x1a4c3a582150bb6 0x2ae608281849203 0x14bc09a893f0bb1) (w 0x120249fc4bf10ee 0x14b44304abb8896 0x2afe2248480957b 0x208a560c52d1049)) (q (w 0x110c4124ac38a5e 0x1de43d48892958b 0x22b431b4ac78fa6 0x2b2e16d839a9593) (w 0xe6a566caa91139 0x196c0594acf85c2 0x18943cc4ad18d1a 0x4c02080b295a7))) (q (q (w 0x9141c04041802a 0x1e843d187ab15ab 0x2b6608881ea95af 0x7aa56dc44b0909) (w 0x2a7c4044add80ea 0xdc256fc3fb0802 0x243c3b6437187d2 0x2002487c08d14ea)) (q (w 0x8cc41e88831506 0x1e4c0004ae1845a 0x242439c4001808a 0xe7a3c9c3e51292) (w 0x29d40c349098712 0x252439f8689030f 0x55a571c1cf07ca 0x239c3d04ae58e66)))) (q (q (q (w 0xffc550889315cf 0x1094031889295d3 0x2ba41e580ad15ae 0x25243a186f115ca) (w 0x79c39983e507fe 0xa240e7827114ea 0xf944a440ad95c6 0x2b4334874515c7)) (q (w 0x832056c0a10f26 0x15ec2404ae58892 0xf544a44ae9873a 0x2a4c0568ac687ab) (w 0x76c10e8756815b 0x24c113822303b2 0x167453c421d8712 0x2912056c0ad0456))) (q (q (w 0xeec25584cb05ce 0x29c41c486250b32 0x29ac20f475787f6 0x29163f387b70f1e) (w 0x29141e587771099 0x220c3ab86251002 0x219c554873310e2 0x1bc439f86bd0d12)) (q (w 0x205c53289490e86 0x284056881715c2 0x1c00286a68143 0x23aa056c7c50006) (w 0x28454746a783a2 0x1d5e45684928143 0x5fa3e2c2e70629 0xddc31d46778cee)))))) (q (q (q (q (q (w 0x24cc37883ad084e 0x175c29786850d1a 0x3ac53584268c77 0x24c3278a9c91d7) (w 0x291626086708c9f 0xac0128aab0f45 0xd417783149557 0x2b8608a886e85df)) (q (w 0x12a243ac875139d 0x11044d44aeb8296 0x90c10e4aed822a 0x2bbe3ac87990f42) (w 0x2752189c0350625 0x22c1d84af1897a 0x198447586ed0da6 0x2b72045c3870c66))) (q (q (w 0x22c31d826f0222 0x22443238a47039e 0x18cc33080eb070e 0xdcc27c85528117) (w 0x28a403989de81d7 0xb341f086ad0742 0x2a1c4ea841f0c62 0x1af4344803506ee)) (q (w 0x8cc3a886f10e9a 0x87415280ca89f3 0x20ea31dc2430126 0x2b62323c2450c12) (w 0x2752330c1cf04de 0x212c1e586ad86ee 0x7a408a886f0996 0xe741cd8073059a)))) (q (q (q (w 0x2bb443748eb8466 0x277e395838110ee 0x100417389cf10b1 0xddc052831507f6) (w 0x277c42583cb006a 0x8cc2cf88eb07c2 0x11ac54582d091d7 0x21dc43784410a0e)) (q (w 0x1ed4184872b0702 0x45430842d18f16 0xd6c0e4446b85ce 0x1846543889c8a0f) (w 0x277e050860914f1 0x1902045c3c50115 0xf8c30e4a8b8882 0x1d4074864b084a))) (q (q (w 0x73c0f48073018a 0x24a44374075810e 0x275418a82cf05ce 0xf2c54386ed0d7a) (w 0x2aa445043e3806a 0x11ac514461d8466 0x1a2c2a4864d062a 0xd41bb83e30c3a)) (q (w 0x1abc395884b0796 0x187c448887708a2 0x14a4297887d124e 0x291c2eb89870c8e) (w 0xffc3c587e50f6a 0xe1454543e38466 0xe04475887710de 0x1a2432389270e56))))) (q (q (q (q (w 0x197c42c446b8d7a 0x1dac043808910ee 0x73c2358289042a 0xbb2235c6950466) (w 0xc541c4885905d2 0xd41bb84bd09f2 0x2aa4235884b0796 0x1d4434486bd0de2)) (q (w 0x8cc1f1874d0e96 0x1e2c3f287b5039e 0x22c42542ed87fe 0x87443b88590e56) (w 0x175c41d82870a5e 0x1f943da8a470bb6 0x96c1ff878b0f1a 0x277c05082ed0ffe))) (q (q (w 0x14bc168408b94f2 0x12cc1c0886f022a 0x1ffc12d872b10ee 0x29e44ef80a105da) (w 0x1d3c4e8874d0df6 0xf1442c421d8116 0x20ec0748093084e 0x1cc10a80cd0192)) (q (w 0x73c55481e900ea 0x1d63ff878b0fca 0xec4213808712ad 0x1d2168c387078a) (w 0xa24116893f15c2 0x216431d859f1076 0x194425837705a2 0x1a5436986f1043a)))) (q (q (q (w 0x22c3a687510d12 0x28417687ff04b6 0x277c1ff878d14f2 0x22e04989aa80eb) (w 0x205210ec4c50ce1 0x1d40508a790c12 0x1e5c297886880eb 0x210a168c72b0702)) (q (w 0xbb61e5859f1282 0xed41f1c9330d71 0x13e60318a6a88d7 0x294087893d14fd) (w 0x1d0c34486f10706 0x112c1f289490e7e 0x18ee5238a511066 0x43c1f084f315d1))) (q (q (w 0x25243d987b900e6 0x1a242a681e70706 0x91431d874d0e96 0x18ee13881cf0b2e) (w 0x107a323c73f15c5 0x197e4a4864b935e 0x2aa427c86af87ca 0x191c32b86890082)) (q (w 0x26bc4a440418466 0x10456b83e5014a 0x175c29782d105da 0x1061198797148e) (w 0xb463a5854d15c5 0x8cc3cb863b0082 0xbb614487928083 0x13e6031805f0849)))))))) (q (q (q (q (q (q (q (w 0xf341c3832d07bd 0x1094211837706ea 0x224436f86c714e6 0x1bc41f284f90c66) (w 0x2b8c39c87430d52 0x29e403a80a10082 0x1b4c1db43cd930e 0x25241c3873f0847)) (q (w 0x9c57783e50f4a 0x291c14383cd0056 0x29e403a80410bb6 0x10603a82d10142) (w 0x28600a801703d5 0xb460e0850d0aa9 0x29c2020c3ff0081 0x251c0f343cd8712))) (q (q (w 0x18ce4a3894889f3 0x14bc403872b101d 0x234c37885d7014a 0xf944a487390e86) (w 0xffc1448805048a 0x18ee0208a7900ea 0x141408b81c30ab9 0x201c406838306ee)) (q (w 0x1a7439584bf046e 0x14bc31c880f0cfa 0x1a244e888d30bae 0x252439f87410e72) (w 0x2b7c2cf83e50956 0x2014122863b0fd6 0x1e6c3df80750512 0x1a4a020ca790082)))) (q (q (q (w 0x1043c942378a9a 0x14b433b404180ea 0x2aa413585d91122 0x142c2a9407591a6) (w 0x1060208ac68c77 0x191e31a867902fd 0x168a33bc3890735 0x1304572467d8082)) (q (w 0xb041a482e48d3b 0x24723c6c39b0dbf 0x12fc2404793826a 0x1ee613985b28f67) (w 0x26fc28289a3118d 0x23ae28685b29143 0xb3c44e427384e6 0x255e0e0855c927b))) (q (q (w 0x227233ec67d151d 0xdc444e49a38a16 0x142c2d843718796 0x26ae139862d07d2) (w 0xeb2177c3cb05dd 0xba41d6c48d0ada 0x28a62248a4493bf 0xb3422184f508c9)) (q (w 0x4ec13f8716948b 0x13ec0ca413b8b4e 0x9bc08881c102fa 0x9be22286e2832b) (w 0x29ae01580270765 0xfc23eac5a70fa9 0x9f654687d504fa 0x26421f8c71b0aa5))))) (q (q (q (q (w 0xfb44fd499181f2 0x841f683a29517 0x84242401d803a 0x4ec2258511003e) (w 0x86075889c803f 0x3ae1f683890fd1 0x1f843d887871139 0x1ff44c888388277)) (q (w 0x1f5a3f4c233045a 0x186a4c8cab3022a 0x3ac465861b8a36 0x18c030855a81d7) (w 0x1eac08a816295af 0x18da56cc0250052 0xfcc13e4add9152 0x239c528427d951a))) (q (q (w 0x2b7e3068776951b 0x175c4c3852f10e5 0x21a43b5883295c3 0x1e0c3b5876e95c7) (w 0x21cc3b5883695cb 0x1bec23384f515d3 0x9f4570898b0e9a 0x2b8c08a84b915ca)) (q (w 0x2a8c02d8adf11ce 0x16c00f4adf8c1a 0x12fc35a401f8c1a 0x189a528ca5115c2) (w 0x1eb44494ae38c1a 0x12f40104ae58fb6 0x21143ed87810f5a 0x1f1c4494aed8a5a)))) (q (q (q (w 0x2bce3d0876d15df 0x2ba40ca8aed0ed6 0x183457189d111ce 0x1d4c3a7801f15be) (w 0x2946306801f14a2 0x183400e805b04f9 0x2a363068a8c95d3 0x1674044825b0ff5)) (q (w 0x20dc144822d042a 0x272a576c8e7039e 0x2240ab49cb822a 0x20cc144822d042a) (w 0x239c0e78aed1396 0x7a40398a8a82af 0x20dc42a8115045a 0x2bb630688e710d6))) (q (q (w 0x1df442187ab0041 0x14b40ca89cb15ae 0x18340e7815715da 0x1a544e88ae915be) (w 0x1d3c3a986fb0d12 0x23c45748a8d0e9a 0x1662010cadf14a2 0x20ec144822d127e)) (q (w 0xb920abc60d11ce 0x27ec1cf8a6f07d6 0x1ffc04488590712 0x1674039808704b6) (w 0x1a5455181e9042a 0x1dac3a688770d12 0x20ec144822d148e 0x45430681cf11ce)))))) (q (q (q (q (q (w 0x19f4010815710de 0xf244ef402194f2 0x1f420abc9930da6 0xd7407d419587da) (w 0x17223a9c439087a 0x12fc43947d187e6 0x20dc44c87090a5e 0x1dbc075882e927f)) (q (w 0x100c49f852d1132 0xfec30688e700b6 0x1e84577401f803e 0x1c5a075c60d11ce) (w 0x4d43c188530152 0xa2410a891d010e 0x1a5453a840301d6 0x73c00f874d0d12))) (q (q (w 0x189c1fd88cb00b6 0x7e306820f0c1a 0x3ae3bf827d10d5 0x13d44e583db0ded) (w 0x12e441b852d0886 0x16c3b7883304fa 0x2bb400e827c87b7 0x224a00ec60d00b6)) (q (w 0x1a2c2a48ab315b2 0x3ac08a84b9003a 0x100c02d88990a5a 0x7c1ed8289121e) (w 0x3ae0e7860d11ce 0x1dbe1fd88c310a1 0x1dbc3bfc4b91395 0x1a5400e8215010e)))) (q (q (q (w 0x3ac3a686fb0d12 0x7c1ed82890806 0x8b40e7860d11ce 0x73c473801f07b6) (w 0x22f4460401d8c1a 0xb9200fc6f704c2 0xfac075c319057e 0x224a130c9fb073e)) (q (w 0xf6e3c587e50f6a 0x6542cc401d803a 0x33c04241958c0e 0x2a2c461843900da) (w 0x10e23b7c60707da 0x2a2c461876f0172 0x8205cc60707da 0x7653c867d003a))) (q (q (w 0x201404486250fd5 0x852010c60711ce 0x1d3434a8021041e 0x1f0413e8811130e) (w 0x181c47388050ece 0xe6c522880c8043 0x8ac1f681950712 0x1c2425586070b3a)) (q (w 0x201414480211012 0x1a2437d81cf11ce 0x9f440889870e9a 0x8630387670f82) (w 0xd3c2cc831d01f5 0xe8c21e843906ba 0x20220cac60707da 0x841fd84030172))))) (q (q (q (q (w 0x19f453c801d102a 0x1eac3eb889c803b 0x2e60e781868043 0x4ea0c3c3e71599) (w 0x1d142d982730a16 0xf7a09dc2710cd2 0x2e218ec7390d52 0xf9c44e40b98276)) (q (w 0x1cfc22386408277 0x7ac08a813b1292 0x224413881cf0cc2 0x2524139813a888f) (w 0x1b44354c54d0cc3 0x21c18483cf0762 0x1cc06680c70036 0x14bc46c86dd088e))) (q (q (w 0x31e1c385d7130e 0x106c06386a90e95 0x1ec43f187870456 0x2e411987fd0fc2) (w 0x19a43a28660818f 0x1ec43c380c7079f 0x8cc3fe80f90fc2 0x31e33e801d0172)) (q (w 0x76c1df82f10061 0x88c113857f03b2 0x1ff43f480930036 0x1e243f188571072) (w 0xa2405c822b0466 0x1f8432340b9850e 0x13dc0e782710142 0x16cc139826b0a16)))) (q (q (q (w 0x1d2c344854d0d42 0x31c05c85db0e9a 0x7413881cf0cfa 0x9c44d185b28173) (w 0x2aa43f087b10f0e 0x21241b98552818f 0xe7c30e82e10a16 0x2a7c43a83890ffa)) (q (w 0x224442b87e10f0e 0x31c3a089d10806 0x9c40e781e700e6 0x17543f087b107f6) (w 0x287c1e782891072 0x31e3f087b10f0e 0x215a1e7c5050aa5 0x8cc3fe864f0806))) (q (q (w 0xa2441c80c70456 0x1d2063c3fb050e 0x1cfc39c868911c6 0x1ec413881cf07aa) (w 0x1203ac0c70fc2 0xe3c1e086e705ea 0x6c146828b0722 0x1fa43278a9d0126)) (q (w 0x1ff441c840310ae 0x1d41158233045a 0x19f405c87e307f6 0x67c034401b803a) (w 0x2e649787a080eb 0x1f1a063c92f0ed9 0x31c449819f925e 0x2b4a063c2890172))))))) (q (q (q (q (q (w 0x28432344478c1a 0x175634481cf04e2 0x18343b586271549 0x13dc2ea819f0fae) (w 0x9cc135850b0a0a 0x153435080a10b66 0x176c3a6874b0d12 0x28613881cf018e)) (q (w 0x2d42eac65d0db1 0x29d456887608c3b 0x4e00a8013011a 0x189200ac60d1505) (w 0x183421a46478c1a 0x19863cc88928c9f 0x13c01382150171 0x1764296817f0cf2))) (q (q (w 0x238c4698aa904d6 0x1cfc39c86890d2a 0x13e13881cf07aa 0x12cc2978a2d15ad) (w 0x2e457187da8173 0x13e02787970fae 0x1db205cc4471125 0x1eea0bfc761002a)) (q (w 0x8b40bf80b90c8e 0x284063804f0466 0x6e00e867d0036 0x100c428401d9526) (w 0x17418b87ca809f 0xd9c1bf40a180c6 0x1c01740b9877e 0x15f40cd40c7800a)))) (q (q (q (w 0x111444f417f8af2 0xe7c06c89048337 0x9240ba43d5873a 0x18145154679828a) (w 0x1b7630186248d53 0x22a43a0818d0b65 0x15541b9830b08ca 0x17cc28285830aa6)) (q (w 0xac29784ad0882 0xb341f08676831b 0x1bec2a684650b62 0x2b5c3e7871d0e36) (w 0x12b422085050b06 0x16cc0c8893c86e7 0x1534463846501da 0x160c38e871b0df6))) (q (q (w 0x12b422085f30a0a 0xf8432746e78056 0x22a43a085b10f0e 0xdbc1bb80ed0ef2) (w 0x160c3738553031a 0x14bc25685f30a0a 0x14bc2f9837307f6 0x1c84232418d85d2)) (q (w 0x1d343a786fb13a2 0x14142c1818d0bae 0x162c25684410be6 0xd14317418d8a5e) (w 0x16cc56b85550322 0x119407688a10b62 0x264c2a689d1118e 0x1d343a5874f0df6))))) (q (q (w 0x11042f985050b06 0xde21b9c52f095a 0xd061a082eb0802 0x16c41a1841d06f1) (w 0xd0423288a90e82 0x18e430f86cb0d6e 0x14142c18ad70aa6 0x63401584ad0882)) (w 0x14bc2c583730bae 0x3418be6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224855228514308),(1,927837191354343568),(2,927837191689978000),(3,927848737300267152),(7,963876983758012502),(9,45943461186328566346170373),(10,136904298651801),(13,5152177748521274386900892141396009),(14,628927947817538377307237810229),(15,13171470723418281205821),(16,1026875695722496004),(17,106663500726279),(22,106663500726277),(23,873787398286360708),(24,873790147803627652),(25,896322989347455108),(27,92369178460297),(28,109961364504713),(29,1035941177416278210),(32,5152286690872984703243415117004853),(34,1842014031989309444),(39,1026938371308290143),(40,873787398823231620),(44,106663500726289),(45,145),(50,13423149193),(51,1008894837821505688),(52,97318457409704),(53,123159329734856),(58,103915728519336),(59,18522472469),(66,810733705035423890),(69,9187446923243293974664),(70,188421),(71,1148541614467727510),(76,819742003801809042),(77,963857191877664914),(78,963870386419851410),(80,12101964889459450740753),(82,106390194929471084095414297),(84,138003609215126),(85,140200014946454),(86,927840490963058740),(92,69521462844087434034585750),(99,62266099888742817472839812),(117,1049464071194730693),(118,13134604255219493412869),(125,114912791199944),(140,1315106069726691365),(149,810742502202319010),(150,1026915284316102818),(151,1026919682362613922),(152,1026919682631049378),(155,14429184023),(156,161635054714919),(157,4612104877383062962180),(166,819750800968704162),(167,1035923583082487970),(168,1035927981531652258),(171,8539186630235922024318747380621337),(172,12655042965143963943006),(174,111225898266484091725881381),(175,927846537807249552),(181,68312057373095342479278275),(187,70126220762173494508462216),(191,8781708636060866953378),(195,51177813426149916271387878708895334404),(198,4686036001307274846279),(202,1139547610023198868),(204,7932955736791659724953),(205,13208400240362920927270),(207,136904297594897),(225,167129056116776),(228,123159329751244),(241,11363464596172608667668),(246,14020102025498824810556),(257,3137917),(258,3416373),(259,16712007737),(261,7527122853123249537156),(262,1062977070778040521),(263,17181909049),(264,1139522868595523716),(270,9187550532427432255689),(282,15237582626915334471742),(283,3121463),(304,70428341721277888735010964),(306,3514697),(308,14093889002891899494455),(311,126034870648902874477248562),(313,1711438235534524461),(318,9445872505652732100740),(340,1157529020365422758),(360,111225898334039187258712105),(361,178127595208773),(370,1026932878649893058),(373,179226167279687),(374,38690312263677686934069301),(375,54504960150234700592429270351357485081),(385,963883583378350274),(386,1035945575865442498),(387,819753549076562071),(392,8523224525002509672598),(393,812120101089475198925517692953),(398,1715923141249351754),(415,1062977070912282820),(416,13577375664129295818823),(440,479138842808155304446928258694306741665796),(441,1724948484660715621),(444,1513262256791060552),(446,8302034753246612496544),(447,1035941177416278213),(448,136904567234744),(449,1387177408465379364),(469,6287839157278488237089307987689510),(470,59489889687646532752506192862141669446),(481,8191322758108935610527),(486,139653010841695),(487,111225898334039187259170896),(490,69218751656723375769911428),(493,2064508),(497,2810185),(504,15348267590559038505040),(521,139653010940118),(523,1126024165750907043),(529,127243796369427315324141590),(547,136904297349127),(564,13134568226422339960868),(565,99438502518291394397257750),(566,911162559226226992772180353097),(599,267426182052009765736313929769),(636,115154464233165297031725076),(643,123159329734855),(652,9335119983611806351492),(655,138554371817700),(656,76473782534648069376196778),(676,3481897),(678,3416445),(697,15385116046008047558706),(708,1837536825540640820),(721,2080894),(746,2810137),(775,26105397252),(776,58488628203154346446662236952544198660),(777,26373832708),(778,3252551),(779,26642268164),(780,3137889),(781,9335119980313271468164),(782,103668635911130597608833032),(783,27447656454),(784,107900909297461474005123092),(785,11363716799950966136868),(786,17181909145),(787,140754200355045),(788,3547433),(789,314474553264303622569943859270),(790,1747438439814529028),(791,2804125799777533296644),(792,1783467236833492996),(793,1391682661991022645),(794,1823999633479827460),(795,15643370463039981240370),(796,26105479174),(797,111225898334039187258998861),(798,1148557009979539676),(799,15237542093418371104818),(800,15532689998597723930674),(801,886400735498763035597200875593),(802,1720445434923376695),(803,16711950489),(804,3252501),(805,115154907121677145612157008),(806,3481929),(808,15348267599905558478942),(809,2547993),(811,3449113),(812,13023977846618154975326),(813,3514649),(814,3547417),(815,316950432568012046783952322613),(816,83564494454788),(818,1035951068121260128),(819,3252519),(820,3547445),(823,3449129),(824,8781695141208057897161),(826,1153060609606779061),(827,14765711556),(828,75264192600692997936677000),(829,3514711),(830,76775054497614274967289972),(831,316950433269060387976119975996),(835,118211593429015),(836,3449141),(839,9445881521098727342287),(840,2924855),(842,3449143),(845,3547447),(846,129757876101321),(847,3023129),(848,3416379),(850,3547451),(851,11437553347727542640662),(852,1148555359034204350),(854,812120101421584147895967621145),(855,38690238350587407786180661),(856,3187015),(858,140754200363191),(862,3449161),(863,8560118007651766665352),(864,2695479),(866,2711877),(867,3219787),(868,1031448573039395011),(871,124825059259460921151905817),(873,3449175),(875,2231322579063310946033274303692873),(877,8781695141208057831625),(878,17114800281),(879,125357950304453),(880,3416411),(881,15385116046008047517746),(882,1144020968852832382),(888,3514721),(889,13208440772759499882534),(890,14093884498193632993367),(892,3416421),(893,3449189),(894,1139511872942653588),(897,3023207),(899,13245338775502669594686),(900,16712007905),(903,170160791926438952717994361940140217565234),(904,3416427),(906,3481963),(907,76473782494110170272104580),(911,3023201),(914,314474552969119689143059406896),(915,2596415855751549858124232447623200),(916,98967523492005),(917,136904701452472),(918,68915560935102388437794964),(919,1026921882258309267),(920,1035920280319205416),(921,11363757354887600840745),(922,3121521),(923,7010591510958326505635),(925,17181909161),(926,623997346445266223230250164419),(931,3137905),(932,71939609680752668994322564),(937,9445746396615419691168),(938,1153060609606779037),(939,128452722261108885794897958),(941,1121500773102297238),(942,767558490878600102642631098393),(945,103670111835338168452440137),(953,1153060606250401864),(955,140754200338633),(957,75264229485196483270402144),(959,13134604256868626243625),(966,1026941675414053064),(968,446467747433262433905243911009848847892486),(969,93696104915640006732079145),(970,287231711265173032650240614425),(971,38690238436159646849212457),(975,1117015867252736089),(979,114856365389405693213048924),(985,9187541525228378931364),(988,14020102025498824900653),(990,1720445434923409463),(994,99139259480963673854910472),(996,1076477972109123778),(998,6936876269129219419158338951774212),(1000,9445872513899069669533),(1002,77380587566286841209553028),(1004,107598382910851808959569961),(1006,316951036920214365309336215577),(1091,6789217068525546659988),(1092,8560329705973257527465),(1093,968389381894627481),(1094,17181909173),(1095,3121509),(1096,26306805766),(1097,1073790980),(1098,108202919607636519910301766),(1099,1040453574143393993),(1100,1720445434923434039),(1101,3383607),(1102,342297762009759748),(1105,5050904368227150619115949481279620),(1106,767558491468922935149192429609),(1107,767558490878627124790486777881),(1108,3481957),(1109,93092785762508758556491812),(1110,3481959),(1111,2941239),(1112,19608344267834515087767680674813067302),(1113,1126025815018324131),(1114,1053952271081807953),(1115,2941225),(1116,1053968771675185248),(1117,1076469725167599760),(1118,3383659),(1119,3121515),(1121,14899929238),(1122,140204444491960),(1123,107598678076773038438522916),(1124,3383655),(1126,1044962122512498852),(1127,459414445756645382),(1128,1121496924677259414),(1129,3383679),(1130,136902688022697),(1131,14430027926),(1132,26575241222),(1133,104465887043734),(1134,1720445434923245630),(1135,17114800309),(1136,139104932921527),(1137,3383611),(1138,140204444549345),(1139,17181909175),(1140,108203214755541699464314918),(1141,14020102025498824507437),(1142,3137879),(1143,16980582583),(1144,125357748715625),(1145,2924853),(1146,136904768397481),(1147,3137865),(1148,16712007849),(1149,13208400240362920927302),(1150,16711999657),(1151,139104932864184),(1152,69124217018853917312230952951702020146),(1153,16980582584),(1155,140754200338601),(1156,14430011540),(1157,2393611568569308744343829332148274),(1158,7932955736791659724947),(1160,140754200354985),(1161,136904701288617),(1162,17181909097),(1163,140754200363189),(1164,140204444549301),(1165,140754199961781),(1166,11437512784544570728486),(1167,9445881521098727284943),(1168,136904701681848),(1169,140204444541097),(1170,17114800360),(1171,16711614569),(1172,1121527164602982598),(1173,2924841),(1174,9445872480910902206624),(1175,16711950519),(1176,16711950520),(1177,3383639),(1178,13134568225872584024105),(1179,2393611568569456322802768690069572),(1180,136904768413877),(1181,137454121558163),(1182,30528070480676712874033156),(1184,1121524415688654920),(1185,106390195055573523063570512),(1186,9445872513899338408141),(1187,3121461),(1188,1711438235534327861),(1189,855784546461098150),(1190,108203214782563847118823494),(1191,17114800312),(1192,2941257),(1193,1044961022799651021),(1194,1040435979809480854),(1195,111225898257474693447917609),(1196,6752323574330410852500),(1197,2596462901704504432152566687219785),(1198,140754199945369),(1199,828761847507370120),(1200,3947941025936226435076),(1201,2596462901704283044201534316920894),(1202,108203546810446375008264233),(1203,1040457421897146534),(1204,846786653983331405525146026057),(1205,103367511445549738097262614),(1206,14020102025498220863548),(1207,13208440772759567261734),(1208,111225898266484093336952905),(1209,1121499673590669476),(1210,111225787577010252331687984),(1211,115457138711701987074515031),(1212,14094467229),(1213,14093889002892570665047),(1214,886403455877018585041170350150),(1215,1044962120432017571),(1216,8781690634857772146851),(1217,14020102025498824900705),(1218,1153058409375244457),(1219,14093889002893308944478),(1220,103366625961301253300871193),(1221,128658296316003),(1222,2596462901704762731613841969954878),(1223,2810167),(1224,89468922835185321613008913),(1225,3449191),(1226,3137895),(1227,3137847),(1228,115759000938956105846243366),(1229,19608465969719777233664649887952027689),(1230,106390194929471084095529033),(1231,886400735498763035597200613417),(1232,9187518998432739565704),(1234,14094073925),(1235,118210789040281),(1236,69290268873539031638101862517716697124),(1237,960756323161247979694568112132),(1238,16712007863),(1239,3121505),(1240,130870057148278909912252424),(1241,828761847977156744),(1242,13245338766156149620816),(1243,314474552969119689143059406921),(1244,3121511),(1245,2596462901704762731613841701519398),(1246,2892119),(1247,1612358492500041766),(1248,103670111835338168452448288),(1249,14020102025498824892508),(1250,127008492937417),(1251,107598678076774687773073444),(1252,289704266022895523335074406425),(1253,107598678072269438676541481),(1254,1040457421158785193),(1255,14899929286),(1256,3481969),(1257,1153061709319880926),(1258,812120101089506725772176728089),(1259,9187550532427633672358),(1260,13245338775502669594718),(1261,2941271),(1262,2231322579063310946033274303692870),(1264,1126024165750923445),(1265,9224412494276874133685),(1266,115154464449364470646194212),(1267,37782658546666147009863716),(1268,70126147164355531449475221),(1269,107598678076772488548466756),(1270,114852675792886373519499356),(1271,767558490878627124790486802457),(1272,15495828035648367591477),(1273,1148557009912447198),(1274,108505446165401113207652422),(1275,762639979686937842687257526313),(1276,1753174),(1277,14765711508),(1278,70126147164355531113824418),(1279,13577366647034436395081),(1280,1139532213303509124),(1281,103366367679854926216224793),(1282,38690312196118195435339831),(1283,1153058407294771353),(1284,130307833233565),(1285,2617376772),(1286,1144040763551572070),(1287,139652339515511),(1288,8523251547150365376681),(1289,1026943868732211293),(1290,232759326963731764562383650841),(1291,71032730776550515221758147),(1292,115457138711701986873237598),(1293,767561212105604037860844257321),(1294,14130782481694208098352),(1296,1153058407294894249),(1297,93092785762510957781098546),(1298,14020102025498824892476),(1299,12618144968447101689926),(1300,1071983720276877513),(1301,9445881521098324631742),(1303,136904567095465),(1304,128658162294893),(1305,9224317896142966136995),(1306,1058471819668201636),(1307,936859236700807304),(1308,936861435925414024),(1309,1117015866313211993),(1310,103669742715787666243502102),(1311,1126029113553232035),(1312,62266099929281262238433412),(1313,812120101421584147896101838873),(1315,1720445434923302967),(1316,107598678076774687773073476),(1317,7221166763170524374380568799674436),(1318,13355929156956256485450),(1319,945856918889669359239139409974),(1321,1053965466496483421),(1322,103366625956794904290451481),(1323,9187528013321461309521),(1324,911193389528049968857140174872),(1325,7933045814280355725444),(1326,8338932739496235008195),(1327,8818561578617231671459),(1328,1062975421309100196),(1329,1008928922883293336),(1330,1144037459111157853),(1331,846786653651262990049712988185),(1332,101167217918109),(1333,12618104419557713788935),(1334,1044957722989633672),(1336,139653010866271),(1337,18143552602118),(1338,11363716797751741530117),(1339,2031632),(1340,248),(1341,963869282814124084),(1342,1008923976355536948),(1343,1121506270793760822),(1344,2804103275731008749572),(1345,140754199961753),(1346,9187379370344166596662),(1347,106390194929471083827011657),(1348,8486326531056171548839),(1349,139103322169492),(1351,1474612),(1352,1144039664039944292),(1353,1376296),(1354,21810511878),(1355,1026943874704900191),(1356,136354475982943),(1357,1153060608599523460),(1358,999917328870596761),(1359,122060220588185),(1360,12987084341976450662417),(1361,140754200355017),(1362,1035883994488864772),(1363,61147084226914851044662286172356132868),(1364,11363716797751741489193),(1365,12101964889460054884359),(1366,1153061159563149418),(1367,1153058409106145304),(1368,1053967665653997668),(1369,10920940896786378424337),(1370,4685768992811240399326955795775620),(1371,2393611567964845825529315489890340),(1372,95669055742119),(1373,1062978720246833316),(1374,1053965466630742112),(1375,1062977070912282788),(1376,1053941277374930996),(1377,1035926878865449012),(1378,1053941275630002228),(1379,1835104),(1380,13245293733457739530290),(1381,125908847050947),(1382,6247269382985485545527061094907908),(1383,125908847050953),(1386,136904567234743),(1387,1657395038999347217),(1388,89468922835185321613008903),(1389,1062978720045236388),(1390,13171506757162901323826),(1392,115461049885321873817780318),(1393,136904701681889),(1394,15435874308),(1395,140754198904839),(1397,8781690634857772146863),(1400,99135164195684672134783001),(1401,1490998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1866953,get4 s1866953 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1866953 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8821a1c02b1139 0x1f1c3e1864f847e 0x1f840e5820903c2 0x1acc17583a90c82) (w 0xd140c883430c26 0x26fc2d885b30266 0x1534463846501da 0x1c7438d86fb1326)) (q (w 0x160c015818d0682 0x175c25684410a0a 0x162c1b985d9050e 0x1ec2076c5f30a5e) (w 0xc3403b80b3088e 0x943d4893502b6 0x18e40e18379004e 0x107434186490d9a))) (q (q (w 0x18d431880450c5a 0x2b5c2a985550322 0x196c38e88c70b66 0x641a286f90a9a) (w 0x18ac382870b1326 0x175c076848d126e 0x12b42c5852f06e6 0x17cc28285830882)) (q (w 0x1de56e8464808b 0x3b606880d50329 0x1341a982a70879 0x17142e481a701da) (w 0x2b744e540ed87da 0x1c6a0adc5870886 0x49c240418d8df2 0x120406c820a8323)))) (q (q (q (w 0x1320cac5c70b8a 0xc120f0c2810506 0xc52104c2c706b6 0xf2401a8a0307c6) (w 0x254418a420b85d2 0xecc4ed8490861b 0x2040fc43418b22 0x1321a2c2570687)) (q (w 0x271a1b9c5150a26 0x14ac44a4117822e 0xea62c8896886f3 0x10521d9c4d10b3d) (w 0x10762f483e386d6 0x18ae1918507064d 0x224a324c595114d 0x463af87590022))) (q (q (w 0xde6174844506f1 0x2232341c25d0b39 0x182c2e446cb8c1a 0x17f62fe89d28d9b) (w 0x266a373c3fd1339 0x56a390c52b088a 0x15dc2f3415b8972 0x1d7e12d88c48eb3)) (q (w 0x85a3b3c29f0871 0x9d4475476b8d36 0x161427c85b28edb 0x2cc329821689f3) (w 0x1dbe263859e8ca7 0x16023c1c0dd0139 0xddc2ad4787892e 0x199e33386808f13))))) (q (q (q (q (w 0x53a340c1b9029d 0x162c33e41b7836e 0x19e626386788f83 0x25aa3f1c6090b35) (w 0x100c1d847e9870e 0x181c2cc4849870e 0x2256201898690eb 0xe0a44fc5330bd1)) (q (w 0x22405846338c66 0x2286089889c8163 0x107a13ec60b04f9 0x4413e48c18802) (w 0x164016889284fb 0x114425440238046 0x1660698066805b 0x1724462c57903f1))) (q (q (w 0x9ec14f80d3019e 0x23ae0cb81849197 0xcca463c505118d 0x100c2eb43498692) (w 0x243e1ab82e4920b 0x13228cc0110a31 0x44451404d8022 0x84600882109147)) (q (w 0x280238bc0110e2d 0x443a449378022 0xce00880328e93 0xc249fc01114b5) (w 0x4401740318022 0x1460088050805f 0x2ad24b4c0111481 0x44076496b8022)))) (q (q (q (w 0xf5600883d481db 0x2a6a0cac0110329 0x443ea499b8022 0xdce00883728fab) (w 0x31a30dc0110c35 0x440f040c78022 0x214c2c987928023 0x4d404487f883c3)) (q (w 0x7842ca8213042a 0x268e02d89368f27 0xc8a4e3c52b1049 0x26a104c3270412) (w 0x15fc110822501c6 0x6400b84689397 0x5344e68526802f 0xd3416082c50952))) (q (q (w 0x7543a481d302fe 0x17a2234c1d708a2 0x16944efc53f0522 0xa4c2f54a018bfe) (w 0x128a516c411143f 0x11f40fe4a418286 0x17342bb85790742 0xa0c2e44a458b92)) (q (w 0x1e5a528c5a70a32 0x13252dc5830bf2 0x1212537c35901b2 0xf2436b4a8d889e) (w 0x95412b80369537 0x232449983ac956b 0x2b460d3804c875b 0x120424180d506ae)))))) (q (q (q (q (q (w 0x75422781fb03ee 0x7dc06a8ad095a7 0x162c2ec4ad183f6 0x8940db822295bb) (w 0x16542b883aa836f 0x15c627a84d88757 0x166a44fc5a9113d 0x9fc28c4adf8492)) (q (w 0x2ba6261852684ff 0x272576c0810739 0x2bbe06680cb00da 0x262257ac1330949) (w 0x1a4c4534af78da2 0xb0c48748a78dc6 0x2bee16182e495f3 0x119445487410b61))) (q (q (w 0x14c41ff85d688cb 0x1d3c37a4afd8b16 0x14142324aff915a 0x2c0627e846688cb) (w 0x2222581c2c90609 0x12fc2cd48898986 0x2c1e14785ea960b 0x2a261118a89044d)) (q (w 0x1cf2584c24b0b3d 0xb1401d473d85b6 0x9b408781f69617 0x13f4221896d08ce) (w 0x74c3274b0d8b06 0x239c3128098961f 0x2c4e00580849623 0x85a58ac3c70fd1)))) (q (q (q (w 0x17fc33a4b17839a 0x4f41104b198b4a 0x4b607f812c9637 0x4543ec88f30c45) (w 0x1dac3864b1d845a 0xeae1d58988963f 0x16ca590c1070299 0xbb2591c58504e2)) (q (w 0x94c0fd42ed8bea 0x9c427c4b258102 0x2c9e2fa85b089f3 0x18f2236c4bd08d9) (w 0x74410b463d8b4a 0x2cae00480849653 0x17124a1c3ff1285 0x23dc4ea4b2d8c12))) (q (q (w 0x2cbe144891c91ef 0x882598c2870bb1 0x25a2599c239051e 0x16c0af4969800a) (w 0x1c002874882bf 0x1b6c59ac05b0006 0x23ae07f88ea8db7 0x2c2a23ac47515f1)) (q (w 0x6c455c4af986c2 0x1b2622686c89573 0x2122016c5330059 0x14c456e48498b1a) (w 0xde6258837895bb 0x25f24f6c58313d9 0x1654533497d888a 0x45e2c3811694cf))))) (q (q (q (q (w 0x1db2463c583118d 0x16544f7476d8b0a 0x15c6221857093df 0x1e5a552c7811549) (w 0xb0c39e47978b0e 0x29ce02f8a728e7b 0xeb20abc59102ad 0x173c02043ad8b22)) (q (w 0x760ef801c8083 0x2c72232c58308c9 0x173c00d4b0b8b0e 0x26ae2fc89aa8037) (w 0x26a2390c5930e41 0x76c48649a98b0e 0x25f62c5897c921b 0x45a3bfc5870efd))) (q (q (w 0x12b4463411789fe 0x231e11789ee89ff 0x1024bdc5f712f5 0x173c00e404183be) (w 0x6e0a9801a803b 0x25a2390c4b30e41 0x22ea4b4c1b900b6 0x139c51849ef81c6)) (q (w 0x6ec2a04b1d89e6 0x2ce629d85e8966f 0x103c59dc5390bcd 0x2cfe0a08220967b) (w 0x208a5a0cac911f5 0x11044f549c7938e 0x16c00180c693d7 0x17ac4f785e6818f)))) (q (q (q (w 0x27dc4024b4380b6 0x2d160e8881893ef 0x57a5a3c2450441 0x1d2c2ee4b4986ce) (w 0x5044a54b4b8dc6 0xa240e8821a8283 0xb1616283328437 0x2b614982910159)) (q (w 0x252e41080451051 0xeea5a6c5311049 0x13042514b4f85ea 0x2d4e27b882496a3) (w 0xc0c5aac00b0135 0x297a5abc05300ae 0x2541144a5f823a 0x2d6e26384a296b3))) (q (q (w 0xed2162c3610589 0xf242c8837913b6 0x12d424849db85d2 0x17dc4bb4b5d826a) (w 0x22b43a7852f0b1a 0x28bc304894a92ef 0x208c4a7882b0b3a 0x1325afc2590ede)) (q (w 0x120c4bc8359034a 0x16c1708acf08fe 0x16c52885c496c3 0x2d8e0d9818494a3) (w 0x13bc27381b50309 0xc003802296cb 0xfbc0264b6780b6 0x5325b4c05b07d6))))))) (q (q (q (q (q (q (w 0x1b404c4b6b8372 0x218a5b7c8c316db 0x1cd42a94b718bf2 0x12944f784a296e7) (w 0x7fa4f7c05b044a 0x2625bac1a7034a 0x22bc10a4b778722 0x3ea47dc59311f6)) (q (w 0x2de621c843b06a2 0x26325bdc5850039 0x15842af852f0962 0x20c409a885e931b) (w 0x120c1ab8ad096fb 0x2dfe02d81270322 0x2e061ab83590741 0x24de02d89370a49))) (q (q (w 0xe72580c4431601 0x34406983430afe 0xff41d44b838102 0xbdc2534b85870e) (w 0x146602d8518894f 0x22ea026c05b0099 0x16c01c48bb80b6 0xde02d80368073)) (q (w 0x1c5a108c05b0421 0x16c003471780b6 0xe02d8002800f 0x25aa002c05b0009) (w 0x16c076496b80b6 0xf5602d83d481db 0x266a0cac05b0329 0x16c3ea499b80b6)))) (q (q (q (w 0xdce02d83728fab 0x4230dc05b0c35 0x16c13e401180b6 0x2b4e02d8ad284fb) (w 0x2ad2568c05b15a1 0x16c5374ab580b6 0x16e02d827e94df 0x9fe2c185851041)) (q (w 0x15ec026861b14c1 0x15dc2bd8520970f 0x15fc04181fc8a43 0xe5430d85ca9713) (w 0x15fc2bb81fd1712 0xa041418b868b97 0x14fc2f445cb8b96 0x128c2608302970f))) (q (q (w 0x10542f74b8b8952 0x102c14880048bdf 0x15dc3ac85e901ce 0x2e3e0918484971b) (w 0x1f2625187c90949 0x27e25c8c11b03ed 0x9fc33e4b938712 0x2e5e304899a972b)) (q (w 0x25be29889d912dd 0x1cca5ccc11d0905 0x42479c77f11e6 0x2e6e2e385c507ea) (w 0x186c23b80d50745 0x272c09e8030973b 0x1344124859e827b 0x92c12480369397))))) (q (q (q (q (w 0x3541ab804c973f 0x1325d0c9fb0cee 0x89213cc27904ee 0x6ac0344ba3828a) (w 0x52c14a8220974b 0x2ea609181fa974f 0x1a25d5cb690739 0x114c0174bad833a)) (q (w 0xb8c1cd4baf88aa 0x8ec59f4bb1809a 0xd3c1654b3f83a6 0x2e8a197c32f06da) (w 0x3a5d1c1d30476 0x3e0038003000a 0xbfc18080030065 0x74c11d8a109767))) (q (q (w 0x14dc29a80c6976b 0x2ece0028bb2976f 0x8e414580c70449 0x2ee6146815f03a6) (w 0xdac07381bb0009 0xc00386e49777 0xe073836b0376 0x2eba003c32907bd)) (q (w 0xbfc25446e5812a 0x2ef630a8630975f 0xc04146828b1765 0x222622488889767) (w 0xca001cbbb0005 0x2441134bbb85fe 0x129e29e84a6977f 0xe6a5e0c40b0bf9)))) (q (q (q (w 0x25e4042442b8856 0x7640284085873e 0x1ffc52188649787 0x11242608b60978b) (w 0x2f2608a8466978f 0x2f2e0ed81d90045 0x2f262b3855f1791 0x2f3622484c30945)) (q (w 0x7fa5e7c0811211 0x7545dd4bd1824a 0xb344e64bd383ae 0x7540eb803297ab) (w 0xd5413c4bd78b02 0x1b4434983aa97b3 0x2d062228b408757 0x2f6e1a783550879))) (q (q (w 0x182c38bc7d10e2d 0x2f7638887048fa3 0x9340ff4bdf89b6 0x28bc0324be1824e) (w 0x12c1424be3819a 0x15d427542858092 0x163c10d44eb89da 0x20e42ca88568437)) (q (w 0x2dc65b8888089db 0x20dc41a89ff1061 0x164441a4be5905a 0x164c4294be7905e) (w 0x21725f3cbe70b2a 0x16445064be98802 0x17cc2fc886697d7 0x21ac222886897db)))))) (q (q (q (q (q (w 0x162c506498b9316 0x2fbe52c87fa941b 0x219443b897706f1 0x2fc6442885910fa) (w 0x21425f9c4550b01 0x10044324be997d2 0x212a5fac88510b2 0x9545c84bf197e2)) (q (w 0x2fde2fa88629723 0x22025fcc24f0685 0x283442d4bf797ee 0xc641dd4beb97d6) (w 0x2ff611c81f697f7 0x2df44054bff84f2 0x3006222848e96fb 0x207441283791035))) (q (q (w 0x9c45854c039046 0x21f44b788769617 0x17d44154c05910a 0x2fdc4414c07903e) (w 0x20ac4bb8c0297ef 0x25de411881d103e 0x2ffc041811f0099 0x163c41a4c0383b2)) (q (w 0x6c4134c098b16 0x6ec0d984e88037 0x2b744ca89649817 0x2034434886b1066) (w 0x303627a887c95bb 0x21ba580c5831601 0x209a606ca31181a 0x276a607c8810b0a)))) (q (q (q (w 0x21643ff883b0112 0x276e425887d10ee 0x302441e859310f1 0x292e52588849823) (w 0x2192609ca310b65 0x30565f688850bee 0x220a60bc58d10ad 0x305c4414c198be6)) (q (w 0x306e09a819a982f 0x26a60ec2bf0605 0xe744688aed00fa 0x25417d8032983f) (w 0x30861de89cf018e 0x308e43785871051 0x1cb20abc1570e99 0x265c2ee4c258472))) (q (q (w 0x2d344114c27918e 0x308e13f8c22969b 0x74c0fd4c298cfa 0x22142c588769857) (w 0x30be27b887e985b 0x2022618cb7b1039 0x1d9a0f0c82f03c2 0x2b0441547678542)) (q (w 0x30ce00e88289583 0x30644404c35910a 0x220c00d88129833 0x1ae035836c8037) (w 0x189211ac2350ded 0x160c440436d8c12 0x15c14c486d90da 0x30960e98c248533))))) (q (q (q (q (w 0x2ffa61bc1d10e41 0xa8421d4bff83a6 0x6ec2f342a1853e 0x2f8613c8be09873) (w 0x7f214cc0550531 0x263261dc0d701b2 0x75c49f4c3d85d2 0x30c442d4c3f83aa)) (q (w 0x206c61e881c9883 0x1ffa61ec82b1046 0x2164414883b118e 0x311612881f89887) (w 0x311e297852d10e5 0x27b2624c1151051 0x21fc4428a4b111e 0x1e0c064488f90e2))) (q (q (w 0x20ea397c0cd0e5e 0x51c06347838512 0x51e1118221005e 0x13ba525c1cf1689) (w 0x24fa0c1c4590306 0x19f25a2c3bf00da 0x4940fb4bf797ee 0x31362828b229897)) (q (w 0x15125e1c1db1785 0x291c41a4c4f80a6 0x13ba629c52f18a3 0x7ea62ac4e7036a) (w 0x1b40174c57849a 0x2a8655087d298b3 0x316e430819b10bd 0x317641683a91069)))) (q (q (q (w 0x63e2ad818f0aa5 0x317e42a89890ff5 0x318642989890ff1 0x318e42f86431081) (w 0x31960e9823b03ed 0x1c8a629cc530bad 0x744124c6784ca 0x31ae1b3803a98d3)) (q (w 0x31b611080bb0451 0x1cb2637cbcb0b01 0x8fc61585810206 0x4042c04c7183a6) (w 0x2c2e2828b0a8203 0x31ce41585850cf9 0x31d6401899f1031 0x1232639cc731109))) (q (q (w 0x207c41289ff0e06 0x157c2c2881b1046 0x266444c47038ac2 0x14bc118828913ff) (w 0x200c3f68819026a 0x266263bcb7b1046 0x4d42978899045a 0x2054414883b0f06)) (q (w 0x2b724ccca4b10ee 0x6da56ec8330512 0x52c1104c7998b2 0x31f61198a5a98f7) (w 0x22122a2cc550a89 0x312440a4c7f8a5a 0x32062f988789893 0x12a2641c1cd0e41)))))))) (q (q (q (q (q (q (q (w 0x2872642c36706d6 0x160250ec9870a5a 0x15e40a04c8788e2 0x15e411d81f88283) (w 0x29243ec88109913 0x322c52488249917 0x322e2fc885c9493 0x19f2646c36b0a85)) (q (w 0x9440fb4c8f8b1a 0xae42cb82b29923 0x124c17488469927 0x4d46004c959802) (w 0x20244298855105e 0x326606e8b78992f 0xbe226844f005d 0x202c43089651061))) (q (q (w 0x14c629889dc92cb 0x10de21a82ad086d 0x277642582e910b1 0x9aa64dc71109b1) (w 0x2b4264ec271039e 0x31e223cc4790a26 0x12140fd844d089e 0x2ee41114c7983a6)) (q (w 0x2541788032993f 0x328e08a8b009943 0x1242096c1970259 0x51a0cbc02b0052) (w 0xbd41788bb9121a 0x1ee20a3c23903a6 0xba418a450f8a1e 0x1ee6031805d0f9e)))) (q (q (q (w 0x10a258dc1d91635 0x207a214c06300be 0x73c40e4ca5839e 0x9340928172994f) (w 0x86634d82189953 0x7e2655c04510b1 0x2fe2067c0cf01a2 0x3465e78aed17b2)) (q (w 0x2f3c06882d5187d 0x3340b881fe81a3 0x1ee43e54bd984a6 0x23ac2424c3f8fb6) (w 0x93408d81fe995b 0x29362228a4c995f 0x287a658c2051599 0x14c2a04a1f8c0a))) (q (q (w 0x14ac429454180aa 0x215432487fa9967 0x14740908484996b 0x32de45e87188a3b) (w 0x22465cc231042d 0x32f611688269977 0x2625a6cb4d1055 0x15345864cbf8016)) (q (w 0x115c62c4b0d8df2 0x74c6388581036e 0x258a22bc23f147e 0x1b624b1c58b05d2) (w 0x280c04482310432 0x20412b872e8433 0x28fe5b985b08e5f 0x12325b9cc590e59))))) (q (q (q (q (w 0x53c327430d861a 0x193e0e98053051a 0x11be239846f18f1 0x11ce623852b10fd) (w 0x149a20bc44f082d 0x1546274c7986b2 0x33062978870989f 0x2082661c52f1109)) (q (w 0x2b243214cc596f6 0x1f063e0882a9593 0x331e11682330fdd 0x2f9c64b88af03c1) (w 0x332e04a81b69993 0x333641084f51049 0x167a667c2331001 0x68c0264cd184ba))) (q (q (w 0x217c022886699a7 0x13ba66ac86510ba 0x332266bcc5511d6 0x332642988090966) (w 0x166a66cc3770cbd 0x183c4d54cdb8c06 0x337647682689357 0x201a569c12315a5)) (q (w 0x5e266fc4b10966 0x31960938c650556 0x30ce4428c2d1865 0x32861de8ca10775) (w 0x2aea630cc611069 0x69c5374ce18a22 0xd26160834894df 0x2832001c5e50005)))) (q (q (q (w 0x7545d44a0d8b9e 0x50614581409753 0x25aa28ec44f0a39 0xa94465496b8296) (w 0x1a9e2c786a69197 0x2e1259ec5a91679 0x113c52f4b85878a 0x24de1ac893694bf)) (q (w 0x2d3a5a8c44916a1 0x11544c04b4f8712 0x69e0d38ba09303 0x2e425c6c6051719) (w 0x12242394b9183aa 0x2e860e38ca888e7 0x286250fc40d143d 0xe240684a198b16))) (q (q (w 0x13e60e784f881a3 0x2d9a4a1c5f51285 0x164c5ae4005800a 0x190e2c8864296bb) (w 0x306a2e1c5c31739 0x164c4cf4b678b26 0x143e2c1850e933f 0x82a3d3c27f0f4d)) (q (w 0x17dc236420b896a 0x25be2c5896e88db 0x30825cec38117c5 0x303c5fb4be38712) (w 0x306e2c88c9497ef 0x332a237c44908dd 0x2f9c64b4c2183b6 0x258e1e28962992b)))))) (q (q (q (q (q (w 0x319210cc5950431 0x16344ad4c658472 0x2e565f68b9492b7 0x2b224cccc091331) (w 0x302463b4ac98b22 0x24062c7890098ef 0xdc2553cad7154d 0xd3416243718bf2)) (q (w 0x2cd40d984f11816 0x17a4073815f0952 0x18042f384510816 0x8420d9c5330b52) (w 0x1f4630587d1128a 0x29424a2c1db16b1 0x29bc0d34a518b4e 0x2cd62598b66834f))) (q (q (w 0x3082237c47108dd 0x181c0764b598012 0x2d9e1a981c881db 0x776005800d03b9) (w 0x20f256fc4d115bd 0x291a610c8011312 0xa4459c42038406 0x325e2798c9a9673)) (q (w 0x3e42a8b39001d 0x21fa64dc5f310b5 0x2882654c8710a22 0x2d1c5254a2184b2) (w 0x6ac0a84b478396 0x49c569817902ea 0x332e349821682a3 0x3342655ccab10a1)))) (q (q (q (w 0xba45214ce389a2 0x1e2625887889487 0x2dfe266825516fd 0x339602480470a49) (w 0x1bd2673c25b0701 0x892674c8711982 0x13d441b4ceb82be 0x12f44224ced9066)) (q (w 0x54266fccdf101e 0x722677c4cd04aa 0xc961928323069e 0x2592063c097018d) (w 0x259642f880b096a 0x24c1258ceb0331 0x30166168c0499d7 0x2272010c77d0041))) (q (q (w 0x33c63c287af0fbe 0x205441d81351809 0x252c4154cf390ee 0x974517494b9046) (w 0x120c0d2847e99eb 0x1fe402287f699ef 0x32ae655885299f3 0x2bba5eecbdd09b1)) (q (w 0x1b4207cc25b01f2 0x344fe4aef8e22 0x33f609a89fe99f7 0x10ea67cccf90ffd) (w 0xda42524cff86b6 0xd842504d018946 0x25a4250436186ca 0x2af44334d03894a))))) (q (q (q (q (w 0x12840dc8542957b 0x7344194d05894a 0x25ec4234d079042 0x2442684c83f1082) (w 0xcc2524d0b8c12 0x6ec2a140338062 0x343612d872a8377 0x343e404877f10a9)) (q (w 0x211a558cab110e1 0xc041dd4d118a5a 0x20f446388009a27 0x1fda68ac85b1056) (w 0x20844288833118e 0x6c40da84a29a2f 0xd9c1b584a0836b 0x346e12b872a9a33))) (q (q (w 0x284268ec53709e1 0x347e0a2824913de 0x2902690c3031a05 0x2c7c5ae4a418a6e) (w 0x164409a82310112 0x9145444b5d85d2 0x12cc5214d23851e 0x15b45014a43878e)) (q (w 0xfc2692cb5d05d2 0x1fd21f8c6f906ee 0x11d42784a5994b2 0x160c42844758dbe) (w 0x1b4c1d58a669a4f 0xe7a1d5c73f0a9a 0x14144194d2980f2 0x34b62258b609a57)))) (q (q (q (w 0x2fca459c1d91165 0x9c443b4bf383b2 0x2040ff4d2f9046 0x13dc5ee83789a63) (w 0x266a5eec4450a56 0xbcc1654d338bfe 0x21f4221886e9a6b 0x136445f8c129a6f)) (q (w 0x13042248cf6917f 0x1be03780229a73 0x21da267c4cf1731 0x20525ccc86f129a) (w 0x26443df4d3b8a0a 0x1a4c58b4d3d8f86 0x207c3bf880a9a7f 0x2e9a6a0c86110ba))) (q (q (w 0x1e525d3c23f03a6 0xc0c2544d438886 0x2e2e2248b8a9a8b 0x1cb25e6c1451799) (w 0x4d40b24d4788aa 0x352e082814c9a93 0x353643b89491045 0x5244bf85970441)) (q (w 0x25fe26389848b2f 0x28aa4c2c44917ad 0x140c3184bd79872 0x2bb441345018a02) (w 0x62c317479f8f3e 0x354622485809a9f 0x48c5b2834b0099 0x112c1b984850252))))))) (q (q (q (q (q (q (w 0x15c02985ee9aa7 0x13c4085817f16c6 0x2c8c40c410b8b52 0x2d8e2bf8aca8bdf) (w 0x62c09c86670385 0x62e12e876e8273 0x70e13d86090b8d 0x20c12b8b830199)) (q (w 0x1dbe1288a688ccf 0x2e0e1af836b0875 0x15d4508814513dd 0x32ac42d4a118af2) (w 0x9e45e8804c9957 0x15f42bf82ca97a3 0x355e07284149aab 0x11446acc4c71a3d))) (q (q (w 0x167c0b482a89ab7 0x92c1a28a83164a 0x29bc5cd416983a6 0x13fc55688849abb) (w 0x7a26afc1150efe 0x19a458b81630146 0x1bdc380889b0c52 0x43c0f140a3839a)) (q (w 0xe8c2bd80730906 0x1320f1c2e1159e 0x24cc5c24d618252 0xa940cc4d638d72) (w 0xe3469441998116 0x213449e87d89a53 0x221455182750a0a 0x1e3c6af8aad10f2)))) (q (q (q (w 0x1dfc25c87e70f6e 0x1824399888484eb 0x97c08a81e504ea 0x77c34486fb102e) (w 0x8bc0e682010b0e 0x165458a425f9002 0x31ac1df42758112 0x1b4005893d9186)) (q (w 0x2ab61c4839f010a 0xe7400583f505c9 0x273a58acb6d0132 0x1540728c6b86fe) (w 0x35961c48b151abf 0x359405cc0b91185 0x131c12a8249155a 0x16642ce8683099a))) (q (q (w 0x2e26b2c3891442 0x312c02640b98712 0x35a66af8b6c9acf 0xefc1dd80e51629) (w 0x4dc3534b158712 0x35ae1ff80a4826f 0x20c26b2c6091ac9 0x330c2eb4d6d87fe)) (q (w 0x1545b64d6f910a 0x1a9a1bfc0b906fe 0x2d26b8c74d0d2a 0xf9442c4d738cba) (w 0x35de0718b0e9aeb 0x22126bacd75109d 0x2244194d7994ca 0x158c2c183b10fee))))) (q (q (q (q (w 0x35f61ff88849af7 0xfe26bfc2750fed 0xd541fc4d81808e 0x199c5e78aed1b07) (w 0x2bfc3214d858712 0x100c1c3895a95ff 0x256a6c4c3c91b0f 0xf1457f84010ada)) (q (w 0x362e29785f90962 0x2d8a521cd631485 0x160449f82db1aa6 0x24fe1c4893b082e) (w 0xe7c5b1c2e307f1 0x12126a9c38913f6 0xe2c16d83a114de 0x36363068a209ac7))) (q (q (w 0x31a6c7c249145d 0xcc0ec895514be 0x11246808bcd128a 0x222417f81450986) (w 0x25165b584a4818f 0x74c5d186e51a3d 0x18246c246e5898e 0x2dae27d895694bf)) (q (w 0x2e8e1dc80e51a05 0x27ea1bec3eb06f9 0xe72681c39f06aa 0x19ec4244d9187da) (w 0x263c58b4d938d32 0x8b40e680891a4a 0x185c2804d25826a 0x89e14782268a03)))) (q (q (q (w 0x1634424840302b1 0x36562c3801c82b3 0xec407483fb16f1 0x365e32d867b016a) (w 0x27d62c889f50925 0x231a6ccc5a90bcd 0x13d44234d939b26 0x101c5eb4d9b9086)) (q (w 0x160c282898297af 0x28b40024d9d8bf2 0x28b63018b39167a 0xb1e3e482c70949) (w 0x2714536ca6d0649 0x14624e2c2f9098a 0x8fc0fc4b3d8106 0x36861ab839a9b3f))) (q (q (w 0x1f526d1c2511205 0xfce2d385c907e6 0x17a214bc2970009 0xd540ca4da58b52) (w 0x14442d385c508fe 0x15ec4f441958896 0xc9c2188acf0746 0xe041708777156a)) (q (w 0x18342d049e98996 0x14c620185308b43 0x2ce4002840b1675 0x2b2255aca1f0c02) (w 0xa7c2f64acf870e 0x16642ce8b790932 0x15dc3008d130776 0xf9451f4b3b880e)))))) (q (q (q (q (q (w 0x336a6d3c3770bf2 0x131c00e4cdb899a 0xa458b87a09b53 0x103c0024dab804e) (w 0xe14485440f8822 0xef61e083bd05ce 0x38c11282ff1785 0x31c0a288891176)) (q (w 0x23b442440c7979a 0x21c665414591ba 0x2e00580849113 0xe7416e80830099) (w 0x20ba46ec5770736 0x18144ef490b83a2 0x21bc25c88149787 0x1ad630186b49997))) (q (q (w 0x19863b087bb0cc1 0x11043fd81b30ff1 0xd5c1d14dad8886 0x3bc28c8bd118f2) (w 0x1d226d7c24d16ea 0xe8408d838d0716 0x149c234835718ae 0x9345ba845118f2)) (q (w 0xcc40bf47498986 0x1bf465781d70046 0x1429a874900b6 0x5fe2618daf049a) (w 0x15fc25480eb0741 0x114428b89a30dfa 0xe246a2451796ea 0x149c1ab83a10716)))) (q (q (q (w 0x14dc0a1851718f2 0x9345ba845100ae 0x14228bc4c30992 0x15fc1c58c570236) (w 0x137c1d080051276 0x149c3a483570a6a 0x9345ba845118f2 0x36a028c5170986)) (q (w 0x14428c805b1346 0x9345ba851702fe 0x25a407780da80a3 0xafc23a84a50a6a) (w 0x8c47583a105aa 0x7fc657857f03ae 0x146402d89a30dfa 0x2dd422885a70a22))) (q (q (w 0x149a02dc051049a 0x36e1268b7517c2 0xe2c62b811b0065 0x36a077c57f071a) (w 0x3bc520805b1702 0x5d2028c45100a2 0xb2c69a849f0072 0x15fc025834d08d2)) (q (w 0x1afa02dc4511482 0xd5c16a804d0072 0x3be27084a081b7 0x5e401c82f31a6a) (w 0x36c02d804d038e 0x1f4228824d0066 0x15fc04185190102 0x16e02881f103aa))))) (q (q (q (q (w 0x220c2d884030405 0x273c440883910ae 0x287c1598c1901ce 0x5d61f083f901e6) (w 0x215c20183870fb9 0x5fe44187fd1072 0x5d40f8c57f0735 0xc46aa8331000a)) (q (w 0x71c5d08143093a 0x1464026803910da 0x13cc02880830102 0x74c0ea8579049a) (w 0x130c26384c903ae 0x29744e9403184f2 0x15fc2be85ff066a 0xad430580668287))) (q (q (w 0xcd402a82990566 0x127424d8d550286 0x71c04080391742 0x2824291802317a2) (w 0x93413c80310a3e 0x13240eb81d303aa 0xd640f840318986 0x2e82018c0310287)) (q (w 0x14424d80810072 0xb9428f8ae90e7a 0x5d626484c306ae 0x5fa028cb3d00a1) (w 0x2c542f8860b0f3e 0x2041cc8b190cea 0x5d40288a0917a2 0x130c018835701d6)))) (q (q (q (w 0x9340ef84c9098e 0xc60e985790afe 0x2f440d2808101b5 0xb6c1ab8a090a46) (w 0xd8419a4051849a 0x71c0bc80391a6a 0x2f440d280810a46 0x273450481430a46)) (q (w 0xcc2bf824d00a2 0x16c0eb81d50afa 0x9e46b340318062 0xe6a019c24d14d2) (w 0xd5c1ac80518716 0x16e01180310066 0x7e40fb807d0236 0x5fa06dc031049a))) (q (q (w 0x14401141439832 0x1f41c683a080a3 0x28ec44f814282eb 0x5cc21b82ab0536) (w 0x13241818039190a 0xe2409e84a30952 0x138c2728b5b0b02 0x1154592810d0a3e)) (q (w 0x16c006813f0236 0x27341a9824d01b6 0xcc1ab835902ea 0x182448b405b8062) (w 0x7dc08d805081b7 0xd640ba805b04f6 0x934018803306ae 0x14607383c28063))))))))) (q (q (q (q (q (q (q (q (w 0x8a02dc2891ad9 0x34042a1413d871e 0x1440af413f8946 0x2162028cbbb0952) (w 0x5c3be41438806 0x21c41ff885c802f 0xd3416280ee82bf 0x14b43fd40ef88a2)) (q (w 0xb8c02641739002 0x5d6240847f0252 0xeea0bccb691761 0x133a0bfc3bf1746) (w 0xe2c011857b05c2 0xc744c141a5871a 0x1a5450d41c787ca 0x297c3fa41f18b16))) (q (q (w 0x54c03281f10462 0x267c2b7888d0612 0x12f442f88671326 0x80e5308bfe83e3) (w 0xb2c1dd83310831 0x11ec3278023071e 0x11e417382030246 0x162c3bd8c5b0926)) (q (w 0x11bc0e9885f10ce 0x80e25f825116b2 0xe3c17d8a5d0775 0x7e4091847b18b2) (w 0x8841548bb903ee 0x11bc1018133044a 0x22340f8883103a6 0x237c433877b04a2)))) (q (q (q (w 0x12fc0a984bd1326 0x33e067806683e3 0x2b42101c5a91459 0x1124466848106ae) (w 0xbc16d8482849b 0x9340db806d18b2 0xbe56981d31856 0x212126cd6f10ed)) (q (w 0x1bc4052406d80da 0xa6e38f841e810b 0x17ac5c384110009 0x28242e342ab923e) (w 0xc762978904858b 0x212c42180451089 0xd5e3048598866b 0x1d8c5c2436189a2))) (q (q (w 0xf0e12d859e871f 0x10461808d19139d 0xe7221bc25712bd 0x4f206cc07f01b2) (w 0xd34199413d8722 0x267a234c4e909e2 0x1a444524475915e 0x11e611681cd126a)) (q (w 0x12943e48c1d19f5 0x283c639449f9a02 0x17c42d6824504b2 0x1482261c1df0b32) (w 0x335c394834906ca 0x112c2888ce108fe 0xd9427444c98aee 0x120466b87290692))))) (q (q (q (q (w 0x130a267c44b08fe 0x22141c4859f0e12 0x130e47c81df0992 0x35e2264c259145d) (w 0x17c411986330c1a 0x43c26488170b32 0x137e2d6844b0902 0x137e26f83c31001)) (q (w 0x137c44285a7099d 0x79a26fc4c903be 0x1396039807f199e 0xf0c40083cb13a9) (w 0xe745b4886706ee 0x1cfc34486bd09ca 0x9c459184bd059a 0x145444289790b0a))) (q (q (w 0x137c2798ca906e6 0x16642f884c9102e 0x21340e7845d09aa 0x1b9a261c4c31a5a) (w 0x35e44c184df935e 0x2efa272c88510ce 0x26544824247848e 0x145e2b0855f0c86)) (q (w 0x1a2206c40d0009 0x1a615b82bd035a 0x75c5b282c10045 0x263c13a42c18af2) (w 0x147e30489068a33 0xf02290c747130d 0x15041f145239176 0x16942fd85eb0bd2)))) (q (q (q (w 0x66e505819a8a4f 0x11b229bc5a50fa1 0x10322a1c97b0e8e 0x1ec011440d8816) (w 0x13ec0be84da80f7 0x75c011417d8ac2 0x113c09544db83aa 0x22451e82748c17)) (q (w 0x28a41af83248c67 0xd7e26589a105f2 0xeec1e0805516ed 0x1a9a192ca6d064a) (w 0x262411886d90d36 0x26544cf46918112 0xb1614182c48d7f 0xb0237ec03514e5))) (q (q (w 0x251425042c183aa 0x1cf62968a048e3f 0x88c49680dd019d 0xa4c002474983a6) (w 0x273a3cfc5eb0ec7 0xdb440a47dd8932 0x1ff242bc5f90ffb 0x202c20388170be6)) (q (w 0x2c541cd47fd90ae 0x240c122838907da 0x101c40b85f3102a 0x1f743fe8499098a) (w 0x20542d282aa8ffb 0x17dc2fc88170006 0x17c43ee87fd1016 0x247c3b182aa8007)))))) (q (q (q (q (q (w 0x205c40a85a513be 0xaae2f885f70bf2 0x21d420387dd0bf9 0x2a2a2fec2ab1016) (w 0x1f765bc80f316de 0xb3452482890469 0xfec1c483ed0736 0x163c27a852d0fba)) (q (w 0x200c40288110b0e 0x1b2c312892f04fa 0x23c440685fd102e 0xaac4058aa30c4e) (w 0xe4458842358be2 0xc042028d130782 0x202c2f8823500aa 0xc2f342358556))) (q (q (w 0x205c20385991676 0x189c11a88150be6 0x17c455182ab1016 0x1d6424c83c08007) (w 0x8d60478601080e 0xbe444b836b02fd 0x39c4e942ab898a 0x2b1441043c18bd2)) (q (w 0x204434887fa880b 0xa2432445fd906e 0x1ff63c08ae48fbb 0x216a42bc98b0dc5) (w 0x2db41cf4867870e 0xeec1df8b1501ca 0x1dc43d188929107 0xa3454448978f96)))) (q (q (q (w 0x53a048c0050122 0x23ae04d81b90012 0x205a48bcb5d1039 0x2d3454d491f8806) (w 0x2182496c7ed103a 0x167249dc99b0bee 0x320c41840ed81da 0x217c430881f1016)) (q (w 0x2e345888522928b 0x15dc50f86a9080e 0xe463018391027a 0x2002291c4f71b4d) (w 0x15ec6ac46a999f2 0x37c5bc495f8afe 0x266e640887692d3 0x154079840916f1))) (q (q (w 0x26be2c7801c9343 0x273640187211049 0x277e21389bd1311 0x21543fd85191969) (w 0x221e12a88869437 0x20ac438815b102d 0x37c02c4a2d90fe 0x4c251dc2bd056a)) (q (w 0x4c633c8177033a 0x28441d98bf30072 0x19c233cc4c70492 0xff441742ab8556) (w 0x92409846719062 0xa8c5da4131898e 0xb9c4e7417782ee 0xa8e50c897d07f6))))) (q (q (q (q (w 0x25f643885831109 0x215250ccd2710b1 0x2184439884715fe 0x13dc2c28a3e947b) (w 0x2eec1dc8954947f 0x7640ed80508773 0x2a740738ceb1176 0xee2028c88b0602)) (q (w 0x15f467541db921a 0xc040ed80e700a2 0x1461258a9d1116 0x1442bf83110279) (w 0x26ca028c24b0126 0x95c5768a5f0866 0xc462fd859883b7 0xee60e68115156d))) (q (q (w 0x10ce2e483f70fa9 0x2e2211c4230e99 0x2f3c04e47d58126 0x95c4d980dd1a52) (w 0x76c4ae488b886e 0x334c0fd41db8712 0x1cbc0eb82e30686 0x37444581db013a)) (q (w 0x19433389b3086e 0x1320ebc08104ae 0x21c58b44378cce 0x22ee16c82ca8ccf) (w 0x2eb2486c3f70c35 0x4240db41ad835a 0x20aa4aac57d044a 0x2dec3f64a418986)))) (q (q (q (w 0x29863c18c429493 0x221461a858d10b1 0x30d42c7883a94db 0x6b415b4a73910a) (w 0x1a443ff41ad857a 0x221441d8859102a 0x2ade1ff880a9513 0x25e2562c255145d)) (q (w 0x2b961c4859908ee 0x15fc0ff847d12f1 0x20c3b7825104f2 0x1032574c3730a26) (w 0x16a42f585e90a76 0x180c0344b118c02 0x16a455a406984a2 0xea404487f0962b))) (q (q (w 0x2f9c6308c5d0762 0x2d3664e881a967b 0x1fb42fc83e50149 0x1bb45a68c9d103e) (w 0x2cf436886d30d42 0x20fc2fc8cd8969b 0x2d34427881d1aea 0x1cc1f083a2969b)) (q (w 0x1a243a281e70b72 0x327413886a30d4a 0xf1c40e46a38b0a 0x11dc351881f0fda) (w 0x2d344a785990456 0x1a8e525877709e6 0x21643ff8d251095 0x20a443b883b102a))))))) (q (q (q (q (q (q (w 0x16040bd83850d46 0xfec1b1810b09e2 0xa4c00285390bce 0x112c14386dd1672) (w 0x16a457485150a22 0x2b945f38777162a 0xf144fa410b86e6 0x212c1748135070e)) (q (w 0x20ec40a886510b2 0x1fc06246a390ee 0xf141e487f5018b 0x2df42fc89708d4b) (w 0xba41d689f50e32 0x1d162c28da6875b 0x1a941d6882310be 0x4d41d585b2875b))) (q (q (w 0x9c411685f9078e 0x1fc441688070b0a 0xeae422881b1082 0x1941d583870759) (w 0x20743a2883e8757 0x1a8c06283ab109e 0x14e41f18d5701c2 0x17ac2f483fb0a52)) (q (w 0x2b940328cdf0216 0xdcc28884f30eee 0x180c58a85a915d2 0x1ce44718c9c818b) (w 0xeae30188e68217 0x1cd44ba40c5818a 0x17ac29c8762875b 0x16a43018b390bce)))) (q (q (q (w 0x7341168cfc87c7 0xfbc07b87528d47 0xa242f743ef8c1a 0x234c02d8c528bdf) (w 0x31cc4cc85ef0e72 0x144c27983ef182a 0x30442888ae906e6 0xdc104405b818a)) (q (w 0xb846968ce70712 0x16e02d85ef8996 0x1a962f8860d0cf9 0x30546088ae90cf9) (w 0x31d239ac0c50a22 0x20ac4118ac30e0e 0x2ba439a85610b0a 0x305466f805b1822))) (q (q (w 0x1a8a39ac0c50a22 0x21dc41d88151986 0x305439a88851052 0x314608851115d2) (w 0xdcc28983ef00b6 0x132c261405b8bde 0x17c430684e48987 0x1444442882b0b0a)) (q (w 0xe2442d88e709e6 0xdcc520847712f2 0x2ba441584c3109a 0xfba261c05b018a) (w 0xfbe2f88c150eee 0x175a351cbeb0cf9 0x207c1ff89710e8e 0x157c2c28ac31036))))) (q (q (q (q (w 0x25e423b859e8e6b 0x1cd435147458712 0x145c42c46a399be 0x330c619884b0e6b) (w 0x337c3a286a310ee 0x13cc122892f0bde 0x16c1f784c315d2 0x14442898373018a)) (q (w 0x1ffc6c4885880b7 0x31644288771096 0x20721f7c4c900b5 0x17c448344c3870e) (w 0x30b46be824c8a23 0x21941fe8858849b 0x1a8e3a389708bdf 0x26a04ec0090139))) (q (q (w 0x2404c409b8012 0x2661c680228013 0x8a038c0710045 0x254011407980f2) (w 0x8e03e8022812b 0x2b2a03ec38b0131 0x4f465040998716 0x1d162c68904871b)) (q (w 0x2d120eac1d5110d 0x164c6924763827a 0x22562c68894910f 0x11e2452c5931149) (w 0x7443ee44798b26 0xbb62c782ec8fbb 0xc72288c51116e1 0x136c5b9431d8b16)))) (q (q (q (w 0x165e0ec859691c7 0x27fa482cc9b1881 0x111429849f58b1e 0x277e1e389de8a63) (w 0x28a4ffc3a51679 0x161c1dc40a38462 0x22fe26a88be8773 0x217a496c92d1045)) (q (w 0x2192520c4bf14ae 0x1f42c04acb86ee 0x17ec2d285e895cb 0x25c42af852095d3) (w 0x13dc29683ff1b4e 0x2cf60728bb68a43 0x2932114cb570451 0x42c5914b4587ba))) (q (q (w 0xe741fb85aa8217 0x15dc2ba81750106 0x2d5e1b98174969b 0x1f25acc40d0bd5) (w 0x2db22e5c5cb0246 0xc6c1cf843b01ba 0x101c30083bb17f6 0x2d6e1c488e5011e)) (q (w 0x2ab25b7c4db03f9 0x35745284b73859a 0x27045c244338866 0x169407649c187fa) (w 0x2d0c4e74a518c02 0x2dd64de8b849687 0x8a5bbc3e51381 0x12c3054b81889a)))))) (q (q (q (q (q (w 0x2d9c0e4820d090e 0x132c10641c985c2 0x22942b7899e890f 0x2d9e5e58d5a8c17) (w 0x4aa4d8c9b10e01 0x14a42eb412b81fa 0x150e27b8542970b 0x23445c6c0e30135)) (q (w 0x114c0114ba18442 0x2e8e0e98bf30b02 0x8fc0e981491741 0x23440718b549743) (w 0x2ec611f81d30442 0x1944d9c2ad1365 0x74c0c58a83068a 0x75a1a2c23f0e56))) (q (q (w 0xa3c44f4bb59a36 0xc9c17b81c8976f 0x2eee25f82e10646 0xda5dfc60701d9) (w 0xd7e1c0835f04b2 0x183419288fd006d 0x1682192caa305f2 0x92406345a1848a)) (q (w 0x2f863728678818f 0x2a8a4d6c4c51359 0x27bc1104bf38c0e 0x2fee20685ec93df) (w 0x1260ec1d3193d 0x82615c28b051a 0x21aa27ec50309fa 0x1f5c3be87ab0a02)))) (q (q (q (w 0x30b61f589fa8a03 0x5aa619c99704d1 0x25400282fb05b2 0x90446d8b1b012e) (w 0xcc0a085770aea 0x114c254414183a6 0x5ae4c08095043e 0xd0a10fc58d144d)) (q (w 0xd5457d423d847a 0x26061fd89ce8483 0x1ebc3ef87851125 0x1d1e3a387449127) (w 0x289e2e78a911989 0x202437d84b91791 0x74591858d0e7e 0x24bc6144a918a0a))) (q (q (w 0x289c548881d0b1a 0x289e61185cf14da 0x25c408985d106e1 0x26b42b3881b08ce) (w 0x1da46118c29103e 0x173c4a587c30f3a 0x208440184b90a0a 0x1d044e8873f0df6)) (q (w 0x1fb449787430de2 0x44e2e7894b00a2 0x16741c4822b1201 0x163c1448c290c1a) (w 0x173c0898a4b1032 0x1e9a089c8270a9a 0x1da4089850f0276 0x44e41087c30f3a))))) (q (q (q (q (w 0x2baa09dc4d111c9 0x8a6125814b0452 0x1bdc16788a11601 0x20642ca863f00ee) (w 0x15d42bc82291496 0x14fc1c38291170e 0x1da4203840d103a 0x206c41287c30f3a)) (q (w 0x20842ce84ab1546 0x200c0d98405199a 0x189c13f88e5098e 0x96426942298c02) (w 0x18042ce88e51143 0x2a463af8b5a94db 0x242e4858721105d 0x2bae3008b8716b1))) (q (q (w 0x206257dc49b0441 0x2d6666387ed0462 0x345a453c595114d 0xf841dd85b9046e) (w 0x1d7c150876706b6 0x21bc60682710b3a 0x18044f987591846 0xa3c14386cb1042)) (q (w 0x10341f18293000a 0xa7c4a747678522 0xa4c00287671706 0x20323b3c6010522) (w 0x96441983870e42 0xeac61181cf10a2 0x16941dd88690b3a 0x17ac1b4853d0aee)))) (q (q (q (w 0x180402b840b17f6 0x2c4443586cb1042 0xf5c26c4b878ece 0x1534388826f0b72) (w 0x262c2c9899f0e0a 0x12620c86b10d2 0x14fc621cb7901e6 0x14041388c411546)) (q (w 0x16942f18c2310de 0x2e1c3b38b111042 0x341c47284ab0a52 0x20341d588330d96) (w 0x3106300859d04b2 0x22409a8b1f133d 0x21445f388691316 0x20346208a2b15d6))) (q (q (w 0x9643fb8d071066 0x1d7c1d584ab0456 0x1b2c30088e50b3a 0x28ae29487671622) (w 0x21a442b81351a7d 0x2aa41f3863090af 0x1a3430bc6170b72 0xd41e48d970e86)) (q (w 0x165442b8aa31086 0x1fdc419880d0112 0xeac1c3822b04b2 0x2144280859d0ebe) (w 0x308c43781cf04e2 0x28ac2f68ae9080e 0x20843b38b11170e 0x1f5c3d5877d0d96)))))))) (q (q (q (q (q (q (q (w 0xf246cb45018c02 0x1ccc423868d006a 0x30341dc8d370886 0x8a441446318112) (w 0xee407c8dac8453 0x80430083870c62 0x6cc0a98065181a 0x23cc42a40f98a02)) (q (w 0x165407c463190b2 0x12ac11582290c62 0x101c472859d1546 0x17b4574805700a6) (w 0x6cc280860117f6 0x226c3af8cb481f3 0x34dc22187330d0a 0x12ac60683870772))) (q (q (w 0xe940d9850111ca 0x1032114c2870b2a 0x1d9e2d289d31786 0x8a607c86010452) (w 0x1fb2056cbc10159 0x2b461188a704b6 0x8a4202859d070e 0x3e414381b30c02)) (q (w 0x2b43af8b58815b 0xa4400240ad8402 0xe240718d130453 0x20744728235080e) (w 0x101c59d85e68ebf 0x18c242bc6011546 0x6cc30088570ece 0x3e4056820f0ebe)))) (q (q (q (w 0x2272056c5010c02 0x1dc37b82cf022e 0x20242ca83870c7e 0x201c255858710ae) (w 0x1efc3b286011546 0x204422184f50f36 0x200c0d988e5098e 0x140405688e5098e)) (q (w 0x131c4738804815b 0x20ea07cc60111ca 0x206441b88f314a2 0x8ac28080f90366) (w 0x239c30080ad0b3a 0x239c52540ad8c02 0x239a056c601015a 0x45e52580f98c02))) (q (q (w 0x208c40c83871399 0x203c0cd88108367 0x642338d3d022a 0x1dc37b866b115a) (w 0x308c1c3863f0c6e 0xe945f38c0d1316 0x8ac25585010366 0x4ec47286010b3a)) (q (w 0x23ec41d40199846 0x21c1738d2f10fa 0x2a41dd81e50706 0x179c3ac8669050e) (w 0x119c20387010bda 0x23ea0cdc1150c62 0x21c14383bb05ce 0x101c1de85ed0eb2))))) (q (q (q (q (w 0x204440485930a56 0x20720d9c80f100a 0x640d9819b1522 0x2b4280898b181a) (w 0x8ac25580f9022e 0x4ec47286010b3a 0x8a207ccb151846 0x16945748bc10782)) (q (w 0x200a07cc60101f2 0x206440d87ed122e 0x239405688a0822f 0x2b607c86010b3a) (w 0x3e6528838710b1 0x2b201dccbf0075 0x326400240ad8d96 0x29b429f853d046a))) (q (q (w 0x180405688e5080e 0x15040718b108277 0x2f41d58b5a8337 0x15dc1dd831b0876) (w 0x101c0cd800517ae 0x131430080ad0b3a 0x23a05ec13b11ca 0xeea047c0bd0722)) (q (w 0x4ec04782f50722 0xdec59b408f880e 0x18c440440bd8542 0x169400cc019103a) (w 0x8ac52580bd0bd6 0x28842ce8aa30756 0x140430086cb07c6 0x6205ec08f015a)))) (q (q (q (w 0x6e42f28501168e 0x8ac51086cb0a76 0x14fc1d586010b3a 0x23c05680bd081a) (w 0x2394450801994a2 0x25a2047c6010b3a 0x2bac206800500aa 0x1804047853f0a7a)) (q (w 0x310a05ec019015a 0x178c00c853f0a7a 0x23c30080bd015a 0x10d41a7839a8033) (w 0xae2047c04d16d2 0x2b607d842f050a 0x16146cb87430b71 0x13dc01a83c90112))) (q (q (w 0x203c41a8823070e 0x214c42288730ff2 0xe1c64a40bd97ce 0x16e439f89930c82) (w 0x111427b81170b0a 0x221c41240fb97ce 0x1fec007813b906e 0x3ec007c8471022)) (q (w 0x10f413683e1017a 0x17a42948a1f0572 0x201c3908a7e8337 0x6ce22283871592) (w 0x6e61f38cb10e09 0x1dd43d28809192a 0x161407d81b30f9e 0x3c222811704e2)))))) (q (q (q (q (q (w 0x2622007ca4b0456 0xd41e480890c3a 0x1fe44078835070e 0x3a40078853108a) (w 0x14a40d780ad0336 0x102c4ed82910bd2 0x189c1fd8407081a 0x239426684cb0956)) (q (w 0x14dc300859d0456 0x1b2c5258a1f162a 0x2e0a007c0190756 0x179c2f58b37053e) (w 0x180400c859d0c4e 0x2cd2007c00f162a 0x111465984f717be 0x21544298809105e))) (q (q (w 0x45c2c281b2815b 0x1fea0cdc4450a56 0x66c42388110276 0x2c42ea89888277) (w 0x21143fc88350792 0x5ec05683870276 0x11dc23d80730352 0x276c0bc839b073a)) (q (w 0x189c1fd8407085a 0x239426684cb0956 0x15dc58a85370456 0xeac365800f1496) (w 0xa9c15780f701d2 0x2b630080190b3a 0x19542a682050c2d 0xf240448585016a)))) (q (q (q (w 0x208c69784f7006a 0x21cc3fc880f106a 0x1eb43c087db108a 0x2c6525822b0276) (w 0x242c38883d71499 0x9c42c2870501f6 0x202440e8c9509ee 0x292c058885510a6)) (q (w 0x1ffc2228b5c816b 0x216440a88771076 0x292c05a887d1096 0x2a41b4803a816b) (w 0x17b429480b50776 0x3a414f80f3015a 0x12ac300859d0c4e 0x1b2c47284cd0996))) (q (q (w 0x2c5400c83ab0a6e 0x2de201dc00f0aee 0x2b620383bb19fe 0x21dc41d820b0ffd) (w 0x3e44258859102a 0xeac29b84cd0c4e 0x3c2bb803b015a 0x180400c88e50996)) (q (w 0x2c4659885481e7 0x32cc66440b1816a 0x8dc2dc40b590aa 0x203c41a84f70f26) (w 0x9c4525822b0336 0x4ec43940f78b0a 0x3dc0cd882281f3 0xa1c07980b501f2))))) (q (q (q (q (w 0x2e0c1b783e10bda 0x189c5bc843b0872 0x167411584cd0956 0xeac3658a4b162a) (w 0x3c2bb803b015a 0x180400c88e50996 0xf9c3468acc81e7 0x2242c280bd1b2e)) (q (w 0x208c69780350792 0x21143fc880f106a 0xe1c09d87ad0f02 0x102c5f38a4b0456) (w 0xfec4ed80b100be 0x15dc01d80ad01e6 0x14dc1d58b15001e 0x12ac26584cd0d96))) (q (q (w 0x1804313859d11ca 0x6e407d40bd8032 0x32cc1388585166a 0x214c404881d105e) (w 0x2f43ba87a510aa 0xfec4ed80b100be 0x292c01d80ad01e6 0xeac58a800f0aee)) (q (w 0x12ac31386cb0a6e 0x8ac47284cd0996 0x189430080190b3a 0x26bc089400f8c02) (w 0x14bc3fe40199846 0x32fc172839e8077 0xefc20480ad96da 0x20aa058c3890776)))) (q (q (q (w 0x308c53984f90226 0x59c2a785dc817b 0x1a2c342854911a6 0x312401a858f03d2) (w 0x20a43ff884b1076 0x292c61185f310de 0x20ac12f89f081e7 0x3cc4428871107a)) (q (w 0x13cc14380bd0006 0x16ac0c084eb037a 0x160400283fb038a 0x316403789a11186) (w 0xfb459583331846 0x12741f083eb16d2 0xc0424c849705fe 0x2ab41cd8979098e))) (q (q (w 0x1b2c1c48647001e 0x167411585990956 0x2c2c41540f380e6 0x3de4428871107a) (w 0x234c3ec85470bb9 0x7a434586851152 0x20ec3c18c490b1e 0x3dc2f9886f1052)) (q (w 0x3e65258c230006 0x205a00cc0191a55 0x29cc05e801901ee 0x293a00ccc2301f2) (w 0x4540f4856b039a 0xa9c2e68018817b 0x2f6c263808f07f6 0xdfc48780490096))))))) (q (q (q (q (q (q (w 0xb3415f839901d6 0x191c007807301e6 0x166425586cb0712 0x98200cc59d0456) (w 0x24bc00c40498712 0x1d8a00cc5990092 0x30b2024cb131656 0x102449780b116da)) (q (w 0x191c00c83bb077e 0x229200cc60d0712 0x14745c0408f915e 0xfdc30d8399090a) (w 0x1212058c9a30252 0x7f42be84db05b6 0x268c30d81290162 0x113c5c040b187ee))) (q (q (w 0x268c14080b081e7 0x15f46b184da8163 0x3e60e98d9e81ef 0x2241738af50435) (w 0xba41e48a6681f7 0x5e64af86788277 0xb9c4bc8049073d 0x6064ea8315059a)) (q (w 0xc9c191835b0391 0x26fa0cdc2e10996 0x15720d9c31d132a 0xddc3a089d11a9e) (w 0x7ec07b81fe8373 0x7e416d84da81ef 0x3dc09483d5073e 0x12fc2658aac837b)))) (q (q (q (w 0x9ec0d681f6838b 0x31e0638be0835b 0xcb20fcc3771285 0x2bc43fd41ff8d8a) (w 0x82e40888b5108e 0x12f423689d51001 0x12fc19f421b86ee 0x8d666188768453)) (q (w 0x16ac11bcba318e1 0x216c08a83891582 0x2af453284e513ce 0x205c44284f7182a) (w 0x1314426897d098e 0x21e425f8ab10886 0x97e497887f08e6 0x98643b852b10f9))) (q (q (w 0x1bec65188df138d 0x3c45c8d9d0e7e 0x14ac43c8869101e 0x98462384d10956) (w 0x2092140c4cb098a 0x1cfc37d893511be 0x2044265886b1b3a 0x22e4262887309a2)) (q (w 0x311c140887f001e 0x132c60684c504c2 0xa16238839e8503 0x14ac423429f81e6) (w 0xb3c0dc42a1908a 0x6e66ce846513ce 0x22e4153c5f907ca 0x21a43c087db001e))))) (q (q (q (q (w 0xabe4c582a110f2 0x22e452985f90371 0x1e143ef886b001e 0x54c157852b08e6) (w 0x12ac606898b09a6 0xa041508261188e 0x1cfc35e820a8373 0x271c5568949059a)) (q (w 0xf2c521885511be 0x204415086dd0ff6 0x3c45c85f90a56 0x11cc0078a5308e6) (w 0x214a105c4cd0a56 0x1b9c20f82e71302 0x1d0c35e86f1062a 0x237c6a642af8e7e))) (q (q (w 0x1fe401a83cb055e 0x29042fc83e50dba 0x21e4407800f1172 0x98462384ab0416) (w 0x6e426682810542 0x82e23988788373 0x20aa130c3ad1385 0x22344338a0f0772)) (q (w 0xa86306883d0032 0x2002157cab10886 0x1af4560888b0f22 0xddc39f82cd022a) (w 0x13944f6888f13ce 0xabc5328c15157a 0x1f9c12f8817109a 0x19424484ab0f6e)))) (q (q (q (w 0x110c6068281098e 0x6e425f8ab10b06 0xabe1c38a5484bf 0x238a12fc52d04bd) (w 0x2e842f680e516aa 0x233a180c28f0156 0xc5455586e70852 0x1cfc3a186bd0de2)) (q (w 0x17e41bb83e51386 0x237c40f431b806a 0xd3e11988f2867f 0xc6c19fc85d067e) (w 0x3c25f84890956 0x21741a7881e86f7 0x3c1e5833e8723 0xdec46f827e867f))) (q (q (w 0xc0219fc4bf067e 0x1fb2180c2510c06 0x279c08a86dd11be 0x1b743fb437b87ca) (w 0x1b743fa437b86f6 0xa0419f837b075b 0x97c00781b9097e 0x1dfc46f881a867f)) (q (w 0x210c6ce873f0df6 0x12fc140833f1082 0xcfe12f800f0372 0x1af435b82ef155d) (w 0xddc1fe873f0c3e 0x322c42e81c71306 0x135c42187d70f56 0xcfc2b0856d0886)))))) (q (q (q (q (q (w 0x303424482810956 0x180c00781b9097e 0x110c15341c784be 0x1efc403880d1016) (w 0x97c00781c70eca 0x303426382810956 0x20a20e3c1b9097e 0x21bc37d877f11be)) (q (w 0xff4308425f902a 0xb3c5de42a78796 0x1aec4ea82ef059f 0x31245258b591352) (w 0xe2446f83ab1052 0x1e2c5b582a710b2 0x205443787e50f6a 0x219436e87ff0796))) (q (q (w 0x19b40b3433f801e 0x31245258b591352 0xe2446f83ab1052 0x26c21dec6dd102a) (w 0x20a4624877f0466 0x118c4ea43c1902a 0x1b542a4864d02ce 0x20ec11882750f2a)) (q (w 0x17bc1c383c10602 0xcfc2a783bd10b2 0xf2c12f86ed0e3a 0x2b2c36e87ff006a) (w 0x212c63f800f10ca 0x71c4378d37102a 0x122414084ab0a52 0x71e0dc84bf098e)))) (q (q (q (w 0x17cc430800f10fd 0x2143a143018bf2 0xf9459383ff010b 0xef43658860877b) (w 0x160c42388df10fe 0xf240a243d58602 0x8cc3cb41458112 0x21ac1ea882507af)) (q (w 0x8b405e43d58602 0x33441b882500e6 0x2154074805103b6 0x234c37886e7084a) (w 0x1cfc39c87430d12 0x294c45a8b2707fe 0x19443f8647157a 0x21ac2c18811108e))) (q (q (w 0x1fec36e825b0602 0x71c43e881107aa 0x12fc60684c70502 0xf2c3e240bd8372) (w 0xdb44008883006a 0x20ac3bf86ff04ca 0xddc40b83891b46 0x2dac15340cd909a)) (q (w 0x1b5436989d10dda 0x2b040eb88011842 0x219c50783c50772 0xddc0668a7110b6) (w 0x1e3c3db84ab157a 0x131c40b80bd0fce 0x110c27a84c5109a 0x21fc10584bf1562))))) (q (q (q (w 0x12ac15041b9907a 0x13d426284c7102e 0x82c25f8ab10886 0x6e60dc81c790fe) (w 0x86c0b384630f29 0x1b544e885490c9a 0xf1401a823104ea 0x29c442d88671002)) (q (w 0x71c55e80cd0c4a 0x20f40dc85f10a9e 0x131c40b80bd0956 0x110c27a84c5109a) (w 0x21fc10584bf1562 0x6b414680ce819b 0x2f20dcc1d30e92 0x2ba2066c0cd11de))) (q (q (w 0x33405e8529051e 0xbbc55482ce838f 0x1c04132866913aa 0xddc2c3877f0dfe) (w 0x68451d421b8796 0x9ec12889a30503 0x86c40e8b191736 0x20bc36e87f30462)) (q (w 0x21544048851109e 0x3c3e78775107e 0xa0210dc5fb0b4a 0x17242e3806904a2) (w 0x3c162827b14c6 0x34c5fb0b4a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224855228514308),(1,9187518998430054621224),(2,13825851550),(3,1558357077809397842),(4,819744752983539863),(5,945863686975029400),(7,17114800353),(8,139101912670389),(9,45943461186328566346170373),(10,136904298651801),(11,1603406818918072325),(12,1121521666642075848),(13,76775939941329813025767540),(14,6198682539345620926517),(15,13171470723418281205821),(16,125351037075500),(17,106664775925909),(22,1148547113099509926),(23,70126146975197200005791908),(24,130307631521961),(25,112162334195881),(27,11275534473),(28,13423018121),(29,15436079215),(32,67706044580958579404472373),(34,69827377815653),(36,7932991763387843281045),(38,13691617436),(39,1026938371308290143),(40,1121523315238166681),(44,1008927823371681944),(45,9187546031027096690856),(50,13423149193),(51,1008894837821505688),(52,5172640921855320734706132965458072),(53,589327166737026156099416948934),(54,7748515315451224580245),(55,106664641708181),(56,106664641708183),(58,103915728519336),(59,2393611567964845825529315490037810),(60,106663500783765),(61,873797844385112213),(62,1728674),(66,115154907121677145612034073),(69,9187446923243293974664),(70,188421),(71,108504892618946119511457833),(72,69520835515162494309302425),(74,968380584794800279),(76,15369732291),(77,963859941059395735),(78,963870386755453079),(80,12101964889459450740753),(81,59319192923468624940341181406641422361),(82,106390194929471084095414297),(84,138003609215126),(85,140200014946454),(86,564564134046835575450806452375),(88,139103590654133),(90,579425459516212020874953867320),(92,1035946125218586774),(94,1135044011000406127),(98,628949710770075055474776998012),(99,75264155635162100826185880),(102,9372067514410165321839),(103,67706635115487758793293976),(104,118210990350489),(108,115461405778073),(109,139104932921525),(117,1049464071194730693),(118,1153060609607016673),(119,1067482319874220235),(121,125909316575381),(123,1031425481885646996),(124,1121499673590669460),(125,6288121451134050830942338845958169),(128,1126024165750775971),(133,4722929492200855609386),(137,5111731785764539469068029570031668),(139,35560905819831812094813319230094999602),(140,1315106069726691365),(149,810742502202335397),(150,125355802558629),(151,1026919682362613922),(152,616563963442741677045356707976),(155,11437949669445170823223),(156,459394102711345189),(157,103366958029716177233043481),(158,14430134434),(159,76775423666717570974990502),(160,9261233903387966611625),(161,1135024762365378655),(162,38690312092516159733555225),(163,7933005284633898033310),(166,819750800968704162),(167,1035923583082487970),(168,574473699912481836888856273032),(171,948295319390027382651125047321),(172,4722938500501367087126),(173,35667259736771980396216361),(174,111225898266484091725881381),(175,1144039664710877279),(180,1121496924677283993),(181,71939609631215274062962839),(185,1144042958414012440),(186,8707908163813707784348),(187,636371306413447634792993857672),(188,75264155693694052373700760),(190,1630367393921196077),(191,70126220951342273326072006),(192,3657614890290460301738342524330837451106099208),(193,9224435015573008916643),(195,51177813426149916271387878708895334404),(197,136904701190297),(198,3023205),(199,13577380159482652917805),(200,8707908163813707784361),(202,1153060608600244453),(203,13208400238713586335751),(204,636376443757885186608079249544),(205,75264081888713254630654088),(207,136904297594897),(210,125908242997417),(211,15906562237),(214,77380587336599413399552160),(217,4722938496653948805158),(218,1044962122311000235),(219,69520023853916902279889046),(220,633901772937175434014429085848),(221,1144045712696787135),(222,1031439775738273940),(225,1139548161390248117),(226,75264229485191540099154072),(227,9187532519125547991151),(228,574473397496672095680633143464),(234,1121495824360300692),(235,9187379368700537012377),(237,1121514516863197320),(238,107214598996147),(240,767592345487589822659620749368),(241,762641190346931586011935211573),(246,14020102025498824810556),(248,69955674175121784652768273490076311593),(252,12987079853770187407433),(255,178677753675851),(257,140204444573911),(258,3416373),(259,16712007737),(260,70126184003808730751205512),(261,1144042963648626799),(262,1062977070778040521),(263,17181909049),(264,16980213949),(268,1764772679749617160639212312379417),(269,2843689419944946457488932874875750446275543126),(270,9187550532427432255689),(271,1540300897455366214),(275,1148519072331514006),(276,1121526065091354820),(282,1144052859253260399),(283,619045283798383846345544212648),(286,846777347407757465),(288,1026945524442923205),(291,7010586999661312336025),(294,115461787854220089162170465),(303,1042422591397571158887380254827),(304,21270183520993844484673384602789290032),(306,3514697),(308,14093889002891899494455),(311,126034870648902874477248562),(313,1711438235534524461),(314,1540284404713578521),(316,13691756725),(318,16980467937),(319,125356406186101),(322,1049464622494138516),(331,1148531167496429742),(332,139651869827254),(333,111528129662833258088038480),(335,1049464622494138549),(337,945894396807562521607647592551),(339,58488628203152230272944974305647706116),(340,1157529020365422758),(341,75264192600716640524058825),(343,12617996332615961337881),(352,71335294344899594626162860),(355,70126220951341723637317798),(360,111225898334039187258712105),(361,178127595208773),(370,1026932878649893058),(373,179226167279687),(374,572025878662799413),(375,54504960150234700592429270351357485081),(384,1121524958733770858),(385,963883583378350274),(386,1035945575865442498),(387,819753549076562071),(390,19608344260406572436250161416688418824),(392,140204713124072),(393,812120101089475198925517692953),(397,272246665077209374709049531156383568044057),(398,1720445434923376727),(402,75264192600710592270352536),(407,589327771199949475862355165379),(410,9298194966421657608264),(415,2256096857121167301966421141143950355680868570449763237961),(416,2109625644049796111800783270625302),(417,846777897163571353),(418,1121523313090666649),(420,13826089157),(423,4612167959116410855449),(427,16980582632),(431,75264155698220194338513048),(432,139104932667561),(438,16980582553),(440,58488567355925534938118028064949583876),(441,130307900350620),(444,1612347497383649353),(445,5172631011984123922941833883492376),(446,1013431975708008608),(447,569517405213673166895515369621),(448,136904567234744),(449,1387177408465379364),(454,999917328266616994),(455,38689426693848164834402377),(456,564568364401422699906958958617),(468,103366958029716727928602697),(469,17114800311),(470,1148554809210306584),(473,136902688047273),(476,2393591759715180745846248884838441),(478,316951038064038610214773661721),(480,41874333116938841145513720438233178120),(481,16712007833),(486,139653010841695),(487,111225898334039187259170896),(490,5050899416163802472204199302340633),(491,4722929488351960834073),(493,2064508),(497,140204444573918),(503,1121526615115612389),(504,107901352262543863106510921),(505,1153060608600187068),(514,1053967669210669108),(518,140202833862830),(519,140202699579566),(520,1044962122311327951),(521,139653010940118),(523,1126025815018348707),(526,633902378359496099139455271070),(529,115759001083088338164432918),(533,1157548814259339460),(537,1153060609606901941),(539,9187397382548686577800),(547,136904297349127),(555,5071218966085360156933259036893352),(564,75566645434563580237725866),(565,99438502518291394397257750),(567,70428378623756191166537896),(570,93998041227164627107242025),(572,32644797613771822801002537),(579,1121526064957112521),(591,4706091025564679449181886164041894),(595,9408884439712907468966),(599,267426182052009765736313929769),(609,117659824447540),(612,16711983273),(615,75566571647590585477791912),(621,13020602547),(623,14056995498251470430281),(626,5152356028811892951760586385580105),(629,1071986469458493610),(630,136353804632183),(636,4722929492200452956180),(638,1026889441832951884),(639,1603350193733672996),(643,123159329734855),(647,1711438235534401581),(648,1135033015212515457),(651,316951037768863681239036125257),(652,1400672816265093145),(654,1139536612960870563),(655,139104932896937),(656,38690312263671640090222665),(657,37783212003037052188500041),(659,631425893781167082972886253758),(664,314469112581547967632357605446),(672,131407344877727),(673,38388006940721395966484521),(674,5152351081589192621469306923368650),(678,3416445),(696,1630363545429123146),(697,15385116046008047558706),(708,1837536825540640820),(715,77682671429229010157494435),(720,136904768757943),(721,2080894),(737,1139541013490868413),(741,139103590572213),(759,1135030265761988703),(766,38883610691250450953437071153358889042),(773,7261870194180952373618037546737705),(775,26105397252),(777,26373832708),(778,3252551),(780,3137889),(781,139104127590556),(783,27447656454),(784,107900909297461474005123092),(785,11363716799950966136868),(786,17181909145),(787,140754200355045),(788,3547433),(789,8560298168681439461512),(790,1747438439814529028),(791,2804125799777533296644),(793,292183168932461100278200188953),(794,1823999633479827460),(796,26105479174),(797,111225898334039187258998861),(798,140204713017564),(799,15237542093418371104818),(800,15532689998597723930674),(801,108202919607636519910301769),(802,1720445434923376695),(803,16711950489),(804,93694961032856553415655449),(805,115154907121677145612157008),(806,3481929),(807,75264118597542821405933727),(808,15348267599905558478942),(809,19607897928538539447156311339269521416),(811,3449113),(812,13023977846618154975326),(813,3514649),(814,3547417),(815,316950432568012046783952322613),(816,1245208),(818,1035951068121260128),(819,93697322468299567371034662),(820,3547445),(823,3449129),(824,1008923976489754678),(826,1153060609606779061),(827,14765711556),(829,3514711),(830,76775054497614274967289972),(831,316950433269060387976119975996),(832,1076486766054400162),(833,140754199847065),(835,118211593429015),(836,3449141),(839,9445881521098727342287),(840,314465182982266348834113527833),(842,3449143),(845,3547447),(846,129757876101321),(847,3023129),(848,3416379),(849,115759370090038952742101065),(850,77682855977724643464102004),(851,1396185707231764502),(852,9372081023009688846360),(854,812120101421584147895967621145),(855,38690238350587407786180661),(856,3187015),(858,140204444549303),(862,3449161),(863,115758705980227952251953193),(864,2695479),(867,3219787),(868,125907638993091),(869,16711950517),(870,1139548159779504316),(871,124825059259460921151905817),(873,3449175),(875,2231322579063310946033274303692873),(877,71939646596776409353797790),(878,17114800281),(879,125357950304453),(880,3416411),(881,15385116046008047517746),(882,9187518998431061680297),(883,12987084341976316436553),(888,3514721),(889,13208440772759499882534),(890,14093884498193632993367),(892,3416421),(893,3449189),(894,328785315001081862),(897,38884584385575219698855839812211769414),(899,13245338775502669594686),(900,16712007905),(903,170160791926438952717994361940140217565234),(904,3416427),(906,3481963),(907,9445872513899338408124),(911,70126220951332925597876386),(914,314474552969119689143059406896),(915,2596415855751549858124232447623200),(916,98967523492005),(917,136904701452472),(918,68915560935102388437794964),(919,616563056231863628959669493896),(920,1035920280319205416),(921,11363757354887600840745),(922,41875022619831069481090273877569626185),(923,7010591510958326505635),(925,17181909161),(926,38690312187110446424784951),(930,1720445434923434071),(931,1661898639767617623),(937,9445746396615419691168),(938,1153060609606779037),(939,128452722261108885794897958),(941,1121500773102297238),(942,767558490878600102642631098393),(949,130870573657116822674391062),(950,1711438235534008365),(951,136901345820829),(953,1153060606250401864),(955,140754200338633),(957,75264229485196483270402144),(959,1603340297994412073),(961,1135007170179334207),(963,9224421502575640633522),(964,111225898266481344087924784),(966,1026941675414053064),(969,6288116494233228545185136960225321),(970,287231711265173032650240614425),(971,4722929488352162258985),(975,9445881521098123231406),(979,14020552415698937159772),(985,9187541525228378931364),(988,99139812883294132015538193),(990,1720445434923409463),(992,628941246444456140531905126452),(996,70126220951341722899071142),(998,6936876269129219419158338951774212),(1000,139105000005857),(1002,8486470657790663123097),(1006,11437553330685112410137),(1009,139104932921528),(1012,12618104424505583263766),(1022,1884262),(1060,1540300897455366166),(1075,139652339056723),(1078,138555109965941),(1082,139104932921569),(1089,626466576583166270543221932184),(1091,31133049917338539635580953),(1092,125733856688087240500723750),(1094,17181909173),(1096,26306805766),(1097,1917034),(1098,1720445434923409495),(1099,1638472),(1100,1720445434923434039),(1101,3383607),(1102,342297762009759748),(1103,1153061708111863998),(1104,9187528013879673684153),(1105,616565474637103347060052426914),(1107,2353002176568455825612001207795737),(1109,93092785762508758556491812),(1110,3481959),(1112,19608344267834515087767680674813067302),(1113,1126025815018365091),(1114,1053952271081807953),(1115,2941225),(1117,8338874189951964594371),(1118,3383659),(1119,37885594337819442520456803243308695612),(1120,871548477969045276132096270416),(1121,14899929238),(1122,1130506872912519316),(1123,11437373172956055117849),(1124,3383655),(1125,1139515721233211549),(1126,1044962122512498852),(1128,1121496924677259414),(1129,3383679),(1130,136902688022697),(1131,14430027926),(1132,26575241222),(1133,104465887043734),(1134,1130524466239414444),(1135,17114800309),(1136,139104932921527),(1137,68915929883496310778380439),(1139,17181909175),(1140,108203214755541699464314918),(1141,591804859909002772684238684311),(1142,3137879),(1143,16980582583),(1144,125357748715625),(1145,4612167959116612280361),(1146,136904768397481),(1147,948293505410898556011080392729),(1148,16712007849),(1150,16711999657),(1151,139104932864184),(1152,8438014772809316078122405770747954),(1153,16980582584),(1154,76774685562732800574931030),(1155,140754200338601),(1156,14430011540),(1158,139104127590621),(1159,1067478469435760834),(1160,140754200354985),(1161,136904701288617),(1162,17181909097),(1164,140204444549301),(1165,140754199961781),(1166,11437512784544570728486),(1167,1144006670704893992),(1168,136904701681848),(1169,140204444541097),(1170,17114800360),(1171,16711614569),(1172,1121527164602982598),(1173,2924841),(1174,2832513182728472897552707903960502391083180084),(1175,16711950519),(1176,16711950520),(1177,3383639),(1178,13134568225872584024105),(1179,130307833176236),(1180,136904768413877),(1181,9445872499598975557738),(1182,8486470663288422678678),(1183,75566534727077540820066460),(1184,1121524415688654920),(1185,12987079853770187407440),(1186,4746653367379123478132474147242066),(1187,3121461),(1189,9372081023009689075764),(1190,108203214782563847118823494),(1191,17114800312),(1192,2941257),(1193,1044961022799651021),(1194,8486524692189158899862),(1195,111225898257474693447917609),(1196,6752323574330410852500),(1197,316951037252282780783963947081),(1198,140754199945369),(1199,1121523314969731241),(1200,3947941025936226435076),(1201,316951037252296291032754626622),(1202,7261682063567183158675467857035337),(1203,1040457421897146534),(1205,8523364145387386757278),(1206,14020102025498220863548),(1207,38690312182605197462978598),(1208,111225898266484093336952905),(1209,1121499673590669476),(1210,111225787577010252331687984),(1211,628944270603931833339567570996),(1212,14094467229),(1213,1720444883825336407),(1214,1144052859119059061),(1215,1153058409308135593),(1217,14020102025498824900705),(1218,75566387153116153976996021),(1219,14093889002893308944478),(1220,103366625961301253300871193),(1221,128658297356387),(1222,38690312227640641967407166),(1223,2810167),(1224,89468922835185321613008913),(1225,3449191),(1227,3137847),(1228,623991299749885082857475399804),(1229,1144052859253301350),(1230,106390194929471084095529033),(1231,108202919607636519910039593),(1233,16980353196),(1234,14094073925),(1235,118210789040281),(1236,8458284770975044420168262655295524),(1237,114852565071879083147706372),(1238,136904701452471),(1241,9482477735383500267656),(1242,13245338766156149620816),(1243,314474552969119689143059406921),(1244,3121511),(1245,2596462901704762731613841701519398),(1246,2892119),(1247,1612358492500041766),(1248,316943783475995156925146275872),(1250,9187519003381011652744),(1252,289704266022895523335074406425),(1253,136902688039081),(1255,14899929286),(1256,3481969),(1258,812120101089506725772176728089),(1259,9187550532427633672358),(1260,13245338775502669594718),(1262,9298122893429356421191),(1263,2596388618048002041790343263027225),(1264,1126024165750923445),(1265,9224412494276874133685),(1266,115154464449364470646194212),(1267,37782658546666147009863716),(1268,1121522216397775029),(1269,13134604257418516668484),(1271,70126220951325229083672742),(1273,1148557009912447198),(1274,316951037510393065033488023590),(1275,762639979686937866331388051510),(1276,1753174),(1277,14765711508),(1278,70126147164355531113824418),(1279,6937153597319948840089528862171218),(1280,140204712976559),(1281,103366367679854926216224793),(1282,38690312196118195435339831),(1283,1153058407294771353),(1284,130307833233565),(1285,2617376772),(1286,126458199531639),(1287,139652339515511),(1288,9261310487121687404713),(1289,1026943868732211293),(1290,232759326963731764562383650841),(1291,71032730776550515221758147),(1292,1135032464785186902),(1293,4746613731534397313944101163819058),(1294,316951037805748163836535095344),(1296,140754200109225),(1297,93092785762510957781098546),(1298,14020102025498824892476),(1299,5111783783176452814966716864921727),(1300,1071983720276877513),(1302,5152311464181323148225667563929650),(1303,136904567095465),(1304,128658162294893),(1305,9224317896142966136995),(1306,1058471819668201636),(1307,936859236700807304),(1308,936861435925414024),(1310,318542515286666868138829951467573855715426),(1311,316950433047685946092894683189),(1312,9187528013329648631889),(1313,3800466176181677662233),(1314,77380587539282837779161236),(1315,1720445434923302967),(1316,445709194635547442376407433240),(1317,12215287859),(1318,1630362445917511754),(1321,1053965466496483421),(1323,9187528013321461309521),(1324,911193390413709872021927452696),(1325,4612140935319824801833),(1326,8338932739496235008195),(1327,77682671397713158010511496),(1328,767598994579597709721581117564),(1329,1008928922883293336),(1331,103366625961301252495564825),(1332,101167217918109),(1333,12618104419557713788935),(1335,15906611389),(1336,139653010866271),(1338,11363716797751741530117),(1339,2031632),(1340,248),(1341,963869282814124084),(1342,1008923976355536948),(1343,1121506270793760822),(1344,2804103275731008749572),(1345,140754199961753),(1346,9187379370344166596662),(1347,106390194929471083827011657),(1348,42208100563284548323368556241298849874),(1349,139103322169492),(1350,1062975419295498403),(1351,1474612),(1353,1376296),(1354,21810511878),(1355,1026943874704900191),(1356,136354475982943),(1357,2231322579063310946032724212260889),(1358,999917328870596761),(1359,122060220588185),(1360,12987516704583108460561),(1361,140754200355017),(1362,126450682921004),(1363,7464243680043316777912876729942020),(1364,11363716797751741489193),(1365,12101964889460054884359),(1366,8486470657790595989656),(1367,1153058409106145304),(1368,1144042963514286180),(1369,10920940896786378424337),(1370,1148555360644980961),(1371,1008898684031328296),(1372,11544125607),(1373,1062978720246833316),(1374,1144042963245850720),(1375,1062977070912282788),(1376,1144042960293060660),(1377,1035926878865449012),(1378,136904567070889),(1379,1835104),(1381,1135030259721838665),(1382,6247269382985485545527061094907908),(1383,287235338411634318054015967282),(1384,8744675526429528965284),(1385,1044961019980849315),(1386,136904567234743),(1387,1657395038999347217),(1388,89468922835185321613008903),(1389,1062978720045236388),(1390,4746653368588049243681918299209828),(1391,1153058407294886057),(1392,115461049885321873817780318),(1393,136904701681889),(1394,137454121533602),(1395,140754198904839),(1396,1148557009912447166),(1398,120960373399705),(1399,2974039),(1401,1490998),(1403,125731753624171893032935449),(1404,126457461932231),(1405,72241914945148421716500658),(1406,14093889002892570714209),(1407,2576175537922880915004303784730697),(1408,13134644789265474297892),(1409,1035952723227951303),(1410,1153058409308528824),(1411,1153061709118423223),(1412,136904768413849),(1414,8458220421367664541708856381472869),(1415,1121500773102297254),(1417,878300893853974677),(1419,93696104703966975753502742),(1421,855785096552456355),(1422,75566645403038382577131629),(1424,819753550150434983),(1425,1711438235534458933),(1426,815249400431673497),(1428,11437512781245968597014),(1429,810737553594581141),(1430,1139548161390248156),(1431,11437553347727542640678),(1432,14094172730220193169518),(1433,1148518522441580710),(1434,1612347497383387177),(1436,1153061709118529711),(1438,1076489519061786775),(1439,855784546662473897),(1440,292188912068190231887702704178),(1441,9445881521098123305111),(1442,1630362445917511775),(1444,1004412131129745566),(1445,2576158208575940987511085306724402),(1446,76776050874032125279772853),(1447,122060220784841),(1448,1071983720276762790),(1449,1053941277240696884),(1450,963877533245440151),(1451,8671014675666288681116),(1452,819754098428944425),(1455,136901278638132),(1456,1044961022799659209),(1457,9298190460624416841884),(1458,75566571647587285130903714),(1459,9187537021626402398377),(1460,15101305004),(1462,819742003801809045),(1463,873801693950935188),(1464,138555109933185),(1465,8486470657789522018373),(1466,1589827299820888137),(1467,316950432789386484268258631712),(1469,6198682539346090704949),(1470,8486511180289757937703),(1471,9187509997278986649769),(1474,14094388903002306953310),(1476,950362887616233629),(1477,71939609694274465945895078),(1478,963875334557728919),(1479,8707894651363544965283),(1480,1121499673456353443),(1481,1728598),(1482,76775202269731848002183286),(1483,16980582635),(1484,7261726629408744745081686582952006),(1485,1153060609606910133),(1486,9187509974187832975508),(1487,136901614297225),(1488,75264155630643657657573528),(1490,97318323159207),(1491,9408961000904961990831),(1492,1031425481885638804),(1493,123709152395412),(1494,97318457376933),(1495,8781690634858913095846),(1496,75263528355776758612803736),(1497,1040449724778799287),(1498,9187518980288985497753),(1499,1153061708111863991),(1500,113262516953269),(1501,616563963479819824323108339848),(1503,139105000169697),(1506,54503459549044752366259596266891165737),(1507,127008962658505),(1508,107598788757237480561221673),(1509,13020618931),(1510,1071983720276615337),(1511,118210654806169),(1512,7527100343922078220436),(1513,1040449724778717363),(1514,1040457420152053829),(1516,70426865783568316243320980),(1517,1153045213423902880),(1518,4612167960218204454985),(1521,8191322743263917785246),(1522,911194599560998528318778089526),(1523,126458199982199),(1524,8412724221584354345055),(1525,139653413519479),(1526,139653010169981),(1527,911194599560890415535616696344),(1528,628949710917721078856792211580),(1529,1139547610426384585),(1530,9372081019710214209631),(1531,76776087821557967179022454),(1532,103366241173657),(1534,846777347407757476),(1535,112162468438180),(1536,108203214782565496453390374),(1537,918834941445562517),(1538,5152356031837970645599793103749158),(1539,9371954894725687779380),(1540,126456052047991),(1541,9224435015574619676847),(1542,138554170441837),(1543,138555109572725),(1544,139653413257335),(1545,114856586966507359841452092),(1546,139654889996417),(1547,139654621479031),(1548,139654890193025),(1549,886435797667972815258842226726),(1550,927842690590482582),(1551,616560638380350501591270604958),(1553,138553767395445),(1554,8412539555860442267796),(1555,2576158206761961912721592939880473),(1556,628949710696333104182169960566),(1557,13825990839),(1559,1144042956669296749),(1560,529892744674707955315777650774),(1561,11474451344425143164983),(1562,628949708925193442936665063540),(1563,4280126566891096825897),(1564,9445881521098123108527),(1565,995395035397914781),(1566,5152301556430506420339509614329908),(1567,99140403674553777119756305),(1570,1121499673456427156),(1571,128658296529007),(1573,6936804533563976687785),(1574,1711438235534401589),(1575,139654017630367),(1576,115460902095196502027452510),(1578,9224435015574619766959),(1580,106663500767381),(1583,6937163505070396479972924734455863),(1585,59487618320241413441401022964531200087),(1586,77682044230915057836695688),(1587,3023177),(1588,579410346246123166311272841322),(1589,8486502191234996043973),(1590,7010587004609114611861),(1591,1126024165751013559),(1592,619045283687622302266452934804),(1595,4665404873422044749212530976464946),(1596,1135037413527888044),(1597,8523251547150365376687),(1598,4612140935319623376921),(1603,9224421501476128989362),(1604,9261112302349602594964),(1605,1026943869000851556),(1606,1144045712696926382),(1607,628941246444456140532643430487),(1608,1121499673456427172),(1609,9187527991886756577440),(1610,7261682063566814223793992525217878),(1611,15385651971065773834314),(1614,1414199006632255530),(1618,123157382692915),(1619,117659824472115),(1621,9372081023009689354326),(1622,8707894651363544907947),(1627,3023211),(1628,767558489697981452630068764694),(1629,767558490878595596293620678681),(1630,1116991667460038697),(1631,878301993499820183),(1632,1144039657127600228),(1633,1144052852139614311),(1637,1135032461698236521),(1638,1053967669210751028),(1640,136904768299161),(1642,9372081023009689436256),(1645,1148554809546571945),(1646,12655042965142554468407),(1647,126457260343401),(1649,136902687924377),(1650,138554371817629),(1651,136904567234713),(1652,945862965215854363172062109783),(1653,75263565298804501731590297),(1654,1053967669344968758),(1655,75264118804708954893262984),(1656,128649974612012),(1657,42208100612816657521200036646302318686),(1658,136904566972569),(1659,1044961022799544493),(1664,1044962122311262374),(1665,118211594526868),(1666,76775423666717570975252678),(1667,1026920782679015475),(1668,115461049858347559952572488),(1669,139104932913321),(1670,136904701452441),(1671,107603031985791178631725109),(1672,1053952272491208776),(1674,767599599042507517036168462398),(1675,767591741024680021946532659262),(1676,1044962122311393487),(1678,75566534736084739202343082),(1679,75264192600716638376313001),(1680,574474002033391397288128561310),(1681,77078208514909848531697814),(1688,846777897163456665),(1689,17114833131),(1691,1135035764259651683),(1692,1040457421494452397),(1693,1134999472389791784),(1694,89468923177520469366997009),(1696,107603032048872365042761824),(1697,2353024463720846170076555086585881),(1699,571997215297214292179675316372),(1700,732891939128536614101915607048),(1701,819750801170038951),(1702,114857251058329800143585372),(1704,1126026915805282482),(1705,9298190460624013852820),(1706,909835989534924979),(1707,1008928926440472727),(1709,9187537021625664159913),(1711,8486470657790662926487),(1712,1031436477001932956),(1714,139104932782249),(1716,569517405213664151447910146197),(1717,106390195064580722183970841),(1720,1724948480029810710),(1721,130869466852459754039721992),(1722,1135030265761734742),(1723,9187302806956109193367),(1725,56829121659850904240735695283354796119),(1726,1144052852139499615),(1727,103371569976950531444891703),(1728,1135030266232406189),(1729,1135030266232348828),(1730,76171514123194871542128776),(1731,4722938496653076389961),(1732,4722938496653009166361),(1733,4686036001307006525513),(1734,136904298799273),(1735,136904567087273),(1736,139103322128532),(1737,314463369556530833908706779158),(1738,6198682539345620803637),(1740,1153061708313223390),(1741,1053967670552928328),(1742,208915598712929),(1744,130306893562061),(1745,16980582581),(1746,1153061708313223358),(1747,37783212003037601944313929),(1748,616564568016084221682214928437),(1749,11437801045707048001543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1866953 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0613a898f0c91 0x59a146c7ed1032 0x2674210854f0dfa 0x2aac13685c907c2) (w 0x994378862903ca 0x1dfc37f87010cd2 0x292c1468587022a 0x27cc1fd85fb0b4a)) (q (w 0xf142948ae9050e 0x229a0b3cb5906ee 0x161c1c3822f039a 0x200c3f588050543) (w 0x2ba4143844302ce 0x73450d41678a52 0x20944088837045a 0x20cc28c8d16858b))) (q (q (w 0xa1c16281670fee 0x1b3a0b3c52915d2 0x20c437b83870792 0x1a40b38d410fea) (w 0x12fc262800f0436 0xfec0e38489098e 0x2f4066852913e6 0x16541dc42c58956)) (q (w 0xe1c27a82cf8886 0x218442e8831103e 0x1b7416243eb9016 0x75c03442c5819a) (w 0x206c1c382ce80d3 0x210c41f8d9b105a 0xb14167c847100e 0x3344f984ab00d2)))) (q (q (q (w 0x131c0e380bd0a52 0x103a034c4c5097e 0x27cc03481c79402 0x1a605e8529019a) (w 0x1a43fe852b1125 0x31a2066c52d00d3 0x17dc162c4c71b46 0x33442a8019157a)) (q (w 0x13142b18569070e 0x1a42e78c47097e 0x161c63440cd817a 0xf2434844079582) (w 0x163c2c382c48813 0x23bc6d188371582 0x2ac426280191276 0x18242e78c47097e))) (q (q (w 0x17f2162c0bd00d2 0x102e42a86090c4a 0x24bc0dc893b080d 0x100c1e4840b048a) (w 0x14b416288550b1a 0x173c25f8ab1098e 0x182431284c51a22 0x1a462380cd017a)) (q (w 0x18243128173019b 0x1a605e80690b9e 0x8c6a340bd86ae 0x7042868974858b) (w 0x9442cf4407897a 0x23e220fc0690817 0xfa4678442180d2 0x1db40b2854b0b62))))) (q (q (q (q (w 0x1aec361854d0c52 0xf2c25e8035062a 0x275c68888b50266 0x24a42248bbb05ce) (w 0x106c1808c470a52 0x8cc05e887d0b0a 0x173c560852d1022 0xfa43cb8ab087d3)) (q (w 0x108440880370466 0x14b405e887d0602 0x173c20f8ac102e6 0x5ce0348708817b) (w 0xf0c29680bd10c2 0x1a42cf40bd80d2 0x82c034892487d3 0x9041cf420b817a))) (q (q (w 0xc6a120c38913f6 0x205c1e58585097a 0x2af444288011056 0x94412c887f109a) (w 0x2f42cc859f0c06 0xd5c3848a290912 0xf0c29480690416 0xc6c1c8441f80d2)) (q (w 0x20ac52d88168637 0x18245588abd110a 0x9640b985990c06 0x107c1f4822b04a2) (w 0xcfa0b9c0bd00d2 0x97c2a786ed0e3a 0x21f44428d370782 0x110c4f3425f8912)))) (q (q (q (w 0xddc12f83e507aa 0xd4478820b017a 0x97e606811503be 0x86a19fc3eb109d) (w 0x5cc105848902ce 0x734516416791e2 0x59c41e8a0f10ce 0x5cc05e833f04be)) (q (w 0x2af210dc1df11e2 0x86c47086b504be 0xc6c437421b80d2 0x1ad40b383cb1846) (w 0x86c438885d10d6 0x122405e806903be 0x208210dc8f10416 0xb1212fc8711232))) (q (q (w 0xb162be845508a6 0x216c41e8a0f1975 0x2c3444d81cb03a6 0x4cc18a86bb0d72) (w 0xb1425084a305ce 0x36c1288c15110a 0x2af441583770796 0x86c12f892510fe)) (q (w 0x2f40348529006a 0x72e47881730416 0x213448c86b5059d 0x23c40b980bd00d2) (w 0x72c49288168437 0x72e10d80bd00d2 0x59c221837b0ffd 0x1fdc3f589190d6a)))))) (q (q (q (q (q (w 0x72c40087f50ff6 0x59e10d80bd00d2 0x1a410583c31242 0x2c5c36083148397) (w 0xf2c25e80350112 0x20f45078ac106ee 0x2af4400881710b6 0x180c313421b909a)) (q (w 0x120c07e89fc84bf 0x94412f821a8637 0x4cc0e5822b048a 0x112449484a305ce) (w 0x5cc05e852902ce 0x59e034820b0786 0x5cc42d858509c9 0x72e05e8885185e))) (q (q (w 0x13920c8c4490321 0x20ac018819112fa 0x17c44428c2f0396 0x2444426885b0fc6) (w 0x1a40b3892304b2 0x59e0b9820b017a 0x9820e5c4f71305 0xa843fa421b89ee)) (q (w 0x213c418885d103e 0x21442c3881c84bf 0x1cfc36987cc84c3 0xa861fe85951306) (w 0x59c1bdc6031545 0x2f444283918416 0x1f407e88cc8783 0x2d441eacbc705c2)))) (q (q (q (w 0x82c034852907d3 0x36c415441f82ce 0x110c27a84b90772 0x283c1b08ab1102e) (w 0x2f4034887f107a 0xd8620f816702e6 0x129c22a89230299 0x39c20a80571a32)) (q (w 0xf041b089f315d2 0x1a4105817302ce 0x23821b0c3870a52 0x2f41b0888500d2) (w 0xd8603483610d6a 0xa8468683c71001 0xc24244878f12fa 0xfa430183870b5a))) (q (q (w 0xa862fc85291546 0x1a4150837b1079 0xd840b3820b017a 0xa861058167135a) (w 0x2f40348925185d 0xa841bd8abc8773 0xd840b3820b0772 0x2f41c8885a82cf)) (q (w 0x22120b3c16702e6 0x59c007806910ea 0x3c2d1420b817a 0x19a05ec0bd02ce) (w 0xad415e80df1196 0x37e304825104f6 0xb842cf80c31211 0xdc0cd42a18996))))) (q (q (q (q (w 0x339c1c0825104b2 0xaf6507801c856b 0x821c8c7470ab5 0xd9419943b98a16) (w 0x2662199c4e909de 0x275a1b2c1df16f6 0x39405643c18a52 0x2b61c489cf077e)) (q (w 0xfa60728b6d1a05 0x2e203dc07b1889 0x17c431240bb8176 0x108604081bc883f) (w 0x10a639f86fb1791 0x21d2216c3511471 0x1514273442f8996 0x10e61288920886b))) (q (q (w 0xb0413c807b0099 0x11fc09482df05ae 0x2b4c21c805b0902 0x16e22584cb04a2) (w 0x2eb203dc60d1545 0x6b40fb80cf00a6 0xffc66a412984f6 0xb062018caa835b)) (q (w 0x2fc216bcc771331 0xcca16fc9770b0a 0x10ca199c00d08b2 0x20c30d44338b4e) (w 0x149221dc5cd148a 0x2ff221ec47f19ee 0xb5404a445383a6 0x118e1cc81bc88ab)))) (q (q (q (w 0x119616a8b13073d 0x1f3a08cc45f0231 0x17e40f6445f8802 0x9c42c2892f0fa6) (w 0x11451787d688db 0x1b7455287e708e3 0x8bc3df87bb0316 0x8ac23687c7045a)) (q (w 0x9c42c281cf03ce 0xfc01e82050a9a 0x33d43dd44738fc2 0x129e116822f0f7e) (w 0x135e3f3800f0fa5 0x12042668b7b03da 0x16542538383021e 0x1f5c4fd844b0f9e))) (q (q (w 0x13cc28283e10fbe 0x161459185b5144a 0x1f84102854d04e2 0x17e42f984d6894f) (w 0x11b43e384a709af 0x11cc03987e10a9a 0x129e1158a2288e7 0x20c2272c5f31899)) (q (w 0x8cc117880b16ce 0xb6c43087f50c46 0x8a451283c3021e 0x217425f84490902) (w 0x13cc10282710b0a 0x30540f6854d1646 0x161413885ad0b9e 0x30540f645018a9a))))))) (q (q (q (q (q (q (w 0x161413885ad0b9e 0x1cc1ce45198a9a 0x43c08e81eb00fa 0x2184266844b0902) (w 0x21742c58a250082 0x73c280851910be 0xf8459184f3040a 0x16b42e78c150b6a)) (q (w 0x13942a6858504e2 0x35c4523411d8a9a 0xf246c941eb845e 0x1faa280c2890112) (w 0x77c5ac8805045e 0x14ae306820e8a33 0x17cc5bd452d823a 0x167412c89f70b1e))) (q (q (w 0x1834497820503be 0xb5a296c52d023a 0x189448382d78be6 0x189c0e785ad03be) (w 0x474497860d0a5a 0x7b43d48acc823b 0x2f9c1c286e30232 0x18d44fd839d0cc6)) (q (w 0x16d40c983e1068e 0x3c239854d1646 0xe0c53a86030c4e 0x253c11581e700e6) (w 0x16140e7811d0b46 0x202a08cc20504e2 0x17e428587a9159a 0x4742d1800f08e6)))) (q (q (q (w 0x8142c281cf14ea 0x79e2fc885e8327 0x4644a7822b0325 0x64e08e84c90b46) (w 0x202a142c57b0509 0x16e42fc87a9030e 0x29d4239854d0326 0x16140e7894f0456)) (q (w 0x3c08c820504e2 0x46608e84c90b46 0x46408e83ab0b45 0x61e2c886e28233) (w 0x17a469185391aad 0x14b62fc884e8327 0x13aa08ec11d0b45 0x327420a817b06c6))) (q (q (w 0x179c2f4828701ce 0x1ea430743638b52 0x29d4316854d03da 0x355c39d8d230a32) (w 0x2ce41b185330a72 0xd1c2398205039e 0x1b741f1850d0b52 0x161413885b50406)) (q (w 0x28c400786a109e6 0x47408c854d1646 0x1cca1a3c11d0c06 0x248c5db880b0a32) (w 0x11040c34363801e 0xf941c3836303ce 0x8142c281cf1916 0x1b741a385f10232))))) (q (q (q (q (w 0x47400782031aea 0x129c2ce41878b5a 0x248c42f436393f6 0xe1c3718d410b22) (w 0x35d4509844307ca 0xf840c38a5306c6 0x16142d681cf03be 0x46410286f904e2)) (q (w 0xd1c2f8811d001e 0x3c282885c830f 0x9c42c281870b72 0x17e408e81190a9a) (w 0x15d42f54119868e 0x179c148840c823b 0x11cc53b41878bd2 0x14cc0c343638232))) (q (q (w 0x360a0c3c5a90c0a 0xd0c576839f01b2 0x216206cc25d0102 0x1d143d244a7843e) (w 0x14e625f87e08a6f 0x12a41dd8b3d077d 0xe7a29dc45105fe 0x61c3e9454585aa)) (q (w 0xaa447341878fce 0x1eea2a3c1d312e6 0x1b0c32e80b70102 0x1526039805d00be) (w 0x1eec2ab869f016d 0xb9c25481d70a52 0x1524050831508c2 0x17402f806300e6)))) (q (q (q (w 0x43c2a3845100c2 0x9440fd45498f96 0x131408785490a97 0x2ad42d1454f8956) (w 0x16cc2b4c7d30be6 0x1f942c1850512ea 0x1af42a6871d04f6 0x15ae13680610d76)) (q (w 0x7bc2b589a50141 0x1f2c2a7857f0af2 0x1f920f7c4ab098a 0x28142f885f30b8e) (w 0xb2c2d1852909c2 0x118417384a9005a 0x18c0508315059a 0x15fc3e5845100ba))) (q (q (w 0x15a2016c4db0af2 0x18c282855d12ea 0x181c1f9446180c2 0x168c29d845e87e7) (w 0x10cc2f885fb1542 0x11843f283f30fa6 0x193435e86ef0e3a 0x15fc2bc84db005a)) (q (w 0xb626287cb0956 0xb4087854903f9 0x43c2a387c703de 0x8425581531566) (w 0x131401e803f0a72 0x10cc3f2402d8fc2 0x155c56b85050be2 0xc5417384a90a52)))))) (q (q (q (q (q (w 0x19cc33782650e3a 0x18402e8063005a 0x14e401084ab08a2 0x13143e5803d007e) (w 0x1b2c3e9402d8fc2 0x2e5c3f2850512ea 0x4cc0b2866f0e3a 0x12ac030805d005a)) (q (w 0xf401f85390042 0xb63f084c50f96 0x8143998b970fc9 0x7be3e18d3d0cda) (w 0x842558153005a 0x1f8401e803f0a72 0x8425581ee805b 0x1f8401e803f0a72))) (q (q (w 0x36143e741ef82a6 0x1f4c1e583c50f76 0x7bc6d186cb03fb 0x13143e58065005a) (w 0x1f8429581530fc2 0x7be2a68d9c805b 0x1f2c28289750e36 0xb43e987e1098a)) (q (w 0x8425580610fca 0x2e5c01e803f0a72 0xd2c277402d8fc2 0xfce5cb87e084cb) (w 0x1a243e3873f08d9 0x168c5bd83830b1e 0x14d41a443838b52 0x11441c184e909de)))) (q (q (q (w 0xb43f08153040e 0x1f8426b83f30fca 0x43c1f987e508fa 0xe0e08c871a8693) (w 0x14cc2d185f30ab2 0xc6c27984a30a52 0x18403187e10452 0xfcc3f2802d08a2)) (q (w 0x1f0c0a987290692 0x14a41c185568693 0x141425c87e10946 0xb4228806100c6) (w 0x4bc07e83f30fca 0xfc01e83490042 0x19b2097c7c302a6 0x1454240434986c6))) (q (q (w 0x6d40978105030a 0x12020c2c451005a 0x4bc016845109c6 0xe0c0c284a28707) (w 0x1f2a0c2c02d08a2 0x15743e784bd043a 0xd8c5bd871b0b1a 0x13c42d487e70be6)) (q (w 0x18c24084f301de 0xb4228815300c2 0x4bc3e183f30fca 0x260c38487d281df) (w 0x17cc2ac871b0a9a 0x14a429984f30fce 0x18403180ef0902 0x1f0c2c2802d08a2))))) (q (q (q (q (w 0x1f8409783f30fca 0x11cc38d40ef830a 0xfcc3f287c3025f 0x17cc2fc8186830b) (w 0x141425c81850aba 0x18c01e80ef0042 0xfcc3f28061007e 0x3bc20587e081df)) (q (w 0x2afc3eb402d805a 0x2b5c27984f50956 0x3be03080630ab2 0x1f94582896d0041) (w 0x236c136827b053a 0x8c404381f70f8e 0x153405b80af0456 0x17c38e871b0cae))) (q (q (w 0xfc0168cf100ba 0x1eec03987e1007a 0x2f407740af8102 0x2de01e803f19e2) (w 0x2be3f0802d015e 0x1f94077c27b1921 0x3bc3f0418589ae 0x7f426287ca830f)) (q (w 0x61c12886cb0b3e 0x54c0408037015e 0x1f842a587e1030a 0x61622487b2815f) (w 0x61e01f84f309fa 0x1a43f389b70f95 0xf0c36e872b0956 0x1a400a87d280d3)))) (q (q (q (w 0x1f1c3dd80510f9e 0xb4115822d0466 0x1a625e8da6802b 0x156210ec18d0efd) (w 0x18403180bd025e 0x33c40c3802d09ae 0x2bc3e1803d007e 0x16ec2cc412f805a)) (q (w 0x12fc22483890b02 0xc4618887e6830f 0x12040c387cf112a 0x1dfc3eb8449097e) (w 0x1c7438c86fb11a6 0xf401f8cf1016e 0x1f9401680af0f86 0x87401040b7825e))) (q (q (w 0x18c25584bf0aae 0xfc0168cf100c2 0x17dc1884187807a 0x2de09787e5016e) (w 0x61c05b88750fa5 0x1f9405e80af0f86 0x1f5a057c02d025e 0x2bc27984f5030a)) (q (w 0xf401f802d19e2 0x2644495877e815f 0x2de01f803d0042 0x1f92057c0af0fc1) (w 0x1d143f385fb04e2 0x1f0c34488d303c6 0x15640f9871d0e32 0x1cac2f8822b0746)))))))) (q (q (q (q (q (q (q (w 0x24dc3f080bd1546 0xb8434e8cf709e6 0x1124016806100c6 0xbe43e784c1015e) (w 0x11241ea84a4825f 0x189a097c12f0982 0x1c742ad81858be2 0x78e03080630cde)) (q (w 0x78c0f9c2071565 0x1f8425f80bd097a 0x43c016812f0f96 0xffc50e412f815e) (w 0x17ec30387e70fa6 0x157c2ce80610be2 0x1bec58084670fca 0x2f427a85570e3a))) (q (q (w 0x18c11582070956 0x110c057810f00c2 0xb4678812f0042 0x155a103c03d007e) (w 0x19bc38e80bd09ea 0x33c403080631566 0x12e410ec03d007e 0x84057810f040e)) (q (w 0xb401e803f025e 0x13d40c340af8fc2 0x166c5828021017a 0xf401f802d19e2) (w 0x52097c7e10456 0x4bc30487e509ee 0xf401f802d19e2 0x1cac0eb40158fc2)))) (q (q (q (w 0x74c3f0822b02a6 0x4be05780150f86 0x1f1c09782310f75 0x2bc00a87c303a6) (w 0x4be44687e0802b 0x234c44c86030fcd 0x2f427b85590e32 0x33c403080630fc2)) (q (w 0x1f1c01e803f005a 0x4bc2f880af03a6 0x1f9430487e0830f 0x2da097c12f030e) (w 0xfc0168cf11242 0x4bc3e18015007a 0x96c68687cb097a 0x1f5c03d819a830f))) (q (q (w 0x4bc25e84b90f96 0x81e0a98187006e 0x1f943e984f70e49 0x180c304860d0fce) (w 0x155a17cc0610c4e 0xb3427980a118ce 0x2acc08788cd0902 0x1f4c3e581e30796)) (q (w 0xbe43e787090556 0x81c05e80b7097e 0x18403181870f76 0xf401f802d19e2) (w 0x54057857f0afa 0x563f0812f0f86 0x87a016c23f005d 0x3522017c6b91266))))) (q (q (q (q (w 0x2a94030805d045a 0x2be01e803f002a 0x141427f818d0ab9 0x12cc0308063022a) (w 0xf401f8015154a 0x12cc1a481f2825f 0xf401f8015154a 0x135c09787d70996)) (q (w 0x13cc55d80bc830f 0x184031855d0ab6 0x2bc56a87c6831b 0x43c0c6871d0cde) (w 0x5455284b3030e 0x1f5c265803d007e 0x30fa097c4d7025e 0x1f4a050c0a116e6))) (q (q (w 0x1eec05083cb033e 0x2bc35e87cb03be 0x2a94259812f0cde 0x61e01e803f002a) (w 0x13cc2bc8c550fbd 0x1c9c67580910436 0x1f4c070895507c2 0x2be41cd83fb06ce)) (q (w 0x2a74323808b0126 0x18c1c489a70faa 0x135c2c2806100be 0x4bc0a980650f96) (w 0x2bc3e381870496 0x5455284b30cde 0xe42045c03d007e 0x3c3f380918a5e)))) (q (q (q (w 0x1f4a070c06100c6 0x1f3c07087b9078a 0x4bc35e87cb0116 0xfc00a8aa50966) (w 0x1f3a045c4d7007a 0x1f4c1f286e70406 0x2f429787e7001e 0x22c376871d0ab6)) (q (w 0x184031812f0f96 0xfc00a8aa50966 0x1f9a045c4d7007a 0x156c05e852f0406) (w 0x12cc03080630e3a 0xf401f8015154a 0x1940fe412f89ae 0x112c24341878f96))) (q (q (w 0x4d43e3418d8fae 0x174115823f02ca 0x5455284b300c2 0x22c3e1803d007e) (w 0x22c46f87c282cb 0x1bc40c38942833f 0x2b5c3eb87230702 0x67c3f3852f008a)) (q (w 0x16b40a980630fa6 0xfc00a8aa50966 0x22c3e184d7007a 0x1b2c097866f02ca) (w 0x2a92097c08b0f86 0x38601e803f01c2 0x3843e9818716ed 0x16b40a9805f0f96)))))) (q (q (q (q (q (w 0xfc00a8aa50966 0x22c3e184d7007a 0x1f7a070c12f0f9e 0x13cc27b8505031a) (w 0x18c1f283fd0e4e 0x1f4c26b806100be 0x1144f487d682cb 0x3840b2800f0fce)) (q (w 0x22c3e1812f0f9e 0xfc00a8aa50966 0x9f410e408b807a 0x8455284b3022a) (w 0x8ac00a803d007e 0x1f94303842f0b3a 0x368c3e140e18116 0x38604587e501c2))) (q (q (w 0x1f0a097cb31161d 0x4cc3e3812f1b2a 0x54c22089bf133e 0x234c38e89930b16) (w 0x14bc2598ad70e32 0xf401f8015154a 0x4bc15a87d6825f 0x38607087d30bee)) (q (w 0x1ddc69980b719e1 0x237c3dd87c30466 0x3843f385fb06da 0x2a9404587e50966) (w 0x2de01e803f002a 0x2e436180871ae5 0x290c3e78aad0142 0x17402f87bb0796)))) (q (q (q (w 0xfc00a8aa50966 0x17605b87cb007a 0x286045836d0fc9 0x2843dd823300b9) (w 0x182448d405d8f86 0x368c02e40a183ae 0x300202ec08b0fca 0x1f0c09a80af116e)) (q (w 0x9f436587c719e2 0x1f9c2c5852f125e 0x12cc02e87d3001e 0x54552808b0fca) (w 0x2cca00ac03d007e 0x9ec5fe405d83a6 0x543f0408b83a6 0x2c940928baa802b))) (q (q (w 0x46c03e40af8102 0x2a82057c0af164a 0x2dba05bc7d307fa 0xe8417182db0022) (w 0x15ec16340118162 0x1efc47e87e081c3 0x135c3f0411b802a 0x4be12c8902824b)) (q (w 0x543df81250fca 0x35943f041258fc2 0x1efa0b2c0150f7e 0x46c552801508e2) (w 0x61e3f0803d007e 0x543df87e104b2 0x1f9a0b2c1650fca 0x1efc12c8165129e))))) (q (q (q (q (w 0x1f2a0b2c7e1002a 0x3c6c687e71b12 0x2a943f080150f7e 0x49401e803f0236) (w 0x2420c6c1650f9e 0x46c552806100c6 0x1f3c092803d007e 0xdb43f0406182ca)) (q (w 0x12b426487d68123 0x2a9400a87bf00c2 0x1f8401e803f0236 0x1f2c5ba80b680c3) (w 0x17ec3e98a21078e 0x1eec03087e7001e 0x1f8400a87bf0122 0xf401f811b154a))) (q (q (w 0x1860b287cf024a 0x97403081870fc9 0x2463f080150f7e 0x1f4c3e583c516ed) (w 0x2443f3800f19c6 0x1f8400a87bf00be 0xf401f811b154a 0x1f940b287cf024a)) (q (w 0x634048c7bb00c2 0x27044e587ca816f 0x277c1f283c70f8e 0xe1c05b87d307fa) (w 0x543df805f00c6 0xfc08d8aa50fc2 0x5943e78125007a 0x5604880610fca)))) (q (q (q (w 0x168c4a588d50669 0xfe1e38a14807b 0x175a02fc5050779 0x2982030c8990ce2) (w 0x1d343a586950232 0x98c2ed406180c2 0x1e8c1e28aaa80c7 0xe1c20183b68123)) (q (w 0x1ea400787b7016f 0x1c2c33d80b68233 0x3c2d1852f0926 0x164401480270056) (w 0x29aa05bc7b10956 0x232449984910ada 0x1ea41e280910d72 0xac26587a3016e))) (q (q (w 0x1ec425585910052 0x2de2fb85d68123 0x9c1c383fd076d 0x1eac474870b0cf6) (w 0xa425585910122 0x1ec401381190056 0x1eac474870b0cf6 0xa425585910122)) (q (w 0x6543da40918056 0x1ec404885988233 0x29c4211831c8237 0x17c430385fb0f6e) (w 0x16441d280270056 0x1ec40488599070e 0x168c00787a8824b 0x1a0b2c40307fa))))))) (q (q (q (q (q (q (w 0x16a43d484e707ca 0x14bc3db4007801e 0x1ebc1f78007030f 0x1eac21f84450a52) (w 0x22b447484910926 0xedc36886d50dc2 0x1ec409287b502ca 0x122401480270056)) (q (w 0x14da003c3870b22 0x1c1d2848b0be6 0x100c1db86d30e9a 0xac1c38591004e) (w 0x17c408c87aa800f 0x125429b8441000e 0x1d3404883a50a5e 0x22b437987af0da6))) (q (q (w 0x9c20183b70daa 0xac01483870b22 0x1ec4301811a800f 0x26ea003c0070f6e) (w 0xa401584ab0a5e 0x2462f883ff0816 0x246048860d0f51 0x24408cc6030f6d)) (q (w 0x2442c581188123 0x46e30487b48123 0x18243da85850d49 0x1e7426485cf0b16) (w 0x46a048c1190122 0x1edc04887ab008a 0x36aa048c7b10c06 0x2442ce822b048a)))) (q (q (q (w 0x466386869b0f62 0x496048820f0f61 0x49448d8b290f41 0xa401381190f3a) (w 0x1c3434d87b10122 0x103a092c1970233 0x16a42f485e71816 0x4642498529030e)) (q (w 0x11043d787ab07de 0xac092843f088a 0x1ec404884890052 0x24448a80070f4a) (w 0x9143d040078f62 0x16743d880070b26 0xc3a003c0910f62 0x12f41bb879b17aa))) (q (q (w 0x1c3d680250056 0x1c49087ac804b 0x1a208cc2510123 0x1ebc0b987a309ee) (w 0x80c36e835f0f36 0x1c3d68603120e 0x1ea408c879d0b0a 0xf946b54069801e)) (q (w 0xd7c3d487990f46 0x16642f8860d04b6 0x163c6d586990de2 0x4643ce80690f6e) (w 0x8ac00387ad097e 0x166408d87a10122 0x91400387ad097e 0x26b419240698122))))) (q (q (q (q (w 0xef2048c4c51a1a 0x160c30687a90be2 0x1ed403487ab0a0a 0x8b456c41198f46) (w 0x1cfc33781db0f3a 0x18343d485f11306 0x1eac25c85050b06 0x1eb402887a100d2)) (q (w 0x19408c8799000e 0x54c30187b70122 0x4663da80070f5a 0x1eb408c88fd0f35) (w 0x189408cc609000e 0x85c2b389a88237 0x4540148027039a 0x2b64335889b0cda))) (q (q (w 0x12ec08d87990466 0x46455187a30f56 0x2b9c03480070f5a 0x464446879d0712) (w 0x1eb408c89110f36 0x248c3cd4069800e 0x1b543268aab097a 0xe1c0b283c5075e)) (q (w 0x9c015800f0f52 0x1a43d280070f5a 0x2e145e641198612 0x12dc25e87ab0f36) (w 0x1c3d685f71556 0x1d3436a864d0612 0x163401383b50da6 0x1a43d281190f6e)))) (q (q (q (w 0x24bc3d4411b8056 0xa450a87a10236 0x46e01580690f4a 0x2aac25b80250f55) (w 0x46c3ce86cb0f52 0xac1da86d50c9a 0x1edc2c68309004e 0x100c03487a50232)) (q (w 0x4643db80690f4a 0x46e1a281d6804b 0x2aaa092c025088d 0x4943d4840108d6) (w 0x1e640c5879b097a 0x1eb4013802b004a 0x1edc2c68309000e 0x9603487a50232))) (q (q (w 0xf141e484470f51 0x9603487a5004a 0x26b43cc803f0f41 0x1314014802b0786) (w 0x1c3d680250f46 0x1e943d487b70802 0x944395402780d2 0x943d180270f3a)) (q (w 0x1e8c1bd80070f5a 0x1c2400387ad004a 0x1eb401287a3098a 0x1512003c7b1000e) (w 0x9626d857f0102 0x2e34110402797f2 0x9941994029844a 0x190a015c10301fe)))))) (q (q (q (q (q (w 0x114406403f896a 0x1a61188045901e 0x18b207fc0151415 0x5430f4119802a) (w 0x1c31c4125800e 0x5446c4165802a 0x544484173800e 0x1c3094187800e)) (q (w 0x54003889c831b 0x65e0038aa6832b 0x67e003801506e1 0x26aa0edc0150c5d) (w 0x25820f1c007002a 0x2a520f9c015000e 0xa9a0fec007002a 0x2a02003c007002a))) (q (q (w 0x17cc40a4015802a 0x27744ec8b98840f 0x86e43b8143046a 0x27fc3f883a71971) (w 0x15bc4fc813505d2 0x264c24784930ada 0x175c3a686950da6 0xa244fa421d826a)) (q (w 0x8b62f985a2844b 0x1fe404483c902b1 0x201a12ec84510a6 0x81c40787eb1b12) (w 0x221c41442079012 0x98e42c884b0ffe 0xd0436c856f0ed5 0x2241e482311406)))) (q (q (q (w 0x2052132c2e9026a 0x263c09d42a784c6 0x200c3f58807118e 0x99209dc809123e) (w 0x226c3054265896a 0x133419a42ab9192 0x337c297821c858f 0x9943f642f982a6)) (q (w 0x292187c81d1036 0x20e2188c52f0cb2 0x1aca192c813197a 0x42199c2eb031a) (w 0x206a008cb890106 0xcec16943419646 0x4423e83a085a7 0x172c058839a8023))) (q (q (w 0xd7e22c84ee8693 0x186c2e580830021 0xdc61fa82108023 0x17fc1bdc63d0b8e) (w 0x2c421d43838b4a 0x186c1418010874f 0x2e3c03e40118162 0x48c24142838af6)) (q (w 0x2d821d7c57b00fa 0xb841d7839f01e6 0xe8653783a081e7 0xfe01f89510625) (w 0x2ffa14ac295052d 0x2da415a42979ac2 0xed638482b4875f 0x205425584bd1096))))) (q (q (q (q (w 0x175c09983c0876f 0x1b4c34d874d162e 0x22145fa89890db2 0x8bc22485630abe) (w 0x22021dec8590112 0xede44083b70992 0xedc61189131995 0x12b443743b79102)) (q (w 0x20521e0c8770992 0xedc43b83c10966 0x12cc40143b79102 0xf062c284ab01e6) (w 0xdc1d780c30745 0x208c061cbbb1a72 0x161417080f30782 0x206a1e0c4ab0b3e))) (q (q (w 0x217a1f9c803097a 0x12f440543f5896a 0x9441f944239082 0x167c1db85850782) (w 0xede25587090956 0xf0641f84b510a5 0x13c21fac3f51081 0x11c5348ab90af2)) (q (w 0x14a40b384a316ae 0x250a219c2510892 0x111e369843b8dda 0x207453d83771312) (w 0x13241db4459903e 0xce619c8194876f 0x29e222fc2e91391 0x49c07b43b7876e)))) (q (q (q (w 0x1b2207bc08104a6 0x524070412785fe 0x249a070c07d0712 0xedc4368c2304a2) (w 0xede25c873084a7 0x1f2150c2a10335 0xe8c1cf89a30a3a 0x94c255835688c3)) (q (w 0x1461c85ea84a7 0x94c53c4415882a 0x846171821084a7 0x29e2070c0e118dd) (w 0x35fc419446786ae 0x11b62fb8a0488d7 0x11c641985871031 0x11ce42e8587103d))) (q (q (w 0xa6e1bb829b12e1 0x11f640685871005 0x120e3be81f310d5 0x161c3b481f31049) (w 0x1c742ab81c10906 0x161c3f6448384a6 0x121e238846b04ea 0x157c2d18c150bad)) (q (w 0x12464928a788917 0x12442d183ff0915 0x275c294874d0836 0x119c6118a790892) (w 0xb8406183808923 0x161440140c3893e 0x13246114493902a 0x14cc60a815c892b))))))))) (q (q (q (q (q (q (q (q (w 0x145455c84f10a52 0x120427981f310fa 0x18a40b1810f0222 0xd41e589d50d86) (w 0x112412983290466 0x212c565878b0266 0x446233841b07aa 0x20a408883c30ffd)) (q (w 0xc6c16684930e3a 0x112453c8491092a 0x1062088c4671846 0x14c03888c30c06) (w 0x10446378b21020e 0x20742cc83891aa2 0xb6c20d85f90dce 0x206c1f284490636))) (q (q (w 0x444038c3d50b0a 0x29e424886ed092a 0x29e2088c4671846 0x212a248c467092a) (w 0x15344e889710682 0x133c3a5874f09e6 0x168c09f83ff0bae 0x1244129855f124a)) (q (w 0x16642f8838916c2 0x29e422489d70a52 0xc1a09fc4671846 0x14fc20c88c30786) (w 0x106c4eb813f00a6 0xe2463784111aa2 0x308c093844914f2 0x120209fc32908ce)))) (q (q (q (w 0x34740238ce50256 0x2c8403781b51aa6 0x49c637813f020e 0x308c22483891aa2) (w 0xca423384910836 0x15c0298d20820f 0x11243018d0480a7 0x1c441441279846)) (q (w 0xf0c3a886f100c2 0x14cc2d18a710bae 0x157c2cc85f1024e 0xc0c49485290836) (w 0xf54224831b05b6 0x14d427840719846 0xf0c0308818824f 0x17c42af85a3165e))) (q (q (w 0x8ac09380bd0c06 0x1c408285990b3e 0xb6c02980e1029a 0x112409983d50636) (w 0x124434a841b1846 0xca453c84670222 0x124408380c3020e 0x119c611844914f2)) (q (w 0x112406140538836 0x21942c2881e80c3 0x29e4029870900e3 0x14e53c840b08ce) (w 0x1f2061cbd30b01 0x1022070c2371742 0x2034419884317d2 0xf2454441078fee))))) (q (q (q (q (w 0x160c3ff884b17ea 0x168c50c8563020e 0x41e36580e111be 0xbfc6aa82d90159) (w 0xe2411b858109b6 0x368c08d82c5020e 0x12fc26284c704a2 0x1f2083c0530652)) (q (w 0x44604084211752 0x312a083c10714f1 0x30a08dc1d30476 0xd7c60640c3892e) (w 0x6844d1412789e6 0x120a09fc0df0cea 0x2dc2d1838309e6 0x1d341fe8b970abe))) (q (q (w 0x182431284870da6 0xe9416783771846 0x2e5c05e847d04a6 0x2cac037414d9846) (w 0x15fc4878a09073e 0x171c1b885c48343 0x23bc0ee81a0836b 0x308c3048625172e)) (q (w 0x308c30481b5098a 0x68602984bf020e 0x1824076814d08e5 0x1e1c441414d9846) (w 0x23bc0a682610712 0x131430486250342 0x14c25f8c23098e 0x161c4354053820e)))) (q (q (q (w 0x161c40d4107904a 0x14c53c414d9086 0x158c2b086d680a7 0x6d60258d808343) (w 0x2bf20eec38913c1 0x63c0ed423b8d46 0xc0e0be819483b7 0xe0c30d83f70ea9)) (q (w 0x171c48685c88683 0xd062ff834087ab 0x214a1fbcb431185 0xa8401b440987fa) (w 0xa866b2842f0336 0x1662210c41918d5 0x213a217c5c30b82 0x119e2b0855f18c6))) (q (q (w 0x29e41b8842f1659 0xdc430483d486e3 0x189409f437194f2 0x23b44c3413f8c12) (w 0x98423984870bee 0xdb46d188ef020e 0x168c1b88a710abe 0x161c41143d594f2)) (q (w 0x11c44cf842f90d2 0x2b843a6899311de 0x11cc23e85f707fe 0x14c12985610abe) (w 0xf546b285a3017a 0x368c53c8371177e 0x6bc64943d594f2 0x69c5048ae914c6)))))) (q (q (q (q (q (w 0x103c1b683830522 0xdc45df859907ee 0x69e53c83d50bf6 0x1be438880170605) (w 0x11cc19584870da2 0xa3c279810704c2 0x94c1c186dd027e 0xdc45df8527017a)) (q (w 0x14c53c83d5034e 0x6be1fe8840834f 0x10bc047c08f1669 0x634021832c8607) (w 0x1354021c1870d8e 0xf1c4ff418d834e 0xb7418f8436834f 0x2b721b8c2570b3e))) (q (q (w 0xb041548cf30b06 0xac30185f10b46 0xe241b883a318f2 0x68c08180fd0b02) (w 0x941a181fb0e5a 0x167c4ae808109a6 0x2f62012cc2304ae 0xd5413c8bd101a6)) (q (w 0x75403e839d073e 0x95c040859f004a 0x95c08840259846 0xe7c0698b628057) (w 0x11344514103973a 0x2a32088c02b00f2 0xd64088844f0202 0x35c1cc83f90096)))) (q (q (q (w 0x4ac24241018206 0xfe404e83590442 0x32406980f1054a 0xe541c981b5173a) (w 0x15ec2bf807d0712 0xe04032802b0202 0x34e2ce860d19ea 0x27402687370351)) (q (w 0x1f4171847708f6 0x3d415282b10afe 0x27ec1ce83a301e2 0x16742cf8b9d0192) (w 0x27667a838100ca 0xe241cb8a3505bd 0x208c11d881a8193 0xd945a980bd104a))) (q (q (w 0x31bc23b89990306 0x157c09080c90736 0x167c2f8838119ea 0xac2ce860d00e2) (w 0x1e422786dd0b46 0x9419480d30132 0x94c0298a79031a 0xd7c62a8cac8193)) (q (w 0xb8c33b82df07de 0x1e422780c9009a 0x18341c0802b00fe 0x34c04c86dd0b3a) (w 0x29e40c680250652 0x27203cc25300a6 0x34c03c8b9d055a 0x94c029818d004a))))) (q (q (q (q (w 0x21da03cca790b3a 0x96c03c40998e6a 0x160c43b407994f2 0x160c3fb409d90d2) (w 0x132c079819a8193 0x1ac413a82ee81a7 0x1b4c18b82d30d56 0xf2c4b8871d0d7a)) (q (w 0x217c4228377006a 0x13dc41186cb01a6 0x1fe404e85830b0a 0x14c129887710e6) (w 0x1e40a98037031a 0x154a078ca79017a 0x264c38e82d10672 0x4d42af8217011a))) (q (q (w 0x1c3434d85650462 0x158412980bd133e 0xfec0528846811b 0x1b2c46180d310c2) (w 0x16bc27b8b5310aa 0x1c2c3788153011a 0x85c04480870b0a 0x1a6c2b2855f0462)) (q (w 0x94c05e899f0e1a 0x2962046c1350ac2 0x1fec3f686cb01a6 0xdc0298585011a) (w 0x264c38e807902a6 0x29e405e80f1133e 0x2ab2046c56104a6 0x3c46f80d30172)))) (q (q (q (w 0x216446183fb180a 0x8c410b80870112 0x15942af808d0ffe 0x54c01b818d00a6) (w 0x1c3434d813500f2 0x29e405e80f1133e 0x122a046c56104a6 0x216446188df07f6)) (q (w 0x1b2c10b80870112 0x15942af87ff0462 0x1b2c0cb885c81eb 0x15540e080f50b06) (w 0x2346118c0d002e 0x1be409a8079031a 0x1d3c386869b0e0a 0x267c4c9871d115a))) (q (q (w 0x94c53c80bd01e2 0x223440f40178ac2 0x17e42f985a3001e 0x712046c5f10b0a) (w 0x223461187770172 0x21c04488590b32 0x267c386869b042e 0x1ffc43b8231026a)) (q (w 0x2f400b85f1011a 0x94c2b285610abe 0x1e40c68a7900a6 0x313c18380b8802f) (w 0xe2410184850b02 0x139c27782a70e52 0x308c22583ef0eee 0x223443b85f10402))))))) (q (q (q (q (q (q (w 0x54c03c80530652 0x29e40c685f1002e 0x1ddc1328840811b 0x217c3fa885d109e) (w 0x17cc2d1800f0406 0x17c404685830bf2 0x29e402985630abe 0x45a046c01700f2)) (q (w 0x3c62b28561111a 0x3c43bb888d1845 0x330435f8ce881eb 0x160c2b08cd51432) (w 0x14a4538821c8203 0x112c1f780d309ce 0x183430185a30202 0x94c194855f01ea))) (q (q (w 0x8040c68a7900a6 0x5c03c8153006e 0x1b9a07ac585011a 0x217c13a83e5137a) (w 0x214c02d86cb108a 0x3d43fc809d1046 0x1e40c68a7900a6 0x1614046801702a6)) (q (w 0x24fc0238b6480b7 0x208c22583ef082e 0xefa07ac389013a 0x10d4627830706d2) (w 0x112c1f784e70b02 0x330411882248203 0x3d409a81010fee 0x16c1c482030b46)))) (q (q (q (w 0x29e402983290aca 0x5c1008079031a 0x16e2c28583011a 0x168c11a878313e9) (w 0x3d610085650406 0x3c46f80d31845 0x1a5c456899f046a 0x22413282171096)) (q (w 0x8c409a80f510b2 0x23402d87ff10ee 0x158c2b0855f002e 0x29e402982530aca) (w 0x1e40a98037031a 0x157c1878822802f 0x160c406405b8ac6 0x180c078408d902a))) (q (q (w 0x8044048d8b0b46 0x1cf2078c807101e 0x168c080881109ee 0xddc078838911be) (w 0x2054403880b0bf2 0xca41c0803919de 0x1e40c6805304a6 0x1b2c0ef80170402)) (q (w 0xc42078ca7904a2 0x21742af815f1426 0x237c07ac5a30b06 0x210c36587f71916) (w 0x29e2081c09d0b06 0x76c3c44117929e 0x1d3c19e812193a2 0x157c0d6824d0622))))) (q (q (q (q (w 0x1e2c04e801704a6 0x21941bb80790ffe 0x63411a8c150b46 0x40c425811700a6) (w 0x944078808d11aa 0x63453c80530d96 0x2b2078c01700f2 0x3ca075c35501d6)) (q (w 0x357c05c40f38996 0x5c2648492822f 0x29e40c680f11846 0x2c0c1048b60802f) (w 0xb84191832706b6 0x10c41a883f881e3 0x3c41c4867712f2 0x132c40c8b9f064e))) (q (q (w 0x1ddc1c080f305c2 0x51c19040f38b0a 0x235401b83f906a2 0x57e33b80970106) (w 0x23541c48c71125e 0x300c22d41839846 0x25540c182d505ba 0xe2422b858118e2)) (q (w 0x308c0e9823f11aa 0x26c0848d768307 0x8c3278b548347 0x160463889550346) (w 0x30020d1c1d3047e 0x33643580cd136a 0x3341af835315a1 0x49c1cb832106de)))) (q (q (q (w 0x4cc07e810512b2 0x15407183050442 0x274129855f0136 0xdc0e9823f0fee) (w 0x1f449c891b0be2 0x23540c181a30716 0x3cc61185831066 0x1e4194818d002e)) (q (w 0x25ca02ac05314f2 0x23443ad80fd053a 0x60c0d1807d00aa 0x308c41988d51236) (w 0x634029858301e6 0x15653c801700f2 0x28640d986030b45 0x4cc08485810712))) (q (q (w 0x74c437805310ee 0x20ec611891b0be2 0x63453c801700aa 0xe241548a3281e7) (w 0x2c3c46880e30136 0x74c11f807901e6 0x15441d8c231236 0x26e53c8017031a)) (q (w 0xb0c1c6842b02bd 0x6dc39688e30346 0x246c04d807d15ca 0x14c611823f03a6) (w 0x15441d89cb00f2 0x26e53c8017031a 0x3c433b843101a5 0x1ddc17084cb064e)))))) (q (q (q (q (q (w 0x20ec4e580370136 0x63453c805300aa 0x6da02ac01700f2 0x2a04dcbcb012a) (w 0x2e22682db13c2 0x6dc14f806d0509 0x2c5e58c6f190e 0x29e403c807d0b3e)) (q (w 0x2e53c8d8f00a6 0x212c42c85ef1535 0x158c2b087ff10ee 0x29e4122800a80db) (w 0x3c0b3806c8017 0x27741e485310b46 0x21dc425887d10b2 0x1c0a069c5630ffe))) (q (q (w 0x207441182e9125e 0x3ce05e85851036 0x65a084c6cb14f1 0x1e0442f81c113a2) (w 0x2b844b78a1d0e9e 0xf340998207147a 0x4241d582a90b46 0x167454685f109e6)) (q (w 0x48c5d481f7072e 0x363c05e80f3047e 0x94c2b0855f01a6 0x15403c818d00a6) (w 0x2c459838903b2 0x76401440d394f2 0x13bc08282450053 0x22cc1c480d307de)))) (q (q (q (w 0x14c194800b089e 0xfa005c07914f2 0x139c1418529059a 0x94c194856107de) (w 0x113c01c8cef100a 0xf24029883505d2 0x29e420b8389105e 0x63441d85851032)) (q (w 0x2c41680790fde 0x20c201fc055002e 0x14c42d1800f1486 0xba41e4803f106e) (w 0x158c20b8389105e 0x20b441a87ef04a6 0x161440c8cef100a 0xe453c818d1076))) (q (q (w 0x2c029807900aa 0x234c151403f802e 0x34e38e87191326 0x20dc06986cb17c9) (w 0x1f412983290202 0x237c2d185f3007e 0x20ec02a85851032 0x20d453c8079031a)) (q (w 0xfe00b80530016 0x17cc01f8d89105d 0x20d43f788df0b46 0x20ec2c28819105a) (w 0x1e402a8a79031a 0x2e00b800b00a6 0xfe41985831075 0x14c02a80790205))))) (q (q (q (q (w 0x6340058c2314f2 0x6340848c2280f3 0x4843a740f38016 0x54c0198337049a) (w 0x8d460a859f09a6 0x21943c5809d1846 0x3cc46f884b1596 0x5c01f823f03a6)) (q (w 0x29e402a800b1846 0x63403c825300a6 0xefc0738b488017 0x15dc05488d10eb6) (w 0x160c07a8842802f 0x2c3c09980cc80a7 0x14c2d485e1181a 0x2c129855f013a))) (q (q (w 0x21741bb85f11846 0xeea02ac5831086 0x1e64c382e707f6 0x2754203833b0041) (w 0x1bb437786bd13a2 0x2341d585a31286 0xf2c1bb8055018e 0x160c3fb884310ba)) (q (w 0x246c49c857704a6 0x1b2c00580170126 0x2a1c19640559846 0x1adc177864d0dde) (w 0x94c0c381250d8e 0x35f404684890796 0x219456583a509aa 0x246c2f880c70756)))) (q (q (q (w 0x308c00b80930ffe 0x2f12054c00b0aee 0x1c6435e88d300f2 0x2f443e89710e3a) (w 0xeac2d180a9181a 0x94c2af80c7011a 0xf2c48d85f10aee 0x5c04987ff10ca)) (q (w 0x8a03cc00b1846 0x32245c882e71176 0x504143829d131a 0x15d419485a30066) (w 0x17c400585790aee 0x2cfc5f140339236 0xcc2ef85e11636 0x212c03c809d09a6))) (q (q (w 0x5c04b86cb00aa 0x308c11f89391236 0x1622019c8ef0016 0x161440d40018002) (w 0x16143f640559096 0x7d464940798ffe 0x2c3c1ac8ba5090a 0x12c17182870736)) (q (w 0x25c03382970bb2 0x5c0de80830e9a 0x1c4405866503e2 0x15dc2ba855f1082) (w 0xeac60a85a31b1e 0x2a6122859f1242 0x1458781ab1925 0x25436482fb1772)))))))) (q (q (q (q (q (w 0xd64242812303ea 0x19c14b82e30736 0x5c0de8083012e 0x167c2bb85750652) (w 0x932033c00b048a 0x193446986ef1286 0xddc1e589d50d72 0x1e455682cd019b)) (q (w 0x2a4033849300aa 0x9142d18c151242 0x363c00582530756 0x19e49788ef0066) (w 0x19c312824b0331 0x15e40198d8f00ca 0xfa44e740338016 0x19e2bb83bf015a))) (q (q (w 0x208c4cf82890e0d 0x157c1b288191586 0x2484054c4930ac2 0x1b7412d85a3182a) (w 0x75c323825306da 0xdb461140e78066 0x39e01981d701ce 0x359467a80d91845)) (q (w 0x15e42bb864701ce 0x359424a40e78016 0x27ec075839e81e7 0x14c6be831081eb) (w 0x168c01e86a919aa 0x27400c81df0abe 0x9542ce85f11aca 0x3d41bf839b07c2)))) (q (q (q (w 0x15e45bf806711ea 0xcc07989130aea 0x237c005857701ce 0x160c42e403d81e6) (w 0x3ce565837700a7 0x291a029c05310c9 0x234c44d80f5826e 0xf2c080c3150d72)) (q (w 0x4161188103806a 0x412064c0c90ffd 0x416029825301e6 0x42642585831085) (w 0x23401f80c9020a 0x17c446f85a31b46 0x6417382510b3a 0x39c019800b00ce))) (q (q (w 0x14bc1124067807a 0x8c42b28941026a 0xbbc30a8172820b 0x4d43a68a570d7a) (w 0x15944fa889916fa 0x486144823104a6 0xffc4a1861918a1 0x14bc3328a410796)) (q (w 0x1a1c32941278242 0x2b2c1e58135061a 0x49c432823510ee 0x6f40398105006a) (w 0x1b2c12889210b3e 0x94c2b285610abe 0xcc1d2800b0aee 0x8c42e78067007a))))) (w 0x20b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,37481017396568500119896068),(1,9187518998430054621224),(2,13825851550),(3,871548476862195585264935706628),(4,819744752983539863),(5,16778174539),(7,17114800353),(8,139104127590581),(9,45943461186328566346170373),(10,342297763150757892),(11,9261387039519192555670),(12,1121521666642075848),(13,76775939941329813025767540),(14,6198682539345620926517),(15,13171470723418281205821),(16,125351037075500),(17,106664775925909),(18,623997346851072074848823844968),(19,110513536540825),(20,7896035226495579611288),(21,136904567070873),(22,75264192591685799487275172),(23,1481754102299549766),(24,130307631521961),(25,9187446932590686019659),(27,11275534473),(28,13423018121),(29,15436079215),(30,9187446932589746495563),(31,1135032462637703222),(32,67706044580958579404472373),(33,868427),(34,8486529186988934799400),(36,7932991763387843281045),(38,13691617436),(39,1026938371308290143),(40,1121523315238166681),(41,1135032465456275552),(42,1135017069340696648),(44,1008927823371681944),(45,4665484107629630833474987276795945),(46,140200014946470),(47,316951038064038606366482964505),(48,5050894465311410052464988933914790),(49,14093889002893308837949),(50,13423149193),(51,75264044954692160876093515),(52,569521333041670994958943182873),(53,589327166737026156099416948934),(54,41875347376095512391249420887035592808),(55,106664641708181),(56,1135030263480229984),(58,103915728519336),(59,2393611567964845825529315490037810),(60,1135006072345370648),(61,136904701649097),(62,1728674),(66,115154907121677145612034073),(69,139100503318692),(70,1135032461698179112),(71,32342565983224481504968745),(72,136904701567177),(74,968380584794800279),(76,41875347351310717007069361461875507273),(77,69521167601592367714730146),(78,1135033565236338790),(80,9335174007567559229593),(81,59319192923468624940341181406641422361),(82,106390194929471084095414297),(84,5111736727551058598768438475137128),(85,140200014946454),(86,68916704736829846500851864),(87,1013409433907437721),(88,139103590654133),(90,579425459516212020874953867320),(91,14093884494345342296158),(92,1035946125218586774),(93,69521167628621112438628501),(94,16712024175),(97,75566460949102397587251381),(98,628949710770075055474776998012),(99,75264155635162100826185880),(100,1135032460624437272),(102,345768760138811863605958458352425782026265),(103,67706635115487758793293976),(104,118210990350489),(105,111531339535931814947127399),(108,623997043697189869676660072601),(109,139104932921525),(111,9335174020761698828440),(112,5071218964876360487277096699494552),(115,9187446932588672753739),(117,576948975233134506429841326232),(118,1153060609607016673),(119,1139547607070556324),(120,8560325204023971487880),(121,9298185957017809199177),(122,115463853722867083258560567),(123,125906229469337),(124,1121499673590669460),(125,6288121451134050830942338845958169),(127,319492),(128,292664105776063175023721965617659913887752),(129,2397504354517509552077251049476714962752970777),(130,2810232851979371087356438975372584547262996505),(131,1053967669210816618),(132,1135032463845662792),(133,4722929492200855609386),(136,616565474636968225875883663509),(137,5111731785764539469068029570031668),(139,1035946125218586783),(140,213310356422660),(141,846777347407716521),(142,1153061707574919358),(144,12505415114861708142179524421074301166910410332039651300548633),(146,409),(148,5192923323901341146437355153195160),(149,810742502202335397),(150,125355802558629),(151,16980582569),(152,616563963442741677045356707976),(156,459394102711345189),(157,42207329797056683996991979686967304232),(158,14430134434),(159,9335178538108980035765),(161,1135024762365378655),(162,38690312092516159733555225),(163,7933005284633898033310),(166,1026930678283804744),(167,1035923583082487970),(168,574473699912481836888856273032),(171,948295319390027382651125047321),(172,4722938500501367087126),(173,35667259736771980396216361),(174,111225898266484091725881381),(178,389),(180,1121496924677283993),(181,71939609631215274062962839),(186,8707908163813707784348),(187,636371306413447634792993857672),(188,75264155693694052373700760),(190,1630367393921196077),(191,70126220951342273326072006),(192,3657614890290460301738342524330837451106099208),(194,136904701681793),(197,136904701190297),(199,13577380159482652917805),(200,8707908164913420738729),(201,23386869882631003254952549081746964112058407567528),(202,5100634116),(205,75264081888713254630654088),(207,871547570167862399490446270468),(208,289711218490205076404858183753),(210,125908242997417),(211,56829162269245020898026934536323612697),(214,76776087740495375862063199),(215,1008916274069823560),(218,138553499295917),(220,633901772937175434014429085848),(221,1144045712696787135),(222,1031439775738273940),(225,1139548161390248117),(227,1148557008704364759),(228,574473397496672095680633143464),(229,14020102025498824892513),(234,1121495824360300692),(235,9187379368700537012377),(238,1126024166086467765),(240,767592345487589822659620749368),(241,1711436585662947332),(243,1035951068255592550),(245,38690312124031460916273174),(246,14020102025498824810556),(247,229256563826785),(248,69955674175121784652768273490076311593),(249,58828905611268),(252,12987079853770187407433),(254,325),(255,178677753675851),(257,140204444573911),(258,3416373),(259,623991300930566775569044725800),(261,136904902148207),(262,1062977070778040521),(263,17181909049),(264,139103590457533),(268,1764772679749617160639212312379417),(269,345768760139059477911494025529021411803240),(271,1540300897455366214),(275,1148519072331514006),(276,1121526065091354820),(278,17046708349),(282,1144052859253260399),(283,619045283798383846345544212648),(286,846777347407757465),(288,1026945524040269972),(291,7010586999661312336025),(297,958569),(302,4665484107628597707725969734549559),(303,4624944051454427481980121612288062),(304,1026938374865199190),(305,5111697118909967582805678317035561),(306,292184982321307625708214099993),(308,14093889002891899494455),(311,126034870648902874477248562),(313,1711438235534524461),(314,1540284404713578521),(316,13691756725),(318,16980467937),(319,125356406186101),(320,29319661138377549862551577),(326,3691844252221506959610827910840370),(330,140201558532279),(331,1031436477136281756),(332,139651869827254),(333,2596420808720891087188892351922249),(335,1049464622494138549),(336,9335174023512759804084),(340,1157529020365422758),(341,1022571721747150181550805934121),(343,12617996332615961337881),(346,136904567423177),(350,628938224203694080254544871477),(354,8523422707575772586152),(355,623997044029321345440735551560),(359,4746648412597315879375254972072008),(360,111225898334039187258712105),(361,178127595200581),(363,5111736727551058598781632614735922),(370,1026932878649893058),(373,179226167279687),(374,572025878662799413),(380,2564877012771497654144555931618605885857128489),(384,1121524958733770858),(385,38219929713899743097684225564155985961),(390,19608344260406572436250161416688418824),(392,2596462901704504445666664439685145),(393,812120101089475198925517692953),(397,70126147164355531113824423),(398,1720445434923376727),(402,1116992775226982457),(407,589327771199949475862355165379),(409,47283832414212),(410,9298194966421657608264),(415,4746648415620146937245891776282720),(416,140204713132261),(418,1121523313090666649),(419,1878137942402113589),(420,139103590449333),(423,4612167959116410855449),(427,16980582632),(432,9187532514173786120279),(433,27985420341),(434,623991299749831017671647215669),(438,16980582553),(441,130307900350620),(444,1612347497383649353),(445,1153061709319979244),(446,1013431975708008608),(448,136904567234744),(449,17114833132),(455,38689426693848164834402377),(456,38690312196115995271233584),(464,1067468573562609812),(467,1153060608197230773),(468,103366958029716727928602697),(469,17114800311),(470,1148554809210306584),(471,1121522216129339564),(473,136902688047273),(474,136904768790729),(475,126455112343653),(476,1026889441832894508),(478,190088386359154460605307210394101390416129151411331097),(480,8486466154184860942377),(481,16712007833),(486,139653010841695),(487,111225898334039187259170896),(491,4722929488351960834073),(493,2064508),(497,140204444573918),(501,4746648415618966336611373745438807),(504,107901352262543863106510921),(505,900818892795748404),(506,8486511190181134729257),(507,1153061709118423255),(514,1053967669210669108),(516,1035945568885284959),(517,16712007861),(518,140202833862830),(520,1044962122311327951),(521,139653010940118),(522,77380661420836925560438942),(526,633902378359496099139455271070),(527,16711360641),(528,628943061456710753031185539230),(529,1008916278968918112),(532,115154575129828912903135273),(534,995408231081230472),(537,616564265785084234919237296239),(540,136904701681845),(541,15495837047794686427216),(542,76170960756909156876255428),(547,12655038460443415478352),(553,103366375415972),(554,7933005283534386249879),(556,304928561261196312972241847247496326578201),(559,289709102242696326714522787865),(560,139103590449300),(561,8449604196738566389941),(562,7748537841697577730200),(563,7261672158233111292366605316325472),(564,75566645434563580237725866),(565,103371570112087107769737303),(566,38387453542906633269149751),(567,70428378623756191166537896),(568,1026920782679154742),(569,1026943872423338080),(570,93998041227164627107242025),(572,32644797613771822801002537),(574,1026919682362220584),(579,846819902358343716227898941527),(581,115461787854216789888974942),(585,1135006073419112488),(591,4706091025564679449181886164041894),(595,103372455699904091619262534),(599,267426182052009765736313929769),(609,117659824447540),(612,16711983273),(621,13020602547),(623,14056995498251470430281),(626,1711437685778587701),(629,1071986469458493610),(630,136353804632183),(636,4722929492200452956180),(639,1603350193733672996),(640,4685864848025673179161),(643,123159329734855),(647,1711438235534401581),(648,1135033015212515457),(651,316951037768863681239036125257),(652,819747501359177781),(655,139104932896937),(656,38690312263671640090222665),(657,37783212003037052188500041),(659,631425893781167082972886253758),(662,1008923972933230678),(664,314469112581547967632357605446),(672,131407344877727),(673,38388006940721395966484521),(678,3416445),(696,1630363545429123146),(697,15385116046008047558706),(715,77682671429229010157494435),(720,136904768757943),(721,2080894),(781,139104127590556),(784,107900909297461474005123092),(785,11363716799950966136868),(786,17181909145),(787,140754200355045),(788,3547433),(789,8560298168681439461512),(793,292183168932461100278200188953),(797,111225898334039187258998861),(799,15237542093418371104818),(800,15532689998597723930674),(802,1720445434923376695),(803,16711950489),(804,93694961032856553415655449),(805,115154907121677145612157008),(806,3481929),(807,75264118597542821405933727),(808,15348267599905558478942),(813,3514649),(815,316950432568012046783952322613),(816,1245208),(818,1035951068121260128),(819,93697322468299567371034662),(820,3547445),(823,3449129),(824,1008923976489754678),(827,14765711556),(829,3514711),(830,76775054497614274967289972),(831,316950433269060387976119975996),(832,1076486766054400162),(833,140754199847065),(836,3449141),(839,9445881521098727342287),(840,314465182982266348834113527833),(842,3449143),(845,3547447),(848,3416379),(850,77682855977724643464102004),(851,1396185707231764502),(852,9372081023009688846360),(854,812120101421584147895967621145),(855,38690238350587407786180661),(858,140204444549303),(862,3449161),(863,115758705980227952251953193),(868,125907638993091),(869,16711950517),(870,1139548159779504316),(873,3449175),(877,71939646596776409353797790),(878,17114800281),(879,125357950304453),(880,3416411),(881,15385116046008047517746),(882,9187518998431061680297),(883,12987084341976316436553),(888,3514721),(890,14093884498193632993367),(892,3416421),(900,16712007905),(903,170160791926438952717994361940140217565234),(904,3416427),(906,3481963),(907,9445872513899338408124),(911,70126220951332925597876386),(917,136904701452472),(918,68915560935102388437794964),(919,616563056231863628959669493896),(930,1720445434923434071),(937,9445746396615419691168),(939,128452722261108885794897958),(941,1121500773102297238),(942,767558490878600102642631098393),(951,136901345820829),(953,1153060606250401864),(955,140754200338633),(957,75264229485196483270402144),(959,1603340297994412073),(964,111225898266481344087924784),(966,1026941675414053064),(969,6288116494233228545185136960225321),(970,287231711265173032650240614425),(971,4722929488352162258985),(975,9445881521098123231406),(979,14020552415698937159772),(990,1720445434923409463),(992,628941246444456140531905126452),(996,70126220951341722899071142),(1000,139105000005857),(1002,8486470657790663123097),(1006,11437553330685112410137),(1012,12618104424505583263766),(1060,1540300897455366166),(1082,139104932921569),(1092,125733856688087240500723750),(1094,17181909173),(1099,1638472),(1100,1720445434923434039),(1103,1153061708111863998),(1104,9187528013879673684153),(1107,2353002176568455825612001207795737),(1109,93092785762508758556491812),(1110,3481959),(1112,19608344267834515087767680674813067302),(1114,1053952271081807953),(1118,3383659),(1119,37885594337819442520456803243308695612),(1120,871548477969045276132096270416),(1121,14899929238),(1122,1130506872912519316),(1123,11437373172956055117849),(1124,3383655),(1126,1044962122512498852),(1128,1121496924677259414),(1129,3383679),(1130,136902688022697),(1131,14430027926),(1134,1130524466239414444),(1135,17114800309),(1136,139104932921527),(1137,68915929883496310778380439),(1139,17181909175),(1141,591804859909002772684238684311),(1143,16980582583),(1144,125357748715625),(1145,4612167959116612280361),(1147,948293505410898556011080392729),(1148,16712007849),(1150,16711999657),(1151,139104932864184),(1152,8438014772809316078122405770747954),(1153,16980582584),(1154,76774685562732800574931030),(1160,140754200354985),(1161,136904701288617),(1164,140204444549301),(1166,11437512784544570728486),(1167,1144006670704893992),(1168,136904701681848),(1169,140204444541097),(1170,17114800360),(1171,16711614569),(1172,1121527164602982598),(1174,2832513182728472897552707903960502391083180084),(1175,16711950519),(1176,16711950520),(1177,3383639),(1178,13134568225872584024105),(1179,130307833176236),(1180,136904768413877),(1181,9445872499598975557738),(1182,8486470663288422678678),(1184,1121524415688654920),(1186,4746653367379123478132474147242066),(1187,3121461),(1189,9372081023009689075764),(1190,108203214782563847118823494),(1191,17114800312),(1193,1044961022799651021),(1195,111225898257474693447917609),(1197,316951037252282780783963947081),(1199,1121523314969731241),(1201,316951037252296291032754626622),(1202,7261682063567183158675467857035337),(1203,1040457421897146534),(1205,8523364145387386757278),(1208,111225898266484093336952905),(1212,14094467229),(1213,1720444883825336407),(1215,1153058409308135593),(1217,14020102025498824900705),(1218,75566387153116153976996021),(1219,14093889002893308944478),(1220,103366625961301253300871193),(1221,128658297356387),(1225,3449191),(1227,3137847),(1229,1144052859253301350),(1230,106390194929471084095529033),(1231,108202919607636519910039593),(1235,118210789040281),(1241,9482477735383500267656),(1244,3121511),(1250,9187519003381011652744),(1255,14899929286),(1256,3481969),(1258,812120101089506725772176728089),(1265,9224412494276874133685),(1266,115154464449364470646194212),(1269,13134604257418516668484),(1271,70126220951325229083672742),(1274,316951037510393065033488023590),(1276,1753174),(1277,14765711508),(1279,6937153597319948840089528862171218),(1280,140204712976559),(1281,103366367679854926216224793),(1283,1153058407294771353),(1284,130307833233565),(1286,126458199531639),(1287,139652339515511),(1288,9261310487121687404713),(1291,71032730776550515221758147),(1292,1135032464785186902),(1293,4746613731534397313944101163819058),(1296,140754200109225),(1298,14020102025498824892476),(1299,5111783783176452814966716864921727),(1304,128658162294893),(1307,936859236700807304),(1308,936861435925414024),(1311,316950433047685946092894683189),(1312,9187528013329648631889),(1315,1720445434923302967),(1316,445709194635547442376407433240),(1317,12215287859),(1318,1630362445917511754),(1323,9187528013321461309521),(1325,4612140935319824801833),(1326,8338932739496235008195),(1327,77682671397713158010511496),(1329,1008928922883293336),(1331,103366625961301252495564825),(1332,101167217918109),(1336,139653010866271),(1340,248),(1341,963869282814124084),(1342,1008923976355536948),(1343,1121506270793760822),(1345,140754199961753),(1346,9187379370344166596662),(1349,139103322169492),(1351,1474612),(1353,1376296),(1355,1026943874704900191),(1356,136354475982943),(1357,2231322579063310946032724212260889),(1359,122060220588185),(1361,140754200355017),(1364,11363716797751741489193),(1366,8486470657790595989656),(1367,1153058409106145304),(1371,1008898684031328296),(1372,11544125607),(1377,1035926878865449012),(1378,136904567070889),(1379,1835104),(1381,1135030259721838665),(1383,287235338411634318054015967282),(1385,1044961019980849315),(1389,1062978720045236388),(1391,1153058407294886057),(1393,136904701681889),(1394,137454121533602),(1396,1148557009912447166),(1398,120960373399705),(1399,2974039),(1401,1490998),(1403,125731753624171893032935449),(1404,126457461932231),(1405,72241914945148421716500658),(1407,2576175537922880915004303784730697),(1408,13134644789265474297892),(1410,1153058409308528824),(1411,1153061709118423223),(1412,136904768413849),(1415,1121500773102297254),(1419,93696104703966975753502742),(1422,75566645403038382577131629),(1429,810737553594581141),(1434,1612347497383387177),(1436,1153061709118529711),(1440,292188912068190231887702704178),(1442,1630362445917511775),(1445,2576158208575940987511085306724402),(1446,76776050874032125279772853),(1447,122060220784841),(1448,1071983720276762790),(1449,1053941277240696884),(1450,963877533245440151),(1451,8671014675666288681116),(1452,819754098428944425),(1455,136901278638132),(1456,1044961022799659209),(1458,75566571647587285130903714),(1460,15101305004),(1462,819742003801809045),(1464,138555109933185),(1469,6198682539346090704949),(1470,8486511180289757937703),(1471,9187509997278986649769),(1477,71939609694274465945895078),(1479,8707894651363544965283),(1481,1728598),(1482,76775202269731848002183286),(1483,16980582635),(1485,1153060609606910133),(1488,75264155630643657657573528),(1491,9408961000904961990831),(1494,97318457376933),(1495,8781690634858913095846),(1496,75263528355776758612803736),(1497,1040449724778799287),(1498,9187518980288985497753),(1499,1153061708111863991),(1500,113262516953269),(1511,118210654806169),(1517,1153045213423902880),(1518,4612167960218204454985),(1523,126458199982199),(1524,8412724221584354345055),(1525,139653413519479),(1526,139653010169981),(1527,911194599560890415535616696344),(1529,1139547610426384585),(1530,9372081019710214209631),(1531,76776087821557967179022454),(1532,103366241173657),(1535,112162468438180),(1536,108203214782565496453390374),(1537,918834941445562517),(1539,9371954894725687779380),(1540,126456052047991),(1542,138554170441837),(1543,138555109572725),(1544,139653413257335),(1545,114856586966507359841452092),(1546,139654889996417),(1547,139654621479031),(1548,139654890193025),(1549,886435797667972815258842226726),(1550,927842690590482582),(1551,616560638380350501591270604958),(1553,138553767395445),(1554,8412539555860442267796),(1555,2576158206761961912721592939880473),(1556,628949710696333104182169960566),(1557,13825990839),(1560,529892744674707955315777650774),(1561,11474451344425143164983),(1562,628949708925193442936665063540),(1563,4280126566891096825897),(1565,995395035397914781),(1566,5152301556430506420339509614329908),(1570,1121499673456427156),(1575,139654017630367),(1576,115460902095196502027452510),(1580,106663500767381),(1583,6937163505070396479972924734455863),(1586,77682044230915057836695688),(1590,7010587004609114611861),(1595,4665404873422044749212530976464946),(1596,1135037413527888044),(1597,8523251547150365376687),(1598,4612140935319623376921),(1605,1026943869000851556),(1606,1144045712696926382),(1607,628941246444456140532643430487),(1609,9187527991886756577440),(1610,7261682063566814223793992525217878),(1611,15385651971065773834314),(1618,123157382692915),(1619,117659824472115),(1621,9372081023009689354326),(1627,3023211),(1631,878301993499820183),(1633,1144052852139614311),(1638,1053967669210751028),(1640,136904768299161),(1642,9372081023009689436256),(1645,1148554809546571945),(1646,12655042965142554468407),(1647,126457260343401),(1650,138554371817629),(1651,136904567234713),(1654,1053967669344968758),(1658,136904566972569),(1659,1044961022799544493),(1664,1044962122311262374),(1665,118211594526868),(1667,1026920782679015475),(1668,115461049858347559952572488),(1669,139104932913321),(1670,136904701452441),(1671,107603031985791178631725109),(1674,767599599042507517036168462398),(1679,75264192600716638376313001),(1688,846777897163456665),(1692,1040457421494452397),(1693,1134999472389791784),(1696,107603032048872365042761824),(1697,2353024463720846170076555086585881),(1701,819750801170038951),(1702,114857251058329800143585372),(1705,9298190460624013852820),(1709,9187537021625664159913),(1714,139104932782249),(1716,569517405213664151447910146197),(1720,1724948480029810710),(1722,1135030265761734742),(1725,56829121659850904240735695283354796119),(1731,4722938496653076389961),(1733,4686036001307006525513),(1735,136904567087273),(1736,139103322128532),(1740,1153061708313223390),(1742,208915598712929),(1744,130306893562061),(1745,16980582581),(1746,1153061708313223358),(1747,37783212003037601944313929),(1748,616564568016084221682214928437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1866953 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354a093cd690171 0x45c5b689fb1876 0x226209bc47b0172 0x14bc4cf88ad0e9e) (w 0x1fe20a0c2530ac2 0x39c08281410872 0x2adc188410580ce 0x167c09b839b07c2)) (q (w 0x15dc2af880f04a2 0x202c40387eb0af2 0x2c08286cb0872 0x19c01e80e70066) (w 0x2db41f089fa820b 0x273c1fd80e50622 0x14bc18682e7077e 0xddc1e58439106a))) (q (q (w 0x94c2b0855f1062 0x1b2c3f7800b0aee 0x1fbc4168805006a 0xf40738033020a) (w 0x237c2d1410580ce 0x2232082c105026f 0x49a082c1050be2 0xd244fd8b4d097e)) (q (w 0x169c2d280b10022 0xcc0058067020a 0xa24047401181ce 0x2a1445a880700cf) (w 0x2c611580bd0f12 0x1fd442081211015 0x169c05e83a51062 0xd5c26985a50b46)))) (q (q (q (w 0x2db4545803d0016 0x4455680b9022e 0x156a082c03301ce 0x20da058c0bd0162) (w 0x1c7406986950d4e 0x2c611585650162 0x20d440781211089 0x94c08280b10ff2)) (q (w 0x168c2d380bd074a 0x324c0df859d010e 0x1642d284210532 0x27ec2de85bf1516) (w 0x2ab405c811716da 0x441ab803d09a6 0x166019800b01ce 0x20c4405806710bd))) (q (q (w 0x16449d80b18bee 0x2a2c2de859d0456 0x2e408b8b6d13f6 0x39c0198565155a) (w 0x16942d18011007a 0x13ec01040598016 0xddc195846d09ea 0x11cc0a68471020e)) (q (w 0x168c02c84bf0032 0x169c2d28357017a 0x44019800b04a6 0x20ec2c288188043) (w 0xf2c1bb810080b3 0x180c17380710b46 0x10442f8817f0e12 0x15d412984bf0c4e))))) (q (q (q (q (w 0x2d64611800b0aee 0x1642498079006a 0x23244cf8d4c81a7 0xc5c35d86b90a9a) (w 0x1c405e83cb06ee 0x2a42d1800f0b52 0xd400582530ac2 0xf6a080c0590926)) (q (w 0x41600780710bf2 0x1a9c2f98cc308e9 0x40408285a31336 0x21c5b689fb07c2) (w 0x2ab405c8117059a 0x1545ac805901a6 0x44010849300f2 0x158401980e7007a))) (q (q (w 0x98c43b401184a6 0x2a2010c05b0b0a 0x124c0108647182a 0x862e7801104a6) (w 0x8bc43b845f10b1 0x17cc61e40338b0a 0x1e414480331052 0x173c008802119ea)) (q (w 0xf0a010c0551846 0xce6118021097e 0x20741e4870908b1 0x15400885630b0a) (w 0x1e46118021097e 0x1c241de403d8066 0xf441488590792 0x12fc02a85cf0022)))) (q (q (q (w 0xcc03c8c230042 0x866118021030a 0xce36585cf1829 0xddc1e484471af5) (w 0x28640298be91086 0xf62c1855f0192 0x69c4ff83c50fe1 0x9a43a686d31242)) (q (w 0x16e12885630802 0x1af44ea81fd05a5 0xddc21d80d384a6 0x1fcc41f88090796) (w 0x2dfc2c1801100b6 0x16e00585750af2 0x217c25f843302b1 0x202c04483c904ca))) (q (q (w 0x16c3fa8841109e 0x158c2af803d16fe 0xcc2bc85750652 0xf600580110042) (w 0x44417841b0b5a 0x13d427d800080b7 0x2f41bb832b08da 0x16c42c85a710aa)) (q (w 0x1dd4005825303be 0x6008883f105e 0x1d3428f80d31011 0x29c41bb85f7130e) (w 0x9842d3845d10aa 0x20fc1e580010042 0x2c2af87f3105e 0x620d85cf0022)))))) (q (q (q (q (q (w 0x17dc0be8015084d 0x317c3b0832b06ee 0x1b4c38886f11312 0x17743a6874b0ea2) (w 0x157c2d380bd0512 0xf14200800b0ac6 0x1ffc66e8988802b 0x540108033007a)) (q (w 0x106c0088563078a 0x212a00ac0010802 0xce00a841b007a 0x1d3401985a71a11) (w 0x1fc41e389890da6 0x440058563002a 0x5600084010836 0x1d4437883d91339))) (q (q (w 0x169c41b85f712f6 0x2d5a019c4010016 0x20d441b84bf0ede 0x2dfc4028d8b0a86) (w 0xfc02c85750af2 0x5441680331076 0x162000c00b0002 0x1b2c23840158d96)) (q (w 0x100c54d8835097e 0x542d38875017a 0x15843f7882d1062 0x400582530ac6) (w 0x36c0b78128802b 0x182406f825101de 0xce00585790d96 0x157c40f8a71184d)))) (q (q (q (w 0xd448f405b8b9e 0x196c33d80b31312 0x8ac12c87dd0d32 0xf2404485cf1206) (w 0x16c6c880730167 0x2f42bb85630066 0x198400582890b4e 0x16e36580208067)) (q (w 0x443f887f50066 0x2192069c0150002 0x1b2c00a8001007a 0x1f7201ec0150042) (w 0x1774115874d0d2a 0xa2430384030b3a 0x169c01980bd1082 0x157c00a80d3007a))) (q (q (w 0x5600080110016 0xa2411580ff0425 0x15942af86070b3a 0x16c41740338eea) (w 0x4400a8001109e 0x9843138c94807b 0x1a5c45686cb04b2 0x181c01980bd0b3a)) (q (w 0x2c129803d0b4e 0x4400a884f105e 0x2f6c3a940018002 0x36441cd859d0182) (w 0x562bb83ed0c0e 0x162019c0af03ad 0x5401980218042 0x56000800b0af2))))) (q (q (q (q (w 0x15e42bb80d903ad 0x400580210067 0x6000836d002a 0x145c411401591de) (w 0x2642c289050043 0x8d201ec5cf0abe 0x12fc01e8ac30b0a 0x5402a8c231b1e)) (q (w 0x94c5418b090be2 0xf600085cf0022 0x2b0a02dc5cf0469 0x207202dc05b0b0a) (w 0x4412985850042 0x94c04c805b00aa 0x8602d80550022 0x216443b81431535))) (q (q (w 0x301a04cc5630ac2 0x8404c8585125e 0x173c008825300b6 0x15401e80790002) (w 0x1d3435e86ac8043 0xf2449780710dea 0x1e41298585103a 0x308c25f8d1f0926)) (q (w 0xb3400585790aea 0x2b2c47b848a80b7 0x21641e485cf17ea 0x1e4129805b125e) (w 0x308c25f8d1f0926 0xb3400585790aea 0x1ae449984a680b7 0x94c42c83c90626)))) (q (q (q (w 0xf2401783128133 0xb9c04c8585103a 0xb3402d85291252 0x347c249849f0636) (w 0x1546118021097e 0x15e42ba825300f2 0xf400080110016 0x9242638a108043)) (q (w 0x5600a8020805f 0x182406f816f0371 0x54010c23f0116 0x5a4050403d8002) (w 0x23fc00a8001007a 0xf60008015047e 0x2bfa02dc92f0001 0x27419a821b0a5e))) (q (q (w 0x15842af8a1900a6 0x10a045c5cf182a 0x3e413685b709ee 0x23445d8802918b2) (w 0x15842af848f0266 0x5411f801104a6 0x15343a689930002 0xf1446040298e96)) (q (w 0xa4429884514ae 0x264c378846707ca 0x29c4245874d0ea2 0x94c045802b018a) (w 0x16c01e8c15002a 0xb4a014c5cf0022 0x1fe2021c33b03fe 0x305406687f31b16))))))) (q (q (q (q (q (q (w 0x211204cc02b0b9e 0x135402180990a5e 0x81c01480bd0ef6 0x11740158b7f018a) (w 0x15e42ba82530116 0x305400a80110016 0x24e402d85cf007a 0x52014c001002a)) (q (w 0x58a01ec0011272 0xec4213810f014e 0x24cc31486ef17fe 0x275435c86c30c9a) (w 0x127416582cd05b2 0xd40118bb10266 0x157c5d080c90e5a 0x15d412983290ac6))) (q (q (w 0x23411f85790aee 0x3cc60a800b005e 0x12fc50c8053078a 0x2a0c4d9823c80b7) (w 0x15e4029840100b6 0x286411f85cf0016 0x44084892f097e 0x40178065002a)) (q (w 0xa401e84bf0016 0x4dc000c00111de 0xa62fc829a802b 0x336a017c3fd0fe9) (w 0x54611803d84b2 0x2c00085a30b4a 0x4cc319805880b7 0x1b425f80610d6a)))) (q (q (q (w 0x94c2b2855f017a 0x308c00780710b52 0x20a4119801110b2 0x16c24986dd00f2) (w 0x42d185a5002a 0x2d4c01440598016 0x16141f28a7b017a 0x1b7403c83cb00b2)) (q (w 0x16a400a807100aa 0x42d1800f0b4a 0x600582530022 0x15dc2ba84cb16c1) (w 0x442058c228023 0x115200ac00b0002 0x23741cd8c1f023e 0x234458780e30aee))) (q (q (w 0x16421683f880b3 0xaa45fc8453006e 0x123c246813305ce 0x6b4245874d1326) (w 0x235412985610abe 0x15e453486cb111a 0x237c2d1852f04a2 0x54262809d1846)) (q (w 0x16600580010022 0x16424586bf007d 0x1b2c2d1852f035a 0x54262809d11be) (w 0x158461188d5011a 0x2c000801104a6 0x11f41448302802b 0x288423881070456))))) (q (q (q (q (w 0x18246d189031546 0x168c01fc56511de 0x4400a85a70b4a 0x7ca000c00b0002) (w 0x453c400b8a06 0x1f744cb87bc8023 0x126c34040158462 0x2e2a02ccab909d6)) (q (w 0x215202dc0570a7e 0x1dfa030cc011836 0x1b625e84f507e2 0x2ce4007828f0325) (w 0x141a045c2030b52 0x11fc19383230a26 0x2344a98524811b 0x23667b847f064e))) (q (q (w 0x31940a880310321 0xe042668cd10072 0x366405e403184a2 0x25e41fc40998a52) (w 0x27ea04ec3890cee 0x2f2050c677024e 0x70a053c5291b4a 0x2be2d2800f027e)) (q (w 0x30642c8d9d10a1 0x34c2062c2fb142d 0x86401740c9849e 0x340412d82e70266) (w 0x202c1c3859b0942 0xba066c3fd1222 0xfac2218033114e 0x108c06684bf152e)))) (q (q (q (w 0x19c443083871082 0x3361fe89110aea 0x332069c4c50db5 0x1a3c2ba80d3041e) (w 0xf8c2d685f10a7a 0xa441498005050e 0xfec147867103a2 0xde443040cd9532)) (q (w 0x246412f40d387c6 0x202c503851109a2 0x6bc22285f1166a 0x217c137870501a6) (w 0x21841c385ad019a 0x165414383e307fa 0xfec147867103a2 0x223403840cd9532))) (q (q (w 0xff42f885ad019a 0x45a040cd9532 0xba42c88bdd0962 0x19c2000c38703a2) (w 0xff443080010756 0x23aa000c3fb07c6 0x2b7c11082230a82 0x30da069ca83048a)) (q (w 0x1344265880b00a6 0x6bc06986710b32 0xe1c2d6885f0002 0x17b41f183fd10c2) (w 0xfec06685eb0af2 0x2a8c000ca990be2 0x1d72069ca990be2 0x127c01786930266)))))) (q (q (q (q (q (w 0xfac115825b06c6 0xf8c48c859b103e 0x24440698423023a 0x33400083fd0be2) (w 0xfec33881d10b2a 0x5542ab40d99532 0x224580830b042e 0xbc37b8a030462)) (q (w 0x18fc34986d10e36 0x110c03b85730066 0x12fc54b805307d6 0x19c42ca81d101b2) (w 0x14a42f583870b5a 0x218427b880b0bda 0x34c211884107c6 0x2a641fe85f11222))) (q (q (w 0xbe06683fb0002 0xbc1228afb0d69 0x17ac2f685790002 0x2a642f883fb019a) (w 0x2152000ca710a5a 0x22fa017c86107fa 0xff4404403387ba 0x102442f40cd9016)) (q (w 0x5941f3811881a7 0xf4c2d840d98b62 0x13dc389873f149a 0x30a45138a0e81c7) (w 0xf8c53840e78b9e 0x2d1406940ef87f6 0x1d0438a84f7160a 0x1614077802f144a)))) (q (q (q (w 0x3ce000860304e2 0x24741ee856709b1 0xf7413384dc81f3 0x4cc07c80ef005e) (w 0x2cd40698a41093e 0x914311867102ba 0x1a2438a80f30456 0x13dc512873f0e82)) (q (w 0x1614077802f0132 0x1c6c382869304e2 0x29f400083fb068e 0xf406686030eee) (w 0x26401940f394e2 0x3cc5188a970886 0x1614077802f0aea 0xfec538860304e2))) (q (q (w 0x1902019ca7d0002 0x1114071870f07a2 0x14f40698be709ee 0x179c1498529082a) (w 0x73c0198b070bd6 0x1614538860304e2 0xbc00083fb14fa 0x653888df01de)) (q (w 0x13413c80d71189 0xce03a82b6805f 0x1d62ce88a10b31 0x260048cbf11c5) (w 0xf8a04cc0fd029d 0x6c46a5408b8116 0xbdc179846901af 0x14cc2d484a30942))))) (q (q (q (q (w 0xccc4a640e388a2 0x3ce26583b481df 0x1d440e086f1000d 0x255a07cc7450722) (w 0x274437680070a12 0x3f625c86d50da6 0x1ae198832f00d5 0x4c2080cc330d4d)) (q (w 0x41612c84c702ee 0x2208cc07b1389 0xe244e783bf01ca 0x2ecc4b58b0e8013) (w 0x1340ce8c92823b 0x297416c8bff04f2 0x31ec2cb8005012a 0x9142cf88e70712))) (q (q (w 0x4744e781d30ede 0x14d46464005812e 0x14145816b1772 0x25c067811d139e) (w 0x8dc0e982c5002e 0xdc08c80190712 0x22ac6c84005848a 0x56c38083850cd2)) (q (w 0x73408a85870efe 0x21a4407882310e6 0x292c0474017906a 0x30446d1827d002e) (w 0x1344303859d0456 0x2fcc00788750996 0x49435b82ea812b 0x23242ee894d0806)))) (q (q (q (w 0x20643bf86f711a6 0x12ac18485a3012a 0x368c13e8017017a 0x181c2ce822b1822) (w 0x3c43a84cb09a2 0x23c419409597e6 0x9f400b80951a0e 0x16741158c111b46)) (q (w 0x21d426584d10c0e 0x13445498bf3001e 0x15440b0409590ea 0x11e40e6866b13ea) (w 0x20941558135022a 0x254408883710d6 0x5c05e84ab0b46 0x8ac6088da304fa))) (q (q (w 0x132c26886070b3a 0x2565f9800f10ea 0x201449a801f095d 0x20dc67688191066) (w 0x5c04a8a4b0512 0x30446d1827d017a 0x132c0078bf30b46 0x1674115887509a2)) (q (w 0x232407740178c0e 0x1dfc0ad86f7070e 0xf6c4778016803f 0x2563038624802f) (w 0xfb42e684770735 0x181c38b857710ea 0x454310877e81df 0x4662c388551012)))))))) (q (q (q (q (q (q (q (w 0x1dc5a5828919d9 0x2cc3fd407788ba 0x100c03b8443106e 0x2f42c38119070e) (w 0x2074059881880ef 0xb3c03b87ed0986 0xb34115825900e6 0x16745258a0f073a)) (q (w 0x24bc25585770736 0x21d4076801907da 0x9f42d180950c0e 0x1de365845d001e) (w 0x2024429851900cd 0x19e40e8855105e 0xfb407782110735 0x20ca059c7d10aee))) (q (q (w 0x1fdc42188510a02 0x168c49780b31042 0x1dc365800f012a 0x282059c3db002e) (w 0x21d425f809507da 0x5c0598019125e 0xffc2d1401787b6 0xeec57c8058812b)) (q (w 0x3146158419161e 0x4f4327893908de 0x31a04dc23f0136 0x1e52059c95f00a2) (w 0x11ac42840c5880a 0x168c51382bc818f 0x186c03f846081db 0x1534139819481df)))) (q (q (q (w 0x47620e8b068233 0x15c4090caa903e5 0x1bdc38088bd0cd2 0x39a092c5870efe) (w 0xb841a4412784a2 0x4c62d680170336 0xb8403e81231199 0x5061d088c4827b)) (q (w 0x11240a4807d16c1 0x130422489ef0982 0x2b4c01181408287 0x7344a381e88293) (w 0x218c43d88270396 0xc945b888811072 0x10341be414f981e 0x254c19380bf029e))) (q (q (w 0x16c672843d1656 0x43c224820d01c6 0xb844668d390256 0x2a3a02dc0730982) (w 0x16c60c8c3509f2 0x13cc19284ed181e 0xe2c03e8449041a 0x130409e80730712)) (q (w 0x18aa02dc0f3034a 0x3bc28d80370fa2 0x15dc224820d00b6 0x16e0d282e10982) (w 0x303c60c8c170035 0x1b3467285330b42 0x2cac19380d50392 0xe2403e8577006e))))) (q (q (q (q (w 0x2d4402d839512ce 0x34e4466813d0256 0x112410681a505c2 0xa540dd401b8982) (w 0x6c03f8c6d06e6 0x15fc224820d00b6 0x4f40958b5112ce 0xb8469c84c1119a)) (q (w 0x90c0a1401b834a 0x2da4046405b8afe 0x130422484610746 0x16c01b82e11a72) (w 0x2fda02dc01b034a 0x14cc1c484ed16d2 0x11841d183af126e 0x4ac5a8801b00b6))) (q (q (w 0x112410681a5027a 0xb8469c84c1119a 0x6e260844916c2 0x1a5446985db1a29) (w 0x307202dc73f0e72 0x30ac15980cf01ba 0x47203fc23903a6 0xa3c2ff822701ca)) (q (w 0x313c20c408d8b4a 0xdd431d40bf86d6 0x3562d28340819f 0x17fc500868f0f3d) (w 0x116c57240e38b4a 0x158c00883de81cb 0x1b841f2898301df 0x12cc406411d8a9a)))) (q (q (q (w 0x5e2095c3b710d2 0xd2c275413d8316 0xd646d0414386b2 0xb9415f80ac829f) (w 0x2b61c48d03073e 0x54600082af109d 0x5663f582751011 0x5761ff811d0ca1)) (q (w 0x13c42882af0fed 0x57e2fb833e809f 0x23c41678971067d 0x5961c4893c82c3) (w 0xe7c025814f0221 0x72c4dc8b348223 0x21ac01587fa82cf 0x3c626580f082d3))) (q (q (w 0x21c05c88df1559 0x3004386869b042e 0x2f409a859303a2 0x2e41b1888882d7) (w 0x74446f8aad1036 0x2e4349866682df 0x237c4128aad06c6 0x164c04f823102d6)) (q (w 0x13dc0b44173826a 0x17e41b1811d16a6 0x1c6c36e8bee82d3 0x24920b4c45d02d2) (w 0x5a60a9816909a6 0x8c40b984b502dd 0x164c4fc8169013e 0x5ac4304169826a)))))) (q (q (q (q (q (w 0x3c118809f07ea 0x3c0b4884f075a 0x166406a84d2813f 0x27c1ed81530bf6) (w 0x43c1668ada813f 0x58c4ea80c109e6 0x19bc35e854d023a 0x2941bb86ed0dd6)) (q (w 0xd442783cb0a5a 0x20fc6ba83c10462 0x1b7410183db0fe6 0x27c09a800f172e) (w 0x27c1fd83e2813f 0x1a5c05e8756821f 0x21c17384ab042e 0x230c4e78599041e))) (q (q (w 0x58e09a859303a2 0x8c429382870169 0x58c00087f307b6 0xfec08786030dba) (w 0x3c1008153013e 0x3fc2c988b0813f 0x12c405e877503a2 0x28646d340b590aa)) (q (w 0x8bc05a410f87b6 0x149c46f8287103a 0x1fcc42884f5021e 0x213c42a86dd007a) (w 0x12c405e8809001e 0x28205ac09f107e 0xe241ce86770176 0xf6c24985228177)))) (q (q (q (w 0x12ac06a88111016 0x253c2cc807504b2 0x2f4007860311be 0x13340758aac821f) (w 0x166434182550176 0x43c40386030b3a 0x2d604f8201016a 0xfec3f9852d0109)) (q (w 0xf41ed8d750182 0x20fc5cb83e30dba 0x80c404800f109e 0x19f201ec09f016a) (w 0x1c433e407980f2 0x27e64785a2810b 0x11243e48bb1093d 0x443ca40b5897e))) (q (q (w 0x2ee1c384430ae2 0x3061a2818b1769 0x2ebc13684db03ed 0x5ec06b812d04d6) (w 0x1fc206bcaf303a2 0xf2c41f410f878e 0x43e1e2810e825b 0x4b6087812d0fe5)) (q (w 0x168a0b1c6af07b5 0x342c14381698a4e 0xf6c46387dd172e 0x1b4436c83630d36) (w 0x106c13a822f074a 0x168c2fb826882d7 0x1fa4369874d11be 0x2240b5881b0b2a))))) (q (q (q (q (w 0x9641d9810f0fe2 0x23c405782ce82d7 0x2c08e40af81aa 0xf6c1f285f907be) (w 0x211444f8847015e 0x192410b8287026a 0x168c370869b0c06 0x1fa434886d10db2)) (q (w 0x1dc40448231070e 0xe94403810f0fe2 0x5ac2ca81d107fa 0x944614400b95e6) (w 0x2a8c39585f10c06 0x1a408040af8036 0x168c60a86a90112 0x1fe2034c3db0836))) (q (q (w 0x190413a846b0882 0x17e43d3873f0da6 0x237c1c383e51846 0xf6c05780f100d2) (w 0x16540e8841b074a 0x1fe2034c03715e6 0x1fac3b087f7003e 0xe941468a1b0502)) (q (w 0x7e579859503a2 0x7c143828902d1 0xd84551822b0256 0x18240988da31206) (w 0x2c03485ad172e 0x106c1d2816b006e 0x15dc012400b95e6 0xc7c136839f03da)))) (q (q (q (w 0x2e5439780270102 0x106c68684d119ce 0x12ac1b683db0dba 0x7e31285f10786) (w 0x3040eb80f70669 0x15341b1801f1036 0x17c414485db0e96 0xdb431285a307b6)) (q (w 0x2bcc2ca800b0dba 0x1a92005c3fd074a 0x1b7431280c100aa 0x1b2417e807e803f) (w 0x5041a6814903ea 0x5d40a582e3175a 0x2d414b89e3005a 0x91453484bf0892))) (q (q (w 0x965d0807d03a6 0x574282850d0771 0x168c5f583db0076 0x23bc47383ab0be2) (w 0x91444b83810e56 0x3352005c3a50016 0x253c2ce89030c1a 0x180c61440278702)) (q (w 0xb62f886090c1a 0x33540478b9710c1 0x168c144885f1016 0x5c2f98c768077) (w 0x96411585a30076 0x9445258af304b6 0xf6a01dc027048a 0x4540518b9709fe))))))) (q (q (q (q (q (q (w 0x2df440f87f5128a 0x217c405885d08e6 0x12ac01d800f070e 0xdc078802d0b32) (w 0x94412d8af317ce 0xe94013824504b2 0x94407385a2804f 0x17c4304860304b2)) (q (w 0x1ec00d8aa30e56 0x1922013c3a5004e 0xa2411583630d26 0x16743f88a4b1036) (w 0x191c36585a315e6 0x3c00b892f0c1a 0x2e00580271082 0x8bc1b185f31201))) (q (q (w 0x292c40d87f10512 0x24bc365864715e6 0x2c41f8389002e 0x17d42c28040804f) (w 0x744a0814c805b 0xf6c3b985f7011e 0xa242c78807005a 0x1674579822b04b2)) (q (w 0x9c42088e70b32 0x29fa00ec81b039e 0x2c41f822b01ea 0xd8c3a586930be2) (w 0x206c00e860907b6 0x19146d488448083 0x36a416340698b1e 0xb61ed8841005a)))) (q (q (q (w 0x210c3f88c7d100d 0x21144a080510166 0x1a4579802d0b16 0xd8c3a580410b3e) (w 0x17c430483db00aa 0x2c41f881b003a 0x1200ec0271082 0x21144a086e500a2)) (q (w 0x167c2c7858b15e6 0x20fc2d1801d04a2 0x15340f1402d8016 0x8c40e882891202) (w 0x201c00287f115e6 0x10e4263801f0212 0xf6c42083890ee2 0x167c0138da3182a))) (q (q (w 0x20fc2d1801d04a2 0x46200fc02d0016 0x33c1f2804181de 0x1d2c3a786e113a2) (w 0x211429783ff0bae 0x3054255802d003e 0x9446d1859f07b6 0x168c0138841003a)) (q (w 0x59c52b401d8ee2 0xd3c2fc867f1086 0xf6c02a827109ee 0x1d200fc4ab1036) (w 0x169406a83f7038e 0x210446f80bd003e 0x16641d58af3001e 0x211c36e87f10c06))))) (q (q (q (q (w 0x253c12c88070406 0x76005883f003a 0x208c407812510e5 0x7e05e878110d2) (w 0x16941ed85f90f4d 0xf84595806f01ca 0xc6433b8979073e 0x85c04388d705e2)) (q (w 0x1be42a6869b1a82 0x267c09a87050e1a 0xe242cc84ab001e 0x7c2c9898b017a) (w 0x2a8c4a7822b0406 0x292c3018a210eee 0xeac57986dd11be 0x1c141b183da804f))) (q (q (w 0xb9c072894d0b4a 0x11940248b2b00de 0x16642558979073e 0x7c2c980bd0712) (w 0x2a8c4a7822b0406 0x20341d58af30dba 0x288446f88030eee 0x3fc600402d8c06)) (q (w 0xb344f586f71192 0x203440884f5005a 0x12ac013876508fa 0x7c2c980bd0b32) (w 0x2a8c4a7822b0406 0x237c3018a210eee 0x215200fc3ab15e6 0x28c1ed877f172e)))) (q (q (q (w 0x2f9c09a811514b6 0x2024428826110a6 0x7c427881d0fe6 0x2a8c2cc822b0956) (w 0x253c5798a210eee 0xeac30186dd11be 0x4bc033401f801e 0x329c5cb836d11de)) (q (w 0xb60798caa804f 0x168c0168da3004d 0x9640934027803e 0x2a8c39585f10c12) (w 0x168c013807b0036 0x17dc33e401b803e 0xfc00b803b1812 0x2e5c6b282a111de))) (q (q (w 0x9e04885a30b5a 0x2884016cc0906c9 0x2794272403f91ce 0x21a449381150a0a) (w 0x159c2c58045048a 0xf6c2d186a5005a 0xeca016cc231296 0xb401f404984b2)) (q (w 0xb6079894b0b46 0x3cc01685f50075 0x2442d1802707b6 0x8c44fa40278092) (w 0x124022852f026a 0x34435483db182a 0x9c6d186cb056a 0x2bcc14481d10122)))))) (q (q (q (q (q (w 0x7bc480402d8b46 0xb4434880f0462 0x168c57981d10512 0x335460a80490712) (w 0xad406886a907b6 0x9c0488da30d96 0x26451c8bfe805b 0x273c20c805706ba)) (q (w 0x2c3c3ad8097028e 0x28dc6018c588077 0xd7462288d71472 0x30ac14e8b4f05ea) (w 0x1240688037111a 0xdc016803b03a6 0x12401386cb01a2 0x7400f801b0122))) (q (q (w 0x1b441d4400b8016 0x1fd400083630792 0x2e5c312838707b6 0x2c40f885f109e) (w 0x8bc12c81e08037 0x1fcc579859d0512 0x3c2d18625125e 0x7600b83630d26)) (q (w 0x96414487930275 0x24bc2ce8af30456 0x1a4c0e783090c4a 0x3c2d1801706c6) (w 0xf244ff401f8016 0x7c312892f0ff2 0x1b4400e83870806 0x5c005830906c6)))) (q (q (q (w 0x4ea00ec00f0b46 0x2d7c1e482890d22 0x100c49787ed15e6 0x207441184c30c8e) (w 0x6c00785a3003a 0xc7200dc00b0612 0x213c2d183630e96 0x180c1ed881f10be)) (q (w 0x7e2f886090c1a 0x9e42f84b10015 0x2d0403880d508e5 0xf2401385310b46) (w 0xe1c2c882e90fea 0x329442788610c4a 0x7c00d800b10be 0x1114255892c804f))) (q (q (w 0x130c32384030e12 0x7440e8823104a 0x6c013800f0b46 0xb5a00dc00b003e) (w 0x189449782591496 0x3c2d1860d0b3a 0x259200ec0170b5a 0xd8c45683db172e)) (q (w 0x85426486930d2e 0x2e41cc8087015a 0x1fd455680a1045e 0x329440f800b0612) (w 0x2bcc144885f0b16 0x2142668cd4803f 0x173c1b683c3083e 0x1a92013c85f0b16))))) (q (q (q (q (w 0x239c0388cd50992 0x162c013801f11de 0x2bca00fc85f0b9e 0x7c2d1803d0756) (w 0x6c1d2801d10be 0x28fa00dc00b0612 0x21cc1ed81e7017a 0xf8406a8a411046)) (q (w 0x28425580eb007a 0xeac2cc8aad15e6 0xc2430186dd0406 0x7aa00ec3a50016) (w 0x1fe405880b9010e 0xdb44398519155a 0xbb41ed8b971aca 0xffc00583091046))) (q (q (w 0x6c20d801d0b46 0x177200fca4b15e6 0x240c05e822b1ae2 0x31da013c289172e) (w 0x132401383db0bea 0xd540438cbf05ca 0x2ab405080b9022e 0x2bcc1ff800b0612)) (q (w 0x106c00e85a31812 0x1f02013ca4b0036 0x12ac1768b5f0152 0xdb41e1841f07b6) (w 0x168c579801f004e 0x7e00d841b003a 0x44411185791639 0x341648c2b02ba)))) (q (q (q (w 0x2fc1b3809d0a5e 0x2a7c3ea816515f2 0x2c1848093134e 0xf6c12283890836) (w 0x162c47385f111de 0xc44354400d8b46 0xf6c1f283ff0016 0x9e2d1858b0036)) (q (w 0x9c264831100f1 0xffc005858b001a 0x17c420d801d0b46 0x23bc1ed83e511ce) (w 0x1062006c01b003e 0x1940b68c2b048e 0x269c54f80cb06ce 0x10943fc80e90126))) (q (q (w 0xd8c1bb86eb014a 0x17c41f2800d1046 0x23bc473859f07b6 0x168c1ff801f048a) (w 0x106c0058309003a 0x1bac373400d8036 0x208c4298363003b 0x7e00d83e50016)) (q (w 0x173c65584c91861 0x7c1c783db141a 0x239c1ed85f107ca 0xffc006800b11de) (w 0x197c40e40278036 0x147c27a804e805b 0x4ec369885508da 0xbe43a68d870962))))))))) (q (q (q (q (q (q (q (w 0xddc2fb80b704ba 0x2e5c1b6820b025a 0x173c00583090b5a 0x34506801b07fe) (w 0xde0138af30512 0x207441184c312c5 0xdc1ed82ed0bea 0x2c0138af30512)) (q (w 0xb2013c00d0036 0x4b400f8377071e 0xc2401385a30dba 0x3420d80010016) (w 0x7e00d83db07ca 0xf6c00f85f90035 0xe1c2c38794803f 0x208c42987f910d2))) (q (q (w 0x1b74096841b01a6 0x6c006800b0612 0x239c57980d51316 0x168c301801f172e) (w 0x684567402d804e 0xb401e84b107fa 0x82c4c58af31496 0x16b45cb80d511ce)) (q (w 0x180c36e812d003e 0xc2400680270b46 0x189c006c01b0016 0xf1407d8a668037) (w 0xd8c40e881f0fda 0x1d343a586950da6 0x4006800b148e 0x2bcc1228920803f)))) (q (q (q (w 0xf6c30185a3003e 0xf0c00d85f10c12 0x3425f844915c6 0xfcc1bb8102804f) (w 0x2dec0428a491006 0x5fc57982e70b1e 0x23e4208822b048a 0x168c01389210712)) (q (w 0x17c4304860307b6 0x112457183c30036 0x340058309097e 0x15740c4819e8037) (w 0x34ec2e885d30216 0x1d943f5880d079e 0x1bac18488f10b5a 0x2c1bb83630e36))) (q (q (w 0x2c01a8180804f 0x1414214402d8712 0xf2c016403589ca 0x9c01a87f7005b) (w 0xd8c35d88f106ee 0x163c57980510226 0x2fb42d688fd0cfa 0x9fc00583090032)) (q (w 0x9e00685a30036 0x1fd442e83d71015 0x163c5798051004e 0x2fb447e867d0226) (w 0xc2400680190b46 0x6c13f85ad0016 0x13e46d3881e804f 0x23cc40f40358016))))) (q (q (q (q (w 0xc64585f90602 0x23c41158073006a 0x253c0568a31017a 0x1b7410189230756) (w 0x3400c827f004e 0x9e00d800b0612 0x11cc08a86211a81 0x38a01ac81f10ba)) (q (w 0x17dc01a4037838e 0x35945cb80190006 0x1cc481822b1496 0xc2400d836d015a) (w 0x3401b85a30016 0xe01383db11de 0x15c41bb802d155d 0x11cc23e81070d7a))) (q (q (w 0x19f4388874d0022 0x163c00189010bb2 0x8ac01b85a30512 0x2f44788af31496) (w 0x18241b688ef1206 0x9c1ed8b971aca 0x2c18483890032 0x1a001c01b001a)) (q (w 0x1b4c4e886ed031e 0x1fdc1bb80c70daa 0x5c1b688ef10ba 0xc428800b07b6) (w 0xfaa003c01b0efa 0x3b400783ab1b4e 0x1c2d6827f09ee 0xc2447884d5017a)))) (q (q (q (w 0x208400188510016 0x31c42e40078036 0x1b4400786dd0756 0xf6c611836301da) (w 0x2084003886b172e 0x512003c0030036 0x168c57987ed0512 0x2c007892f0c8e)) (q (w 0x7200cc003103a 0x440f811d07ca 0x1e5c282881d0032 0x1c001800b07b6) (w 0x58465b80ba8033 0x333441287ed14fa 0xcfc09680bd103a 0x6c005830911e2))) (q (q (w 0x9d200ecaf30006 0x4c42a87fb01fa 0xddc00e806d0b0e 0xcfc0968af31496) (w 0xdb403b88ef017a 0xc0038019172e 0x6c005830911e2 0x1fac6a18af2800f)) (q (w 0x2e5c1b688ef1022 0x2c1e2838702c6 0x2c40580cd06ee 0x203400188091006) (w 0x3b200cc01b08fa 0x11f400c800f00ee 0xc240038803101a 0x1e001801b0016)))))) (q (q (q (q (q (w 0x23200cc5a506f5 0xa3c0718ae90936 0x192c3d3401d91c2 0x168c36e83e5025a) (w 0xc241ed80e70002 0x9e001801b0016 0x9a016c0330575 0x8ac00583771206)) (q (w 0xeb404f4027800e 0x213c239880b0466 0xc00d8027103e 0x1c1158931000e) (w 0x130c06287ec800f 0x9c42614027903a 0x1144609874b0dc6 0x402d85db087e))) (q (q (w 0xf6c6118289003e 0x168c5078af31496 0x248c09e8d0b0e12 0x34003818b098e) (w 0x2bda003c0030036 0x207c3fa83630792 0x14b400083870bf2 0x1894001800b07b6)) (q (w 0x7e57980070be2 0x56462f8125018d 0x14640098af30da2 0xce0058309025a) (w 0x4e201acd0f10a1 0xae413681e502aa 0x192458b81bf050e 0x1b644e8869b0aae)))) (q (q (q (w 0x165413a80890daa 0x1fdc0ad87fa806f 0xd42ca80370fd6 0x17c401986f9040a) (w 0x1464005837715e6 0x19a409084d88067 0xd437b8701117a 0x15b41c3880910aa)) (q (w 0x23c428c80130066 0x2c184812d017a 0x298c19f812d004e 0x641fd84f31412) (w 0x1894001848901c6 0x2444005830911e2 0x6c00680070be2 0x7c5cb8a4b15e6))) (q (q (w 0x4c0af85a28027 0x23c4001801f172e 0x17c4488800b0612 0x4e00d800d000e) (w 0x163400cc01d0b45 0x8cc479815b07b6 0x202c3fa8861070e 0x207c652884f10ba)) (q (w 0x244431280030036 0x91400680070be2 0x17dc00c83da803b 0x305200cc2450bf2) (w 0x7e2f88b97176e 0xc00680190039 0x4c00f8019800e 0x5a006c00d000e))))) (q (q (q (q (w 0x1c006800f045a 0x3e0a887f4801b 0x168c3688c970705 0x11cc00c85f7090e) (w 0x2e5c00b80bd020e 0x441308c2304fe 0xc00d800d0ac2 0xe00385f10c4a)) (q (w 0x8406d400791be 0x2ada006c0030d96 0xc36581ad158a 0xc12889030b46) (w 0x5e6d180028027 0xc4048ac51955 0x6e1f283108033 0x162c005803119aa))) (q (q (w 0x1b2c60a83db0026 0x12242d180170b3a 0x202a00ec00304a2 0xf6c60a801d0036) (w 0x168c2c58013002e 0x122400186cb0016 0x760018251129e 0x3352010c88d0005)) (q (w 0x256c1e287f50056 0xe1c01085f10c12 0x168c00186cb0016 0x122400e80070026) (w 0x1fac56286a88027 0x9e406440218006 0x297c681806502e2 0x645c980210102)))) (q (q (q (w 0x4c4468da30b3e 0x2c184801d000e 0x122400186cb04a2 0xf0c01584d28027) (w 0x1224001800b0612 0x10200cc01302a6 0xf943a5850b0dc2 0xf6c1ff80b702ba)) (q (w 0x17dc3b0852f0b16 0xc36580190fea 0x5e00b80070b46 0x274437882d1033d) (w 0x14bc2eb874f0ea2 0xa00cc775109e 0x55c2eb401d8816 0x4c25a8bed0002))) (q (q (w 0x16441d280170016 0xc36586650b9e 0x9ec1d340218912 0x82013c0030c12) (w 0x134c01383db1b16 0xc240a98489003a 0x182010c00b0026 0x22c4568133014e)) (q (w 0x2bcc36a805d051e 0x180c1c382650752 0x164400080210b46 0xc36583a50792) (w 0x9c1ed8017096a 0x54c244801d09a6 0x8600583090026 0x62018c1370005))))))) (q (q (q (q (q (q (w 0x841ed8017096a 0xc42e78c150b16 0x134c01380030d96 0x4c0a98489003a) (w 0x7c200cc00b0612 0x14bc2eb874d0036 0x30542c583db002e 0x9c36580310b9e)) (q (w 0x7426980030032 0xc2400981530912 0x2e3c02c40178016 0x16ac02582e30a26) (w 0xa1c0ee8297161e 0x20c32285d915e6 0x2be40de829f0e9a 0xffc4e7866503e2))) (q (q (w 0x2e4c00b83fb0002 0xc42e7858b182a 0x134c01383db0042 0x12240098153003a) (w 0x1b2c128800b0612 0x10e400140018006 0xc3658a708027 0x153428780d8802f)) (q (w 0x14c1e687791202 0x21746d183db0a0a 0x1fd4118828903a2 0x244c0028af31016) (w 0x442f80c10026 0x173c00b80030d96 0xc128859d0be2 0x4c4a785a28027)))) (q (q (q (w 0x252009c00304a2 0x4e001801311be 0x16ac0a1878d09d5 0x43408f804d029e) (w 0x15e401186a101ae 0x126417f849d0e96 0xa2452380830186 0x1457980ad0012)) (q (w 0x3044908913058a 0xe24009800b0612 0x16742f88da30b3e 0xc46f85a304a2) (w 0x15346ce8868800b 0x29402686eb05c6 0x2bb44fd87f90106 0x17c41c480130016))) (q (q (w 0x217c1f282510b3a 0xf6c3658001000a 0x2d92004c0031b46 0x90401781d518f2) (w 0xe641aa84d30dbe 0xe24184800908c6 0x16742f8852110e6 0x168c128859f0956)) (q (w 0x1b2c42f800b11be 0x40018da307b6 0x46c2694009800a 0x6d457680a1052e) (w 0xc24025804704ee 0x167c1c486cb0016 0x140018da304a2 0x1214091809a802f))))) (q (q (q (q (w 0x31444348ac5053e 0x1ba42a688d31b3a 0x1fe40a780a50dd6 0x5c0048bcf013a) (w 0xc241f2852110e6 0x17c41c480130016 0x9442cf84ab0b3a 0x368c1ed88df0b46)) (q (w 0x1400186cb10be 0x13dc02140058002 0x1b8408e89d507be 0x1b9c37686eb0d7a) (w 0x203c1ed81e707ca 0x2b1401387f919be 0x4c184845d0056 0x217c00583c506ee))) (q (q (w 0x214c1c380030d96 0x3672004c001000a 0x2c0f383e509be 0x214c00186cb10be) (w 0x40048869000a 0x2bcc27a846c802f 0x3405e88730b46 0xf6c5cb836d000e)) (q (w 0x2443484b7002e 0x1b2c000885f06ee 0x8a2000c00b0006 0x42798a3105b6) (w 0x2d5406e802c800f 0x180c055828f174e 0x38461285ab0046 0x141288ba1001a)))) (q (q (q (w 0x2600180010182 0x4c05d8aef1311 0x361c3800b0792 0x2e8400481051221) (w 0x21740068af30013 0x2f400583090072 0x213c00080c10fea 0xc3658861000a)) (q (w 0x2bcc00a85a2801b 0x9440589190be2 0x3456284bf160a 0xc243fa884f10c2) (w 0x1436582510016 0x3600180010182 0x1f44c2800702b9 0x17c42d185ab141e))) (q (q (w 0xf6c48c8ad30e3e 0x12fc2248b05004a 0x2c1848ac5004e 0x30400286cb04a2) (w 0x3405e80030002 0x168c507815c800f 0x182430183db181a 0x3405e80050be2)) (q (w 0x4fc5cd4015800e 0x94406f81290af2 0xc00080c10d96 0x30341f28028802f) (w 0x4c478801707b6 0xc24006812d017a 0x406080050016 0x25fc00a80070006)))))) (q (q (q (q (w 0x240008003002a 0x30401c8005000e 0x2c18480030002 0x23c40098028800f) (w 0x74c6ad86cb004a 0x140058309025a 0xf9400180010182 0x260038b9707b6)) (q (w 0x21443fb877d01f1 0x241bb8505101a 0x23c400f8b9707b6 0x2c18486cb004a) (w 0x2b942d485a31ab6 0x3040028ba103a6 0x1c00084510006 0x2600186cb158e))) (q (q (w 0x3600186cb158d 0xb9c043806b1839 0x168c03e821f1092 0x114457285a90826) (w 0x1b2c012872d0046 0x94400381d31ab6 0x4b400485291742 0x140058309001a)) (q (w 0x2600180010182 0x18c1ef801103d9 0x1b4c2a686e10e9a 0xe1c2c680090da2) (w 0x168c365801f0026 0x2e840e98ae50b52 0x114400180c1000a 0xf6c00683e50002)))) (q (q (q (w 0x17a004c007172e 0x243f988511432 0x942d485a3001a 0x2e8400f8d5b15ca) (w 0x1b2c005830903a6 0x114400180c1000a 0x1c5cb83db0002 0x213c09681f88013)) (q (w 0x304002800b0612 0x1d4437883db0002 0x305400982890bb6 0x2e5c00186cb0b9e) (w 0x24579858f000e 0x2c1f2899c801b 0x176c3a886f107b6 0x173c60a80130512))) (q (q (w 0x1c5cb80030d96 0x340048af30b1e 0x176c3a686d3001e 0x173c144858f182a) (w 0x1400986cb0016 0xf6c00180010182 0x245798007172e 0x53c8003026e)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h29 h32 h33 h39 h45 h56 h60 h96 h106 h108 h122 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u77 := (R u13 Z580 13)
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u42 := (R u106 Z2117 106)
  have u109 := (R u45 Z2276 45)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4031,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,Z1322,Z2388,Z3296⟩,⟨⟨(R u106 Z463 106),(R Z4165 u60 60),(R u106 Z463 106),(R u106 Z463 106)⟩,Z1525,(R Z2589 u122 122),Z3547⟩,⟨(R u65 Z826 65),Z1789,Z2761,Z3783⟩,⟨Z1034,(R Z2061 u120 120),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4056,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1370 u123 123),Z2457,Z3331⟩,⟨Z528,(R u96 Z1620 96),(R Z2641 u123 123),Z3591⟩,⟨Z878,(R Z1847 u108 108),(R Z2801 u120 120),Z3830⟩,⟨(R u70 Z1099 70),(R (R u106 Z2168 106) u122 122),(R (R Z3103 u108 108) u123 123),Z3949⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4105,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u96 Z1406 96),(R u57 Z2490 57),Z3388⟩,⟨Z565,(R u65 Z1673 65),Z2676,Z3658⟩,⟨Z929,(R u6 Z1918 6),(R Z2855 u120 120),Z3877⟩,⟨(R u56 Z1176 56),(R (R Z2221 u108 108) u123 123),Z3199,Z3982⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4142,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u29 Z1430 29),Z2560,Z3472⟩,⟨(R u71 Z721 71),(R u106 Z1733 106),Z2729,Z3733⟩,⟨Z973,(R u71 Z1997 71),(R u57 Z2916 57),Z3903⟩,⟨Z1274,Z2329,Z3241,(R Z4009 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1333,Z2415,(R u96 Z3303 96)⟩,⟨Z484,(R u29 Z1547 29),Z2594,Z3566⟩,⟨(R u65 Z834 65),Z1799,(R u56 Z2766 56),Z3789⟩,⟨(R u6 Z1060 6),(R u121 (R u106 Z2093 106) 121),(R (R Z2972 u42 42) u60 60),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4061,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1374 u123 123),Z2461,Z3339⟩,⟨Z534,(R u96 Z1626 96),(R Z2646 u123 123),Z3620⟩,⟨Z889,Z1852,Z2806,Z3837⟩,⟨Z1105,Z2181,(R u121 Z3142 121),Z3963⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4110 u60 60),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1410,(R u121 Z2516 121),Z3415⟩,⟨(R Z577 u108 108),(R u65 Z1682 65),Z2683,Z3665⟩,⟨Z939,(R u70 Z1938 70),(R u56 Z2862 56),Z3881⟩,⟨(R Z1212 u120 120),Z2232,(R Z3207 u122 122),Z3986⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4147,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u29 (R u13 Z1445 13) 29),Z2564,Z3503⟩,⟨Z739,Z1754,Z2748,Z3758⟩,⟨Z981,(R u71 Z2003 71),(R u57 Z2921 57),Z3907⟩,⟨Z1293,Z2343,(R Z3259 u123 123),Z4014⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,Z1342,Z2427,Z3318⟩,⟨Z506,(R u96 Z1569 96),Z2618,Z3572⟩,⟨Z856,Z1822,Z2784,Z3803⟩,⟨(R u6 Z1074 6),(R u121 Z2106 121),(R u57 Z3013 57),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4069,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1383,Z2475,Z3375⟩,⟨Z550,(R u96 Z1633 96),(R u56 Z2653 56),Z3642⟩,⟨Z896,Z1890,Z2817,Z3854⟩,⟨(R u71 Z1148 71),Z2193,(R Z3179 u61 61),(R Z3973 u60 60)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4125,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u96 Z1414 96),(R u121 Z2525 121),Z3427⟩,⟨(R u70 Z673 70),(R (R Z1715 u33 33) u42 42),Z2693,Z3718⟩,⟨Z950,(R u70 Z1946 70),(R u56 Z2874 56),Z3885⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u45 Z2277 45),Z3228,Z3996⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4152,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u29 Z1488 29),Z2570,Z3512⟩,⟨(R u96 Z771 96),Z1774,Z2752,Z3762⟩,⟨Z993,Z2022,(R u57 Z2928 57),Z3915⟩,⟨Z1303,Z2369,Z3264,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4048,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1347,(R Z2432 u109 109),Z3322⟩,⟨Z521,(R Z1586 u93 93),Z2626,Z3578⟩,⟨(R Z868 u17 17),Z1828,Z2788,Z3826⟩,⟨(R u70 Z1091 70),(R u106 Z2161 106),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3943⟩⟩,⟨⟨⟨Z189,(R Z4074 u60 60),Z189,Z189⟩,(R u96 Z1402 96),(R Z2484 u108 108),Z3382⟩,⟨Z554,(R u96 Z1637 96),(R u56 Z2660 56),Z3652⟩,⟨(R (R Z921 u17 17) u23 23),(R u6 Z1909 6),Z2846,Z3873⟩,⟨(R u71 Z1155 71),Z2214,(R Z3183 u61 61),Z3978⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4130,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 Z1419 96),(R u121 Z2532 121),Z3436⟩,⟨(R u70 Z679 70),(R u106 Z1724 106),(R Z2721 u61 61),Z3724⟩,⟨Z958,(R u70 Z1951 70),(R u56 Z2883 56),Z3897⟩,⟨(R u121 Z1257 121),(R u45 (R u13 Z2285 13) 45),(R Z3233 u61 61),Z4002⟩⟩,⟨⟨⟨(R u106 Z451 106),Z4157,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u96 Z1519 96),Z2580,Z3524⟩,⟨(R u96 Z784 96),Z1780,(R u56 Z2756 56),Z3776⟩,⟨Z1003,(R Z2033 u39 39),(R u121 Z2941 121),Z3923⟩,⟨(R Z1318 u122 122),(R Z2379 u109 109),(R u56 Z3278 56),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1328,(R u45 Z2394 45),(R u96 Z3297 96)⟩,⟨⟨(R u106 Z466 106),(R Z4166 u60 60),(R u106 Z466 106),(R u106 Z466 106)⟩,Z1526,(R Z2591 u122 122),Z3550⟩,⟨(R u65 Z828 65),Z1794,Z2762,Z3784⟩,⟨Z1037,(R Z2063 u120 120),(R u57 Z2951 57),Z3928⟩⟩,⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R Z1371 u123 123),Z2458,Z3333⟩,⟨Z529,(R u96 Z1622 96),(R Z2642 u123 123),Z3593⟩,⟨Z880,(R Z1849 u108 108),(R Z2802 u120 120),Z3831⟩,⟨(R u70 Z1100 70),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3104 u108 108) u122 122),Z3955⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4106,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u96 Z1407 96),(R u57 Z2493 57),Z3390⟩,⟨Z567,(R u65 Z1676 65),Z2677,Z3660⟩,⟨Z931,(R u6 Z1920 6),(R Z2856 u120 120),Z3878⟩,⟨(R (R Z1184 u23 23) u32 32),(R Z2222 u123 123),Z3204,Z3983⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4144 u60 60),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u29 (R u13 Z1431 13) 29),Z2561,Z3495⟩,⟨(R u71 Z729 71),(R u106 Z1736 106),Z2730,Z3735⟩,⟨Z975,(R u71 Z1999 71),(R u57 Z2917 57),Z3904⟩,⟨Z1290,(R u45 Z2331 45),Z3251,(R Z4010 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1334,Z2416,(R u96 Z3306 96)⟩,⟨(R (R Z495 u9 9) u15 15),(R u96 Z1565 96),Z2595,Z3568⟩,⟨(R u65 Z835 65),Z1800,(R u56 Z2767 56),Z3791⟩,⟨(R u6 Z1069 6),(R u121 (R u106 Z2098 106) 121),(R u57 Z3010 57),Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4062,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1375,Z2464,Z3341⟩,⟨Z537,(R u96 Z1628 96),Z2647,Z3632⟩,⟨Z892,(R u45 Z1860 45),(R u56 Z2807 56),Z3839⟩,⟨(R u71 Z1142 71),Z2185,(R (R Z3155 u93 93) u109 109),Z3965⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4111,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1411,(R u121 Z2519 121),Z3417⟩,⟨(R Z578 u108 108),Z1687,Z2687,Z3689⟩,⟨Z942,(R u70 Z1940 70),(R u56 Z2863 56),Z3882⟩,⟨Z1216,Z2241,(R Z3209 u122 122),Z3991⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4148,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R u29 Z1450 29) u61 61),Z2565,Z3508⟩,⟨(R (R (R Z760 u14 14) u15 15) u32 32),(R (R Z1768 u33 33) u39 39),Z2749,Z3759⟩,⟨Z984,(R u71 Z2004 71),(R u57 Z2922 57),Z3908⟩,⟨Z1294,(R u106 Z2366 106),(R Z3260 u123 123),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4045 u60 60),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1344,(R Z2429 u109 109),Z3319⟩,⟨Z510,(R u96 Z1570 96),Z2619,Z3574⟩,⟨Z858,Z1823,Z2785,Z3805⟩,⟨(R u6 Z1076 6),(R u106 Z2148 106),(R u57 Z3014 57),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4070,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1389,Z2477,Z3376⟩,⟨Z551,(R u96 Z1634 96),(R u56 Z2654 56),Z3644⟩,⟨Z898,(R (R Z1900 u69 69) u109 109),Z2843,Z3861⟩,⟨(R u71 Z1150 71),Z2194,(R Z3180 u61 61),(R Z3974 u60 60)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4126,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1415,(R u121 Z2528 121),Z3432⟩,⟨(R u70 Z674 70),(R (R Z1718 u33 33) u42 42),(R Z2696 u120 120),Z3719⟩,⟨Z951,(R u70 Z1947 70),(R u56 Z2880 56),Z3886⟩,⟨(R u121 Z1246 121),(R u45 Z2278 45),Z3229,Z3999⟩⟩,⟨⟨⟨Z421,Z4153,Z421,Z421⟩,(R u29 Z1490 29),Z2571,Z3514⟩,⟨(R u96 Z775 96),Z1775,Z2753,Z3763⟩,⟨Z998,(R u56 Z2023 56),(R (R u57 Z2929 57) u61 61),Z3916⟩,⟨Z1309,Z2371,(R u56 Z3266 56),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4051,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1348,Z2435,Z3324⟩,⟨Z522,(R u96 Z1615 96),Z2627,Z3579⟩,⟨Z873,Z1831,Z2796,Z3827⟩,⟨(R u70 Z1093 70),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R Z3100 u122 122) u123 123),Z3945⟩⟩,⟨⟨⟨Z190,Z4075,Z190,Z190⟩,Z1403,(R Z2486 u108 108),Z3384⟩,⟨Z556,(R u96 Z1638 96),Z2663,Z3653⟩,⟨(R (R Z924 u17 17) u23 23),(R u6 Z1912 6),Z2847,Z3874⟩,⟨(R u71 Z1156 71),(R (R Z2217 u108 108) u123 123),Z3186,Z3979⟩⟩,⟨⟨⟨Z315,Z4131,Z315,Z315⟩,(R u96 Z1420 96),Z2537,Z3437⟩,⟨(R Z682 u77 77),(R u106 Z1727 106),(R Z2722 u61 61),Z3725⟩,⟨Z962,(R u71 Z1991 71),(R u56 Z2884 56),Z3899⟩,⟨(R u121 Z1258 121),(R u45 Z2287 45),(R Z3234 u61 61),Z4003⟩⟩,⟨⟨⟨Z453,(R Z4159 u60 60),Z453,Z453⟩,(R u96 Z1520 96),Z2583,Z3534⟩,⟨Z787,Z1783,(R u56 Z2757 56),Z3778⟩,⟨Z1004,Z2042,(R u121 Z2942 121),Z3924⟩,⟨(R Z1319 u122 122),Z2382,Z3291,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4033,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1330,Z2413,(R u96 Z3300 96)⟩,⟨⟨Z468,Z4167,Z468,Z468⟩,(R Z1532 u93 93),(R Z2592 u122 122),Z3563⟩,⟨(R u65 Z830 65),Z1795,(R u56 Z2764 56),Z3786⟩,⟨(R (R Z1051 u69 69) u93 93),Z2064,(R u57 Z2953 57),Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4058,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1372 u123 123),Z2459,Z3335⟩,⟨Z531,(R u96 Z1623 96),(R Z2644 u123 123),Z3596⟩,⟨Z882,(R Z1850 u108 108),(R Z2803 u120 120),Z3833⟩,⟨(R u70 Z1102 70),Z2170,(R u121 Z3132 121),Z3959⟩⟩,⟨⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),Z4107,(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,(R u96 Z1408 96),(R u57 Z2499 57),Z3412⟩,⟨(R Z575 u108 108),(R u65 Z1679 65),Z2681,Z3661⟩,⟨Z933,(R u6 Z1923 6),(R Z2857 u120 120),Z3879⟩,⟨(R u96 Z1191 96),Z2228,(R Z3205 u122 122),Z3984⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4145,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u29 (R u13 Z1436 13) 29),Z2562,Z3500⟩,⟨(R u71 Z730 71),Z1742,Z2735,Z3739⟩,⟨Z976,(R u71 Z2000 71),(R u57 Z2918 57),Z3905⟩,⟨Z1291,(R u45 Z2332 45),Z3257,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4041,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1336,Z2418,(R u96 Z3309 96)⟩,⟨(R Z498 u9 9),(R u96 Z1566 96),Z2615,Z3569⟩,⟨Z840,Z1810,(R u56 Z2768 56),Z3792⟩,⟨(R u6 Z1071 6),(R u121 (R u106 Z2100 106) 121),(R u57 Z3011 57),Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4065,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1377,Z2465,Z3372⟩,⟨Z540,(R u96 Z1629 96),(R u56 Z2648 56),Z3635⟩,⟨Z894,(R (R (R Z1875 u5 5) u33 33) u39 39),(R u56 Z2808 56),Z3840⟩,⟨(R u71 Z1144 71),Z2191,Z3158,Z3967⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4112,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u96 Z1412 96),(R u121 Z2522 121),Z3422⟩,⟨(R Z579 u108 108),Z1693,Z2688,Z3696⟩,⟨Z945,(R u70 Z1941 70),(R u56 Z2866 56),Z3883⟩,⟨(R u57 Z1220 57),(R (R Z2247 u42 42) u60 60),(R Z3210 u122 122),Z3992⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4150 u60 60),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1481,Z2567,Z3509⟩,⟨(R (R (R Z763 u14 14) u15 15) u32 32),(R (R Z1769 u33 33) u39 39),Z2750,Z3760⟩,⟨Z987,Z2005,(R u57 Z2926 57),Z3909⟩,⟨Z1295,(R u106 Z2367 106),(R Z3262 u123 123),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4046,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1345,(R Z2430 u109 109),Z3320⟩,⟨Z516,Z1578,Z2620,Z3575⟩,⟨Z860,Z1824,Z2786,Z3806⟩,⟨Z1079,(R u106 Z2150 106),(R u57 Z3015 57),Z3940⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,(R (R Z1398 u32 32) u60 60),(R Z2482 u108 108),Z3378⟩,⟨Z552,(R u96 Z1635 96),Z2657,Z3645⟩,⟨Z907,(R (R Z1902 u69 69) u109 109),Z2844,Z3866⟩,⟨(R u71 Z1152 71),Z2195,(R Z3181 u61 61),Z3975⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4127,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1416,(R u121 Z2529 121),Z3433⟩,⟨(R u70 Z676 70),(R u106 Z1721 106),Z2700,Z3721⟩,⟨Z952,(R u70 Z1949 70),(R u56 Z2881 56),Z3895⟩,⟨(R u121 Z1251 121),(R u45 (R u13 Z2280 13) 45),Z3231,Z4000⟩⟩,⟨⟨⟨(R (R (R Z443 u9 9) u14 14) u42 42),(R Z4155 u60 60),(R (R (R Z443 u9 9) u14 14) u42 42),(R (R (R Z443 u9 9) u14 14) u42 42)⟩,Z1499,Z2573,Z3515⟩,⟨(R u96 Z777 96),Z1777,(R u56 Z2754 56),Z3767⟩,⟨Z1001,(R u56 Z2025 56),(R u121 Z2939 121),Z3919⟩,⟨Z1312,(R u106 Z2372 106),Z3267,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4053,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1356,Z2437,Z3327⟩,⟨Z526,(R u96 Z1617 96),Z2630,Z3581⟩,⟨Z875,Z1837,Z2797,Z3828⟩,⟨(R u70 Z1095 70),(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3947⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4076,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1404,(R Z2487 u108 108),Z3385⟩,⟨Z559,(R u96 Z1639 96),(R u56 Z2666 56),Z3654⟩,⟨Z926,(R u6 Z1914 6),Z2849,Z3875⟩,⟨Z1158,(R (R Z2219 u108 108) u123 123),Z3187,Z3980⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4140,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1421,Z2541,Z3439⟩,⟨(R u71 Z717 71),(R u106 Z1730 106),(R Z2724 u61 61),Z3727⟩,⟨Z964,(R u71 Z1993 71),(R u56 Z2885 56),Z3900⟩,⟨(R Z1263 u93 93),(R u45 (R u13 Z2291 13) 45),(R Z3237 u61 61),Z4004⟩⟩,⟨⟨⟨(R u106 Z457 106),Z4160,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u96 Z1522 96),Z2586,Z3545⟩,⟨(R u65 Z821 65),Z1784,Z2758,Z3780⟩,⟨(R u29 Z1013 29),Z2048,(R u121 Z2943 121),Z3925⟩,⟨(R Z1320 u122 122),(R u45 Z2383 45),Z3293,(R Z4029 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4036,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1332,Z2414,Z3302⟩,⟨Z474,Z1534,(R Z2593 u122 122),Z3564⟩,⟨(R u65 Z832 65),Z1798,(R u56 Z2765 56),Z3787⟩,⟨Z1057,(R u57 (R u45 Z2076 45) 57),(R u57 Z2955 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4060 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1373 u123 123),Z2460,Z3337⟩,⟨Z533,(R u96 Z1625 96),(R Z2645 u123 123),Z3613⟩,⟨Z886,(R Z1851 u108 108),(R Z2805 u120 120),Z3835⟩,⟨(R u70 Z1103 70),Z2179,(R u121 Z3136 121),Z3960⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4108,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1409,(R (R Z2511 u17 17) u33 33),Z3413⟩,⟨(R Z576 u108 108),(R u65 Z1681 65),Z2682,Z3663⟩,⟨Z935,(R u6 Z1925 6),(R u56 Z2861 56),Z3880⟩,⟨(R u96 Z1200 96),Z2230,(R Z3206 u122 122),Z3985⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4146,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u29 (R u13 Z1442 13) 29),Z2563,Z3501⟩,⟨(R u71 Z732 71),Z1746,Z2747,Z3756⟩,⟨Z977,(R u71 Z2002 71),(R u57 Z2920 57),Z3906⟩,⟨Z1292,(R u45 Z2337 45),(R Z3258 u123 123),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1339,Z2425,Z3317⟩,⟨(R (R Z500 u9 9) u15 15),(R u96 Z1567 96),Z2616,Z3570⟩,⟨Z845,Z1821,Z2771,Z3801⟩,⟨(R u6 Z1073 6),(R u121 Z2104 121),(R u57 Z3012 57),Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1378,Z2470,Z3373⟩,⟨Z549,(R u96 Z1630 96),Z2651,Z3641⟩,⟨Z895,Z1879,(R u56 Z2811 56),Z3849⟩,⟨(R u71 Z1146 71),Z2192,Z3175,Z3969⟩⟩,⟨⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z4124,(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,(R u96 Z1413 96),(R u121 Z2523 121),Z3425⟩,⟨(R u70 Z670 70),Z1705,Z2689,Z3716⟩,⟨Z947,(R u70 Z1944 70),(R u56 Z2868 56),Z3884⟩,⟨(R u57 (R u29 Z1223 29) 57),(R (R Z2249 u42 42) u60 60),Z3211,Z3995⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4151,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u29 Z1486 29),Z2568,Z3510⟩,⟨(R u96 Z768 96),(R (R Z1772 u33 33) u39 39),Z2751,Z3761⟩,⟨Z990,Z2011,(R u57 Z2927 57),Z3910⟩,⟨Z1301,(R u106 Z2368 106),(R Z3263 u123 123),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4047,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1346,(R Z2431 u109 109),Z3321⟩,⟨Z519,Z1579,Z2623,Z3577⟩,⟨Z863,Z1825,Z2787,Z3823⟩,⟨(R u70 Z1089 70),(R u106 Z2152 106),Z3096,Z3941⟩⟩,⟨⟨⟨Z188,Z4072,Z188,Z188⟩,(R (R Z1400 u32 32) u60 60),(R Z2483 u108 108),Z3380⟩,⟨Z553,(R u96 Z1636 96),(R u56 Z2659 56),Z3651⟩,⟨(R (R Z919 u17 17) u23 23),Z1905,Z2845,Z3868⟩,⟨(R u71 Z1153 71),Z2196,(R Z3182 u61 61),Z3977⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4129 u60 60),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1417,(R u121 Z2531 121),Z3434⟩,⟨(R u70 Z677 70),Z1722,Z2712,Z3722⟩,⟨Z957,(R u70 Z1950 70),(R u56 Z2882 56),Z3896⟩,⟨(R u121 Z1252 121),(R u45 Z2281 45),(R Z3232 u61 61),Z4001⟩⟩,⟨⟨⟨(R (R (R Z446 u9 9) u14 14) u42 42),Z4156,(R (R (R Z446 u9 9) u14 14) u42 42),(R (R (R Z446 u9 9) u14 14) u42 42)⟩,(R u96 Z1518 96),Z2579,Z3519⟩,⟨(R u96 Z781 96),Z1778,(R u56 Z2755 56),Z3775⟩,⟨Z1002,(R u56 Z2028 56),(R u121 Z2940 121),Z3920⟩,⟨(R Z1317 u122 122),(R u106 Z2374 106),(R u56 Z3272 56),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4055,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1365,Z2456,Z3328⟩,⟨Z527,(R u96 Z1619 96),Z2639,Z3589⟩,⟨Z876,Z1841,(R Z2800 u120 120),Z3829⟩,⟨(R u70 Z1097 70),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3948⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4103,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1405,Z2488,Z3386⟩,⟨Z564,(R u65 Z1670 65),Z2675,Z3656⟩,⟨Z928,(R u6 Z1915 6),Z2850,Z3876⟩,⟨Z1163,(R (R Z2220 u108 108) u123 123),Z3194,Z3981⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4141,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1425,Z2548,Z3469⟩,⟨(R u71 Z720 71),Z1731,Z2728,Z3729⟩,⟨Z972,(R u71 Z1994 71),(R u57 Z2914 57),Z3901⟩,⟨Z1269,(R (R u45 Z2297 45) u61 61),Z3240,Z4005⟩⟩,⟨⟨⟨(R u106 Z460 106),Z4161,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u96 Z1523 96),(R Z2588 u122 122),Z3546⟩,⟨(R u65 Z824 65),Z1786,Z2760,Z3782⟩,⟨(R (R (R Z1027 u5 5) u17 17) u23 23),(R Z2060 u120 120),(R u121 Z2944 121),Z3926⟩,⟨(R Z1321 u122 122),(R u45 Z2385 45),(R u96 Z3294 96),Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
