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
private def s1866953 : Store4 := (node (node (node (node (node (lf 17314136068) (lf 140203773452495) (lf 17314136068) (lf 17314136068)) (node (lf 125906229469349) (lf 3408231) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551833759) (lf 117659958689846) (lf 140200551833759) (lf 140200551833759)) (lf 140202833862871)) (node (node (lf 1207006484530069508) (lf 16712007864) (lf 1207006484530069508) (lf 1207006484530069508)) (node (lf 16040452263) (lf 1089553) (lf 16040452263) (lf 16040452263)) (node (lf 128107132035269) (lf 16913317990) (lf 128107132035269) (lf 128107132035269)) (lf 15772442819)) (node (node (lf 12147925139) (lf 3195139) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 15704342535) (lf 1499191) (lf 1499191)) (lf 16040845519) (lf 7047274569)) (node (node (lf 12819112095) (lf 3473719) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297269) (lf 98967321215016) (lf 136901614297269) (lf 136901614297269)) (lf 103367511405016791359471638) (lf 1941613))) (node (node (node (lf 873787397950718084) (lf 2056419) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1384489) (lf 3482023) (lf 1384489) (lf 1384489)) (node (lf 13624713411) (lf 16912924726) (lf 13624713411) (lf 13624713411)) (lf 123710025212113)) (node (node (lf 18119524358) (lf 139104127525053) (lf 18119524358) (lf 18119524358)) (node (lf 434227) (lf 15301640197) (lf 434227) (lf 434227)) (lf 13758980293) (lf 130307766132933)) (node (node (lf 118209782210711) (lf 3547567) (lf 118209782210711) (lf 118209782210711)) (node (lf 855785096552530086) (lf 12080021521) (lf 855785096552530086) (lf 855785096552530086)) (lf 712787) (lf 136904835916005)) (node (node (lf 14966841503) (lf 3440961) (lf 14966841503) (lf 14966841503)) (node (lf 136901614280857) (lf 125355600674856) (lf 136901614280857) (lf 136901614280857)) (lf 122060220711062) (lf 130307900350669))) (node (node (node (lf 1105927) (lf 1728691) (lf 1105927) (lf 1105927)) (node (lf 7181017131) (lf 3449251) (lf 7181017131) (lf 7181017131)) (node (lf 13490495683) (lf 126458199326806) (lf 13490495683) (lf 13490495683)) (lf 123709823778976)) (node (node (lf 927837191354318982) (lf 140204578824415) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12148170899) (lf 2080773) (lf 12148170899) (lf 12148170899)) (lf 15906513101) (lf 108203214782563847118798918)) (node (node (lf 84628054252200188107210760) (lf 3522841) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515577) (lf 15435874321) (lf 1515577) (lf 1515577)) (lf 14430134467) (lf 136904835899561)) (node (node (lf 123705863938201) (lf 3473751) (lf 123705863938201) (lf 123705863938201)) (node (lf 1548349) (lf 100067638165556) (lf 1548349) (lf 1548349)) (lf 16980386013) (lf 139104127590605))) (node (node (node (lf 1368199) (lf 7986798647) (lf 1368199) (lf 1368199)) (node (lf 15906349229) (lf 3383707) (lf 15906349229) (lf 15906349229)) (node (lf 118211393167559) (lf 126459138850916) (lf 118211393167559) (lf 118211393167559)) (lf 7181492323)) (node (node (lf 401425) (lf 140204511576254) (lf 401425) (lf 401425)) (node (lf 101716973740181) (lf 12214255623) (lf 101716973740181) (lf 101716973740181)) (lf 14966989007) (lf 131407277777063)) (node (node (lf 14832378013) (lf 3522857) (lf 14832378013) (lf 14832378013)) (node (lf 3825639465) (lf 98966247473176) (lf 3825639465) (lf 3825639465)) (lf 14765555860) (lf 9224444023324234498218)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (node (lf 103915929829532) (lf 126455917625396) (lf 103915929829532) (lf 103915929829532)) (lf 16980353229) (lf 7449960551)))) (node (node (node (node (lf 1204359) (lf 140203773452463) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 3457383) (lf 56628540153895) (lf 56628540153895)) (node (lf 105015575691422) (lf 125356540198966) (lf 105015575691422) (lf 105015575691422)) (lf 123710025162911)) (node (node (lf 1417373) (lf 17114833147) (lf 1417373) (lf 1417373)) (node (lf 16040583343) (lf 11274616837) (lf 16040583343) (lf 16040583343)) (node (lf 936859236700815496) (lf 16913350762) (lf 936859236700815496) (lf 936859236700815496)) (lf 15772442787)) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407855654) (lf 2031623) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1712209) (lf 7047274537)) (node (node (lf 14966595743) (lf 3506487) (lf 14966595743) (lf 14966595743)) (node (lf 136901614297257) (lf 100066832859176) (lf 136901614297257) (lf 136901614297257)) (lf 103367511432038939215052822) (lf 7315742821))) (node (node (node (lf 1089541) (lf 2056403) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 3359091) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 13624729795) (lf 126457259802696) (lf 13624729795) (lf 13624729795)) (lf 123709958095056)) (node (node (lf 1433759) (lf 139105000063196) (lf 1433759) (lf 1433759)) (node (lf 450611) (lf 15435874309) (lf 450611) (lf 450611)) (lf 15906480331) (lf 130307766132901)) (node (node (lf 7895918115861830975622) (lf 3178765) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855785096552530070) (lf 12214255633) (lf 855785096552530070) (lf 855785096552530070)) (lf 1761491) (lf 136904835915977)) (node (node (lf 1318945) (lf 3547567) (lf 1318945) (lf 1318945)) (node (lf 136901614182553) (lf 126455112319016) (lf 136901614182553) (lf 136901614182553)) (lf 48934106505241) (lf 130307900350637))) (node (node (node (lf 319495) (lf 137454121795762) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 3187075) (lf 129204361715875) (lf 129204361715875)) (node (lf 15369543875) (lf 128657222615126) (lf 15369543875) (lf 15369543875)) (lf 1859683)) (node (node (lf 1187857) (lf 140204578693311) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 1187847) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 108203214782563847118798886)) (node (node (lf 84628054252200188107194376) (lf 3211553) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825655861) (lf 15704342545) (lf 3825655861) (lf 3825655861)) (lf 14430134419) (lf 136904835670185)) (node (node (lf 725166411895472272) (lf 3490135) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 499765) (lf 109963242962996) (lf 499765) (lf 499765)) (lf 15101304989) (lf 139104127590573))) (node (node (node (lf 1630343) (lf 7986667575) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 1105925) (lf 11745452199) (lf 11745452199)) (node (lf 127008023109831) (lf 128658162139236) (lf 127008023109831) (lf 127008023109831)) (lf 15772459235)) (node (node (lf 1319057) (lf 140203706269886) (lf 1319057) (lf 1319057)) (node (lf 846777897163571364) (lf 1835015) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040730831) (lf 1071983720075411622)) (node (node (lf 12684861589) (lf 3473717) (lf 12684861589) (lf 12684861589)) (node (lf 31339638497305) (lf 100065759117336) (lf 31339638497305) (lf 31339638497305)) (lf 1761367) (lf 8781713157805590528170)) (node (node (lf 55528894308389) (lf 3375461) (lf 55528894308389) (lf 55528894308389)) (node (lf 1564735) (lf 128654940913716) (lf 1564735) (lf 1564735)) (lf 16980353181) (lf 140203773485287)))) (node (node (node (node (lf 1335431) (lf 1076488969238724782) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 3506535) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4228259873) (lf 126456051843126) (lf 4228259873) (lf 4228259873)) (lf 140202833862863)) (node (node (lf 1679517) (lf 16980599019) (lf 1679517) (lf 1679517)) (node (lf 401449) (lf 12214255621) (lf 401449) (lf 401449)) (node (lf 7181279307) (lf 2081020) (lf 7181279307) (lf 7181279307)) (lf 107598678076773038304280644)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 2080775) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709085573321) (lf 57731273269289)) (node (node (lf 12819095703) (lf 3522871) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 109962437656616) (lf 136901614297241) (lf 136901614297241)) (lf 122060220809414) (lf 59930565189677))) (node (node (node (lf 565253) (lf 2056371) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582280) (lf 3391859) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14161633475) (lf 16913072200) (lf 14161633475) (lf 14161633475)) (lf 123709958095008)) (node (node (lf 1695903) (lf 139105000063164) (lf 1695903) (lf 1695903)) (node (lf 12282405043) (lf 15704342533) (lf 12282405043) (lf 12282405043)) (lf 14027432133) (lf 1062977070778040484)) (node (node (lf 1253401) (lf 3211535) (lf 1253401) (lf 1253401)) (node (lf 828762948696850582) (lf 1835025) (lf 828762948696850582) (lf 828762948696850582)) (lf 1728707) (lf 136904835915945)) (node (node (lf 158331889188880) (lf 3375433) (lf 158331889188880) (lf 158331889188880)) (node (lf 833265998702641304) (lf 128654135607336) (lf 833265998702641304) (lf 833265998702641304)) (lf 1558297154291384394) (lf 139104127639757))) (node (node (node (lf 1122439) (lf 7852564533) (lf 1122439) (lf 1122439)) (node (lf 95669055742114) (lf 3219847) (lf 95669055742114) (lf 95669055742114)) (node (lf 1630279) (lf 16913186902) (lf 1630279) (lf 1630279)) (lf 6913040483)) (node (node (lf 139273) (lf 140204511707358) (lf 139273) (lf 139273)) (node (lf 64324987297813) (lf 1105937) (lf 64324987297813) (lf 64324987297813)) (lf 15906611405) (lf 108203214755541699262988326)) (node (node (lf 101715631349911) (lf 3375401) (lf 101715631349911) (lf 101715631349911)) (node (lf 3825655849) (lf 2031633) (lf 3825655849) (lf 3825655849)) (lf 14765670596) (lf 1049465172316979368)) (node (node (lf 11476983971) (lf 3539287) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 117659824472116) (lf 139100905971885) (lf 139100905971885)) (lf 139103322218701) (lf 1067481769849749676))) (node (node (node (lf 40134926082057) (lf 2040040) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819226795) (lf 1089543) (lf 12819226795) (lf 12819226795)) (node (lf 99135754527527676485877768) (lf 16913301604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15369789603)) (node (node (lf 1712273) (lf 1148555359906676926) (lf 1712273) (lf 1712273)) (node (lf 828761849185206420) (lf 15301640199) (lf 828761849185206420) (lf 828761849185206420)) (lf 13893198023) (lf 1908841)) (node (node (lf 14832607389) (lf 3408183) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 126454038577176) (lf 3825541145) (lf 3825541145)) (lf 103367511432038939215151174) (lf 9224444023324234301610)) (node (node (lf 55528894341157) (lf 3457381) (lf 55528894341157) (lf 55528894341157)) (node (lf 516151) (lf 16912908340) (lf 516151) (lf 516151)) (lf 1826911) (lf 140203773485263)))) (node (node (node (node (lf 1597575) (lf 13651122103079349665842) (lf 1597575) (lf 1597575)) (node (lf 8486322024707362447494) (lf 3539303) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 11806195463340117327904) (lf 128655075131446) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 140202833862815)) (node (node (lf 918828892453732484) (lf 17114816747) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3691421747) (lf 1835013) (lf 3691421747) (lf 3691421747)) (lf 113263389532354) (lf 107598678076773038304280612)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 11274616849) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 941365585509941392) (lf 7047258153)) (node (node (lf 14966579351) (lf 3440955) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280873) (lf 117659019165736) (lf 136901614280873) (lf 136901614280873)) (lf 122060220809366) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 1859795) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678565896) (lf 3473779) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 55530505183301) (lf 125358687682646) (lf 55530505183301) (lf 55530505183301)) (lf 123709957996704)) (node (node (lf 1695919) (lf 139104999932092) (lf 1695919) (lf 1695919)) (node (lf 12148170915) (lf 2031621) (lf 12148170915) (lf 12148170915)) (lf 14832771277) (lf 1044961022799544484)) (node (node (lf 48930482233353) (lf 3490073) (lf 48930482233353) (lf 48930482233353)) (node (lf 855784546461073558) (lf 15301640209) (lf 855784546461073558) (lf 855784546461073558)) (lf 1728659) (lf 136904835899593)) (node (node (lf 123705863954585) (lf 3408215) (lf 123705863954585) (lf 123705863954585)) (node (lf 1414164371881738282) (lf 16912810024) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 1810525) (lf 139104127639725))) (node (node (node (lf 1237127) (lf 7986798679) (lf 1237127) (lf 1237127)) (node (lf 12684992683) (lf 3416479) (lf 12684992683) (lf 12684992683)) (node (lf 56630687899719) (lf 2064608) (lf 56630687899719) (lf 56630687899719)) (lf 7181475939)) (node (node (lf 270353) (lf 140204511707326) (lf 270353) (lf 270353)) (node (lf 93091568025198314593337380) (lf 11274616839) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14027448519) (lf 131407277777095)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 3825655833) (lf 2080785) (lf 3825655833) (lf 3825655833)) (lf 14094467220) (lf 131407546245291)) (node (node (lf 8338730055520019054755) (lf 3440987) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100905971869) (lf 125356405981236) (lf 139100905971869) (lf 139100905971869)) (lf 139103322218653) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 2039992) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12819226791) (lf 1187845) (lf 12819226791) (lf 12819226791)) (node (lf 128107132035271) (lf 128658296356966) (lf 128107132035271) (lf 128107132035271)) (lf 15772475619)) (node (node (lf 14161207443) (lf 3162371) (lf 14161207443) (lf 14161207443)) (node (lf 846776247694688404) (lf 15435874311) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040714439) (lf 57731273498665)) (node (node (lf 10805829783) (lf 3424567) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974297) (lf 16912678936) (lf 101717107974297) (lf 101717107974297)) (lf 103367511432038939215151126) (lf 9224444022773874507946)) (node (node (lf 125906229436579) (lf 3359079) (lf 125906229436579) (lf 125906229436579)) (node (lf 140200551833775) (lf 109963377180726) (lf 140200551833775) (lf 140200551833775)) (lf 123710025162959) (lf 140203773485231)))))
set_option maxRecDepth 65536 in
private def p1866953 : Prog := (q (q (q (q (q (q (q (q (w 0x932089c11302ad 0xa60148241052a 0x9a0abc2170361 0x92a0f6c1ef03da) (w 0x4010823f0526 0x8fe0fc81b28043 0x90612182410001 0x9f2121c0470189)) (q (w 0xa4000424b848e 0xa614482828003 0x28c018424d84c2 0x6540d3427d827e) (w 0x7260e4821c8507 0x59a12dc24b04b5 0xa4e0a582898302 0x30a122c2450501))) (q (q (w 0x7cc01342818156 0x91e1238256852b 0x23a12bc0e1043d 0x82c0b34327814a) (w 0x93e13c824e8653 0x6d2195c09f0061 0x92412c432d832a 0x9fc14c826c8493)) (q (w 0x9b6074821e84b3 0x14e06d801d00a5 0x2440b681250041 0xa7c01980008123) (w 0x3f406140338566 0x496111822a81b7 0x2320b6c04702bd 0x86c0b6427f814a)))) (q (q (q (w 0x9bc14b828c82db 0x9cc13c826284df 0x97e148825e853f 0x81c0d982450519) (w 0x20c0d942458106 0x85403d82828367 0x7e40cc81b08507 0xace0cb81a68523)) (q (w 0x52c0b2432f83c6 0xcce11182348663 0x6c419ac02904e1 0x2b4109433782ba) (w 0x99613582648673 0x57219bc217066d 0x2da0aec20704de 0x65c18f426f84b6))) (q (q (w 0x9bc141431f832a 0x64195426f80f6 0xa3614682068507 0x36e06a80ab01b5) (w 0xcae0ba8177004d 0x586023816b02c1 0x8e012802303e9 0x21219dc1810471)) (q (w 0x6404340858032 0x5e00b804a810f 0x7a025c01b04f9 0xec0394015802a) (w 0xee01e8146803f 0x58201bc03700d9 0x4c000403d8436 0x1b610a826e8027))))) (q (q (q (q (w 0x81a039c28f040d 0x9e413941478516 0x81e135825082c3 0xa320a3c299028d) (w 0xa6c0044251852e 0x46008800884d7 0x2200cc0190011 0xad4004401b8036)) (q (w 0xe00180308013 0xc2002c0050061 0x3c00a4007800e 0x56005826a801f) (w 0x22008c29d0021 0x6fc03640098542 0x36403d80b68063 0x640dd406d8152))) (q (q (w 0x53c10940198036 0x444091401b8162 0x5e0338016816f 0x19e0a681a10425) (w 0x2036c0f300d9 0x44616a82c3055e 0x87a0dfc1cb0439 0x45c19b40e581ca)) (q (w 0xb14158800084d7 0x73c10e426f85ae 0x9dc04880ee84e7 0x7b4116409184ce) (w 0xd401c808e81df 0x51c13d81a6806b 0x1d603a80948073 0xb3415382bb0001)))) (q (q (q (w 0x99e0148072811f 0x3ba13bc0830501 0x1ec16740ef844a 0x7c414a4035806a) (w 0x92e125807283e3 0x20a1c143031d 0x213cc2d1057e 0x9f615c82a50596)) (q (w 0x71e0e3807b065d 0xea07cc09901f1 0x4e4096821d0242 0x5c40ac8191031a) (w 0x4e60cc823e825b 0x69211fc0e10191 0x16c09641a58496 0x18c00f405780ae))) (q (q (w 0x9c098818b0322 0x8ac117809900ae 0x2040d6405782e2 0x4b6128825c80c7) (w 0x92e07a80f7004d 0x2340288105018d 0x9d4123820704ca 0x71400e803d04e2)) (q (w 0x20c0238217022e 0x23612c811c807b 0x31e0f581e9004d 0x55a03ec07d0565) (w 0x86c121410583f2 0xa740058000823b 0x664082400b8542 0x2940454105822e)))))) (q (q (q (q (q (w 0x55e075821e8117 0x81e0fc81990489 0x3b2122c20b0469 0x96610f821d03a2) (w 0xc2138c09f0109 0x2018c0f30152 0x260088009002a 0x7b2008c129024d)) (q (w 0x2c01340158016 0x4a6005832a804f 0x15a00cc00b0031 0x2c07740578016) (w 0x31e00580c681df 0x92a0f6c00b03e1 0x86413b400b8016 0x11c16e41f18622))) (q (q (w 0x86c06180c50106 0xfc00b40c383e2 0x5407b822e802f 0x174013424b844a) (w 0x5ac135405d826a 0x39c074800e826b 0x9e04c8026801f 0x6b40d7805b0266)) (q (w 0x2bc0ce80bd0176 0x2ec02d802681d3 0x9c40654027817a 0x97412140bb819a) (w 0x66409a40bd84a2 0x37419340cb8382 0x2b411f40cd803a 0x6760868126826b)))) (q (q (q (w 0x620d6c0330505 0xcc0018007000a 0x1d604d80748033 0x412036c21500d9) (w 0x85403e409b8382 0xc606c803080fb 0xf2065c1f90195 0x864103403d81aa)) (q (w 0x36610a81c681ab 0xf203ec1e500f9 0x70c06a403d82d6 0x126024816681ab) (w 0x812025c0650095 0x7fc11b41058146 0x71e0fe82348383 0xa420e0c0ff0381))) (q (q (w 0x12c11a41e584ce 0x40a025c0330472 0x2ac178420780ca 0x90e01d818a847f) (w 0x42e09e810b024d 0x85c04d833502c5 0x6d209ec11702d6 0x8aa0b1c083038a)) (q (w 0x220dac0330496 0xe0198003000e 0x1840b4811f031d 0x8d40518103040e) (w 0x312003c1810676 0x31610c8291049a 0x6340c7812f0075 0x6bc0998026825f))))) (q (q (q (q (w 0x18e019808100c6 0x4a200ac0330029 0xcc00240818066 0x15e0198056800b) (w 0x31a077c03301dd 0xcc0f640c78066 0x2e019800a8253 0x9a074c03301d1)) (q (w 0xcc00740278066 0xce019805c801f 0x8da02ec11702b9 0x5c409241338406) (w 0x24e049800482bb 0x8b411581790015 0x6a402d815882f3 0x88c11741a98252))) (q (q (w 0x4640b441af82e2 0x7160c283328233 0x76a0f2c19903c9 0xc120edc1dd0412) (w 0xc420eec301042e 0x7760ee821b0432 0xc7c18d81990631 0x40407f800483db)) (q (w 0x28c04e81d8840f 0xc740f183228413 0xc24023813c8497 0xc8c190831505be) (w 0x20c09c413d861a 0xc7410a82fc84a3 0xbe017810284bb 0x7c618081f105cd)))) (q (q (q (w 0xbf2133c0a30469 0x37c00b426b80f6 0x5e10880cf0192 0xba2064c0a9047d) (w 0x3f40f840df814a 0x20c06d41f18602 0x8fe13582ee81b7 0x4e2135c05f025d)) (q (w 0x7a401342718052 0x3fc11b40278356 0x36c12681628357 0xac1024163822e) (w 0x3f408e4275805a 0xbe016802e823b 0xc3417781630611 0x23604681b082c7))) (q (q (w 0x472075c0eb0441 0x3a206bc0ab01ae 0x26401940e980fe 0x4608480108067) (w 0xa04cc21901b5 0x8a40d44003800a 0x36e10c8250800b 0x58a084c2190365)) (q (w 0x4ac085411d842e 0x6404e81df0412 0x8dc03481ad0376 0x89c11a819f030a) (w 0x8940da401983f6 0x4ae11381c08217 0x63206dc1c301b5 0xa7c06b416380de))))))) (q (q (q (q (q (q (w 0x74c075416d82da 0x744073806281d7 0xc0c04c82e880c7 0xbbc04c8308833f) (w 0x28605081de8353 0xb7c177803d0611 0xf618a8321061a 0x6b60ab81d50439)) (q (w 0xc0a0d8c137031d 0x5920d9c2f7014e 0x74c10e411b8236 0x6ee07f823c836b) (w 0x1b6036825b01b1 0xc72011c02301f1 0xb1a06cc323032e 0x8aa01ac2c9006a))) (q (q (w 0xb8a011c22f0046 0x3e618182f100da 0xcea0e0c0fd0605 0x7fc0dd41c384ce) (w 0x8ac0ba800a8377 0x5040c7400b845a 0x1d405041d38276 0x286019817880eb)) (q (w 0xa0208cc17f0231 0x16400f412d825a 0x5fe0c5818f02f3 0x57c035817d025d) (w 0x146127816100a2 0x70a035c06b0285 0x50411c41438302 0x49a0a0c02f046e)))) (q (q (q (w 0x7640ed81750342 0x3ba093c225024a 0x5d6112822f02ee 0x5de0018185038d) (w 0x87410f81cd01d9 0x5e40c540b38166 0x5460a8800882f3 0x42c115813103e9)) (q (w 0x4d2098c0810316 0x2ec0158065010a 0x542015c0ad01c2 0x2ac096408582a6) (w 0x4261268108815b 0x33a096c08502cd 0xa02fc06100be 0x4c09c40cf830e))) (q (q (w 0x33e0c280ce8027 0x8b411781f30101 0x2060408124826b 0x202092c2230269) (w 0x49407a80f70252 0x2bc058800881eb 0x5d4019800a81ef 0x13401b41258216)) (q (w 0x6ec0428016806f 0x16412140178672 0x5a2012c12f004a 0xa240c08245036e) (w 0x8dc0348332809b 0x216155827880b3 0x7a056c0fd0159 0x4ba00fc12f004a))))) (q (q (q (q (w 0x18600f802580c2 0x4a60e9813b02f1 0x1540974135803e 0x27e04f80868273) (w 0x35617080d505f5 0xe2075c0eb0359 0x3ba01cc0a700f6 0xea053c22f02f6)) (q (w 0xee0c68191030a 0xc92077c16b02d9 0x7f40ef413b83ce 0x25611380950006) (w 0x25407f8075002d 0x2ec01f8009021a 0x38401380e90056 0x89c109806303d6))) (q (q (w 0x2200bc19b0276 0x33a00dc01b00ce 0x89c11c823703fe 0x6c03f8076804f) (w 0x89c0ff81d7010e 0x1a4049402b8336 0x6c11b823503be 0x84c0a0819d0056)) (q (w 0x4ec0f4819b044e 0x5e00b819b00c6 0x84406380430225 0x5c05780b10012) (w 0x4ac0808176802f 0x1c401d401b844e 0x87c0b9827301da 0x31c0f480270036)))) (q (q (q (w 0x79c18b4017802e 0x5e0f38325002e 0x5e00b81d10439 0xc32015c1290665) (w 0x22a01dc2ef019a 0x53c004403f81ba 0x2602080088087 0xe2020c14d0085)) (q (w 0x88c11b4039842a 0x18e06782388087 0x20404b81c5024d 0x284085406782ea) (w 0x88c02b4069814e 0xa4c025833080af 0x6c01340758302 0x1fe067823a8037))) (q (q (w 0x2024c1830091 0x616082d3055a 0x18a040c1ad003d 0x20c05640638266) (w 0x22e10d80bc810f 0x4c40df81ef0409 0x9b4067833300c2 0x95c11181410016)) (q (w 0xc7413680568017 0x52403a830e8127 0x2560b8802280eb 0x55c0cf83190032) (w 0xc74111809300ae 0x3ac02b409784be 0x41a050c019063a 0x28406f80ed006e)))))) (q (q (q (q (q (w 0xaa415e824104a6 0x9a410f830301a6 0x24c17b81c101e6 0x6fc0124037812e) (w 0xccc05181050206 0x5bc048817d0472 0x3cc01b831b0046 0xaf416781c10282)) (q (w 0x24c0d982f70552 0x25c18e822300ea 0x64409081588047 0x39402b831c806f) (w 0x36401c40238046 0x8740de824b0292 0xe610d80190046 0xe403ac2230129))) (q (q (w 0x1d417e40398032 0xbf201cc0190072 0x1d617a81810666 0x52c08d81390165) (w 0x87c10e804d0302 0x1b41894091837e 0xe403a80190122 0x8201cc0c10046)) (q (w 0x69413d810f00fa 0xb9c10d8149028e 0x6f406082150122 0xb1c15181bf05ca) (w 0xbb40cb81e3056e 0xb8400c821d039a 0x8c01c821d039a 0xe602b82ee8043)))) (q (q (q (w 0x8740e682e301ca 0x6407c830680eb 0x1f601080750112 0x8c03a806d05f9) (w 0x6ac00140218042 0x16611181c500b2 0x1f402c80210645 0x16417e40198032)) (q (w 0x64010c0a90192 0x1b605482fc8033 0xc0bf814503a9 0x1d6067807f0202) (w 0x51c13d823f034d 0x1f60a48321042e 0x8ec0c083150496 0x6f4071807501fe))) (q (q (w 0x97410e821f01ca 0x8c00d805903da 0x1f203ac0210032 0x1f612581ed04ba) (w 0xbe4178814901a9 0xbac00982ec80ff 0x340d3803500f6 0x69413d82550052)) (q (w 0x9740a4814700e6 0x56c0ee824b03da 0x3440de802300fe 0x9740da821d043e) (w 0xc8c0628308801b 0x59402281150642 0x8d412280fb0652 0x3418a81810476))))) (q (q (q (q (w 0x6f403a80210032 0x3610e821f01a2 0xc240c98149010d 0x7840ec8321062a) (w 0x33c04e818103ba 0x4e0138227046a 0xbbc00980310641 0x8c12e800d05fa)) (q (w 0x87c06880750032 0x16c01b400d836a 0x19c00a803300e2 0x34076821d02ea) (w 0x25410f81b500ea 0x752006c00d0446 0x4e006821d0032 0x5611d802f00c1))) (q (q (w 0x854045805705bd 0x15c18a403181fa 0x87c06880310067 0x5ac02e4031832a) (w 0xc417f82db0602 0xc60ee8215032a 0xd602b81490629 0x540be81810062)) (q (w 0x8400c801301d6 0x86011800d00ea 0x60417a814901dd 0x6b416c801502fa) (w 0xbcc03a82f10032 0x3ba010c021001a 0x3ac00a82dd02fa 0x1d418281490026)))) (q (q (q (w 0x64010800d0616 0x19401780808027 0x6040a582890476 0x3401080130622) (w 0x5fa006c0750032 0x594194811f00ca 0x604003823b048a 0xc8c13882608027)) (q (w 0xc2411381a90106 0xccc11a832105de 0x8602b83228033 0x30c130802901b6) (w 0xde01c80318156 0x87c073806905dd 0x83c03b8040808b 0x4840ac81550172))) (q (q (w 0x68c00440418312 0x4407b81df017e 0x3c40208123016e 0x1e40af804f020e) (w 0xfc13f80470292 0x49418a82df014a 0x584134832d022a 0x98c12f82470052)) (q (w 0x11404180c304c2 0x3ec0be800f006e 0x274119809f005e 0x7740688019019e) (w 0x39c0e5826d0026 0x95c10e81bd043e 0x15c19040098156 0x9b40118009001f)))))))) (q (q (q (q (q (w 0x26006821d0396 0x9b400480570611 0xc2004c00d04ae 0xc84177830901fa) (w 0x4c00480270086 0x87412b826d0396 0x3410f80e701a2 0xc3407782de8013)) (q (w 0x2400a817d00ae 0x34136803504ae 0x9f4006826d0066 0x52008c00d04ae) (w 0x95c00480110302 0x9d2004c00d04da 0x4fc0258081044e 0x6040a5828902ca))) (q (q (w 0x9ac001400d8012 0x341018201009a 0x36004821d0302 0x4613a8065004d) (w 0x63c009c05502fd 0x50c1058165023e 0x87c0c080110006 0x3410e81cb0012)) (q (w 0x8e410380068023 0x8740088329025a 0x74a003c00d0302 0xb40a281190026) (w 0x60410f800d000e 0x1b403e40078012 0x42404c400d862a 0xc2419082ef0023)))) (q (q (q (w 0x6f40f6800d04ae 0x88c10e81bf036a 0x7dc01180270472 0xba009c0070012) (w 0x66082800d04ae 0xc8417781950021 0x6400d80118612 0x4c00381f70046)) (q (w 0x6f40da81bf0012 0x3940154019843a 0xa60828275005e 0x40c076817102c5) (w 0x6400580290036 0x28c10f81bf036a 0x32005c0090026 0x15c008400d812a))) (q (q (w 0x7dc011826d04ae 0x2400580cf0406 0x3410e81bd036a 0x80c10e81b5037a) (w 0x2c067823103fe 0x2e00380090046 0x7fc0be80570279 0x87c10e81d501c6)) (q (w 0x2406781ad000e 0xb4094400d8016 0x2c00481ad00c2 0x92006c00d0472) (w 0x460678003005a 0x34101820100c6 0x3b2006c00b0012 0x4bc001805f00de))))) (q (q (q (q (w 0x80c10081b9039a 0x24118820d0016 0xe006821f043a 0x6b413a81290101) (w 0x2411882270016 0xe001800d801a 0x11c06b805104c5 0xb7c00e821b02d6)) (q (w 0xd417783150612 0x34412b8007061a 0x8e4111821f01ce 0x9b4005820100c2) (w 0x3410180cf0006 0x66400040038012 0x1e00181c9010a 0x5f4046806b00a5))) (q (q (w 0x32c00e816b016a 0x79402b82df0076 0x93c0fc82170152 0x26c1438249050a) (w 0x8740de81cf03a2 0x2601081170006 0x1640be80290471 0xb6417e80cb0446)) (q (w 0x2e00181c904b2 0x2c12b80f50079 0x73c0e480350012 0x84001821d03a2) (w 0x15c1864007800e 0xc10e81cf000e 0x8740e880390066 0x72400740078006)))) (q (q (q (w 0x5fa003c0070006 0x1240b2801f026e 0xc10e81cf0296 0x9d409a40098302) (w 0x1c0c08009002a 0xc10e81cf0392 0x8240678060800f 0x89c00b819b005e)) (q (w 0x72400380270036 0x1e001821d039e 0x6040b281b1025d 0xa1c13281f08013) (w 0xc4410f80d101b6 0x8740e882e70392 0xc00380e50602 0x50410480108017))) (q (q (w 0x9c11380170336 0x39410e81cf0392 0xc4a006c003000e 0x2005c00d0016) (w 0x140d74001801a 0x2140cc811d02ba 0x7440e4800b0002 0x1c072821d039e)) (w 0x15400440018006 0x1c000814b0512 0xc10e821f039e 0x88808f04de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1866953 : (runProg 5 (evenMask 217) (s1866953,get4 s1866953 0) p1866953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h13 h17 h23 h29 h32 h33 h39 h45 h56 h60 h64 h106 h108 h122 h123
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u17 := negOk (f:=f) (i:=17) (fun eq => h17 ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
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
  have u14 := (R u45 (R u29 (R u13 Z590 13) 29) 45)
  have u15 := (R u45 (R u29 (R u13 Z596 13) 29) 45)
  have u9 := (R u45 (R u29 (R u13 Z599 13) 29) 45)
  have u93 := (R u29 Z1428 29)
  have u96 := (R u32 Z1587 32)
  have u109 := (R u45 Z2276 45)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u45 (R u29 Z3124 29) 45) 57)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u56 (R u32 Z3273 32) 56) 64)
  have u62 := (R u64 (R u56 (R u32 Z3279 32) 56) 64)
  have u48 := (R u64 (R u56 (R u32 Z3284 32) 56) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866953 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z2849,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z886,Z3786,Z886,Z886⟩,⟨Z1579,Z4067,Z1579,Z1579⟩,Z2414⟩,⟨⟨(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R (R Z3102 u108 108) u122 122) u123 123),(R (R u6 (R Z264 u5 5) 6) u14 14),(R (R u6 (R Z264 u5 5) 6) u14 14)⟩,⟨(R u71 Z1155 71),Z3901,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1837,(R Z4156 u62 62),Z1837,Z1837⟩,(R u121 Z2531 121)⟩,⟨⟨(R u106 Z457 106),Z3319,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1322,Z3969,Z1322,Z1322⟩,(R u71 Z2004 71),(R u56 Z2653 56)⟩,⟨⟨(R u71 Z720 71),Z3577,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1405,Z4032,Z1405,Z1405⟩,Z2194,Z2753⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2939 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z951,Z3830,Z951,Z951⟩,⟨(R u65 Z1673 65),(R Z4075 u62 62),(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2463⟩,⟨⟨(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),Z3204,(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39),(R (R (R (R u7 (R Z298 u5 5) 7) u15 15) u23 23) u39 39)⟩,⟨(R u57 (R u29 Z1223 29) 57),Z3925,(R u57 (R u29 Z1223 29) 57),(R u57 (R u29 Z1223 29) 57)⟩,(R u70 Z1938 70),Z2579⟩,⟨⟨Z519,Z3339,Z519,Z519⟩,⟨(R Z1370 u123 123),Z3983,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u57 (R u45 Z2076 45) 57),Z2675⟩,⟨⟨(R u71 Z732 71),Z3616,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1417,Z4041,Z1417,Z1417⟩,(R (R Z2221 u108 108) u123 123),Z2785⟩⟩,⟨⟨⟨Z88,(R u121 Z2944 121),Z88,Z88⟩,⟨(R u29 Z1013 29),Z3861,(R u29 Z1013 29),(R u29 Z1013 29)⟩,⟨(R u106 Z1721 106),Z4126,(R u106 Z1721 106),(R u106 Z1721 106)⟩,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3251,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u121 Z1252 121),(R Z3937 u63 63),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1947 70),Z2615⟩,⟨⟨Z552,Z3439,Z552,Z552⟩,⟨Z1375,Z4003,Z1375,Z1375⟩,(R u121 Z2104 121),Z2688⟩,⟨⟨Z778,Z3721,Z778,Z778⟩,⟨Z1481,Z4048,Z1481,Z1481⟩,(R u106 Z2367 106),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3014 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z1103 70),Z3881,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1777,Z4147,Z1777,Z1777⟩,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3260 u123 123) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1298,Z3949,Z1298,Z1298⟩,(R u71 Z1993 71),Z2627⟩,⟨⟨(R u70 Z674 70),Z3515,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u32 Z1386 32),Z4016,(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R (R (R u106 Z2169 106) u108 108) u122 122),Z2748⟩,⟨⟨Z845,Z3763,Z845,Z845⟩,⟨(R (R Z1528 u93 93) u96 96),Z4057,(R (R Z1528 u93 93) u96 96),(R (R Z1528 u93 93) u96 96)⟩,(R u106 Z2372 106),(R u56 Z2807 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2850,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3789,Z907,Z907⟩,⟨(R (R Z1581 u93 93) u96 96),Z4070,(R (R Z1581 u93 93) u96 96),(R (R Z1581 u93 93) u96 96)⟩,Z2415⟩,⟨⟨(R u70 Z277 70),(R u121 Z3132 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1156 71),Z3905,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨(R Z1847 u108 108),(R Z4160 u62 62),(R Z1847 u108 108),(R Z1847 u108 108)⟩,(R u121 Z2532 121)⟩,⟨⟨(R u106 Z466 106),Z3320,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨Z1344,(R Z3973 u60 60),Z1344,Z1344⟩,Z2011,(R u56 Z2654 56)⟩,⟨⟨(R u71 Z721 71),Z3578,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1410,Z4033,Z1410,Z1410⟩,Z2195,(R u56 Z2754 56)⟩⟩,⟨⟨⟨Z35,(R u121 Z2940 121),Z35,Z35⟩,⟨Z973,Z3833,Z973,Z973⟩,⟨(R u65 Z1679 65),Z4107,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R (R Z2482 u108 108) u128 128)⟩,⟨⟨(R u71 Z311 71),(R (R Z3205 u122 122) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z3927,(R u57 (R u29 Z1229 29) 57),(R u57 (R u29 Z1229 29) 57)⟩,(R u70 Z1941 70),Z2580⟩,⟨⟨Z522,Z3372,Z522,Z522⟩,⟨(R Z1371 u123 123),Z3985,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u121 (R u106 Z2093 106) 121),Z2681⟩,⟨⟨Z739,Z3620,Z739,Z739⟩,⟨Z1421,Z4042,Z1421,Z1421⟩,Z2232,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1043,Z3866,Z1043,Z1043⟩,⟨(R u106 Z1727 106),Z4127,(R u106 Z1727 106),(R u106 Z1727 106)⟩,Z2488⟩,⟨⟨Z315,Z3253,Z315,Z315⟩,⟨Z1269,Z3940,Z1269,Z1269⟩,(R u70 Z1950 70),Z2616⟩,⟨⟨Z553,Z3470,Z553,Z553⟩,⟨(R u32 Z1376 32),Z4005,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u121 Z2106 121),Z2693⟩,⟨⟨(R Z786 u96 96),Z3722,(R Z786 u96 96),(R Z786 u96 96)⟩,⟨(R u32 (R u29 Z1482 29) 32),Z4051,(R u32 (R u29 Z1482 29) 32),(R u32 (R u29 Z1482 29) 32)⟩,(R u106 Z2368 106),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3015 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1148 71),Z3896,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1789,Z4148,Z1789,Z1789⟩,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3262 u123 123) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1317 u122 122),(R Z3963 u48 48),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z1994 71),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3568,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1389,Z4017,Z1389,Z1389⟩,Z2170,Z2749⟩,⟨⟨Z860,Z3775,Z860,Z860⟩,⟨Z1534,Z4058,Z1534,Z1534⟩,(R u106 Z2374 106),Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2855 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z947,Z3791,Z947,Z947⟩,⟨(R u32 Z1595 32),Z4071,(R u32 Z1595 32),(R u32 Z1595 32)⟩,Z2416⟩,⟨⟨(R u70 Z278 70),(R u121 Z3136 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z3909,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,⟨(R u45 Z1860 45),(R (R Z4167 u62 62) u63 63),(R u45 Z1860 45),(R u45 Z1860 45)⟩,Z2562⟩,⟨⟨Z474,Z3331,Z474,Z474⟩,⟨Z1345,(R Z3977 u63 63),Z1345,Z1345⟩,Z2042,Z2657⟩,⟨⟨(R u71 Z729 71),Z3579,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4036,Z1411,Z1411⟩,(R (R Z2217 u108 108) u123 123),Z2760⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2941 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z976,Z3835,Z976,Z976⟩,⟨(R u65 Z1684 65),(R Z4111 u62 62),(R u65 Z1684 65),(R u65 Z1684 65)⟩,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨(R u71 Z312 71),(R (R Z3206 u122 122) u128 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 Z1246 121),Z3929,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1944 70),(R Z2589 u122 122)⟩,⟨⟨Z527,Z3384,Z527,Z527⟩,⟨(R Z1372 u123 123),(R Z3999 u48 48),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u121 (R u106 Z2098 106) 121),Z2682⟩,⟨⟨(R (R (R Z761 u14 14) u15 15) u48 48),Z3652,(R (R (R Z761 u14 14) u15 15) u48 48),(R (R (R Z761 u14 14) u15 15) u48 48)⟩,⟨(R Z1422 u96 96),Z4043,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R (R u45 Z2297 45) u61 61),Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2955 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1051 u69 69) u93 93),Z3868,(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,⟨Z1746,(R Z4130 u62 62),Z1746,Z1746⟩,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3258 u123 123) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1289,Z3941,Z1289,Z1289⟩,(R u70 Z1951 70),Z2618⟩,⟨⟨Z559,Z3508,Z559,Z559⟩,⟨(R u32 Z1380 32),(R Z4009 u60 60),(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z2696 u120 120)⟩,⟨⟨(R u65 Z830 65),Z3724,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1525,Z4053,Z1525,Z1525⟩,Z2369,(R Z2802 u120 120)⟩⟩,⟨⟨⟨Z161,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z161,Z161⟩,⟨(R u71 Z1150 71),Z3897,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨Z1824,(R Z4151 u62 62),Z1824,Z1824⟩,(R u121 Z2523 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3263 u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1319 u122 122),Z3965,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z1997 71),Z2647⟩,⟨⟨(R u70 Z679 70),Z3574,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u32 Z1392 32),Z4026,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2191,Z2750⟩,⟨⟨Z863,Z3780,Z863,Z863⟩,⟨(R u32 (R u29 Z1535 29) 32),(R Z4061 u62 62),(R u32 (R u29 Z1535 29) 32),(R u32 (R u29 Z1535 29) 32)⟩,Z2382,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u57 Z2929 57) u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z949,Z3792,Z949,Z949⟩,⟨(R u32 Z1608 32),Z4072,(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2418⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 Z3142 121),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u57 Z1220 57),(R Z3923 u48 48),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R Z1900 u69 69) u109 109),Z2563⟩,⟨⟨Z484,Z3335,Z484,Z484⟩,⟨Z1347,Z3981,Z1347,Z1347⟩,(R Z2060 u120 120),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z730 71),Z3593,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1416,Z4038,Z1416,Z1416⟩,(R (R Z2219 u108 108) u123 123),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z2942 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z977,Z3839,Z977,Z977⟩,⟨Z1705,Z4125,Z1705,Z1705⟩,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u71 Z313 71),(R (R Z3207 u122 122) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 Z1251 121),(R Z3933 u60 60),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1946 70),(R Z2591 u122 122)⟩,⟨⟨Z545,Z3437,Z545,Z545⟩,⟨(R Z1374 u123 123),Z4001,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u121 (R u106 Z2100 106) 121),Z2687⟩,⟨⟨Z772,Z3718,Z772,Z772⟩,⟨(R (R u29 Z1450 29) u61 61),(R Z4046 u62 62),(R (R u29 Z1450 29) u61 61),(R (R u29 Z1450 29) u61 61)⟩,Z2329,Z2788⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3013 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z1091 70),Z3875,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1754,(R (R Z4145 u48 48) u62 62),Z1754,Z1754⟩,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3259 u123 123) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1291,Z3945,Z1291,Z1291⟩,(R u71 Z1991 71),Z2626⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u32 Z1381 32),(R Z4013 u63 63),(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R (R (R u106 Z2167 106) u108 108) u122 122),Z2730⟩,⟨⟨Z840,Z3737,Z840,Z840⟩,⟨Z1526,Z4056,Z1526,Z1526⟩,Z2371,Z2806⟩⟩,⟨⟨⟨Z188,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),Z188,Z188⟩,⟨(R u71 Z1153 71),Z3900,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1831,Z4153,Z1831,Z1831⟩,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z409 65),Z3317,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1320 u122 122),Z3967,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2003 71),Z2651⟩,⟨⟨(R u71 Z717 71),Z3575,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1404,(R Z4030 u62 62),Z1404,Z1404⟩,Z2193,Z2752⟩,⟨⟨Z880,Z3784,Z880,Z880⟩,⟨Z1578,Z4065,Z1578,Z1578⟩,Z2413,Z2847⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1866953 ok1866953)
