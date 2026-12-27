import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2088318 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107044954) (lf 155655) (lf 155655)) (lf 91277957943850287122169894) (lf 14564368533) (lf 3383707)) (node (lf 43433863536647) (lf 1499191) (lf 65427989127239) (lf 3440987)) (node (lf 50031738707979) (lf 103916399599773) (lf 130307900154029) (lf 10469269532)) (node (lf 127004935774343) (lf 50033081294923) (lf 8121147447) (lf 15369355310))) (node (node (node (lf 11208302727) (lf 128658296356966) (lf 11208302727) (lf 11208302727)) (lf 11879702701) (lf 1777877) (lf 3326245)) (node (lf 5570224147) (lf 100617260679318) (lf 62129454243913) (lf 3457387)) (node (lf 990878240020267148) (lf 4228243487) (lf 7449927727) (lf 138548935098396)) (node (lf 15637749927) (lf 7315628109) (lf 136905574121656) (lf 131953610063926))) (node (node (lf 5033287691) (lf 1466419) (lf 51133398294557) (lf 3359035)) (node (lf 14295474325) (lf 1515689) (lf 9150666052579048063176) (lf 3219847)) (node (lf 158331889238044) (lf 1745101) (lf 132506990739664) (lf 16643981342)) (node (lf 96218878664843) (lf 12322920480632667160590) (lf 139104664527069) (lf 639043))) (node (node (lf 95118293082253) (lf 1482805) (lf 1859683) (lf 3408207)) (node (lf 14564139145) (lf 103366643826858) (lf 129758144315562) (lf 95667175669776)) (node (lf 1876141) (lf 7047028807) (lf 13724936101521842143284) (lf 15704342563)) (node (lf 4094042157) (lf 1080978823225868432) (lf 909375) (lf 1982542)))) (node (node (node (node (lf 1335431) (lf 15435874405) (lf 1335431) (lf 1335431)) (lf 97318524510375) (lf 9003002018649834406036) (lf 3326235)) (node (lf 79174434898054) (lf 30239992635415) (lf 108203214782563847118798886) (lf 3514795)) (node (lf 85772310036618) (lf 16980091061) (lf 9298240007368016167116) (lf 102265050841116)) (node (lf 127005875298439) (lf 50033081278475) (lf 2039929) (lf 16241770542))) (node (node (node (lf 13355835527) (lf 138553901154406) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 2040025) (lf 3359023)) (node (lf 14161191059) (lf 12416639157) (lf 66528037642313) (lf 3285391)) (node (lf 990895282651824268) (lf 1540280) (lf 62129722695729) (lf 12214255646)) (node (lf 12416524425) (lf 15906480331) (lf 8389615723) (lf 12482797626))) (node (node (lf 10403029131) (lf 102816619602099) (lf 16980353237) (lf 3522875)) (node (lf 1237015) (lf 1531963) (lf 9150666052578913616040) (lf 3539325)) (node (lf 417827) (lf 1630279) (lf 134706483716307) (lf 12214255651)) (node (lf 129204227498123) (lf 62127843434569) (lf 139104597410012) (lf 15704342595))) (node (node (lf 1171471) (lf 4094074901) (lf 1053968771944571042) (lf 3539279)) (node (lf 972878684649324680) (lf 1548349) (lf 62129722712141) (lf 9664315408)) (node (lf 30239724216359) (lf 14027399367) (lf 139104664576213) (lf 1982499)) (node (lf 11611234445) (lf 12470404363979179180050) (lf 8658034801) (lf 827478)))) (node (node (node (node (lf 89070240874630) (lf 16107044965) (lf 89070240874630) (lf 89070240874630)) (lf 96768768655502) (lf 12618104419557713788998) (lf 3473695)) (node (lf 114908697043081) (lf 93696104730989123407855654) (lf 128108608413863) (lf 3359079)) (node (lf 1286173) (lf 139100905971869) (lf 7584211051) (lf 10469720092)) (node (lf 1384489) (lf 99740291233316286277107722) (lf 113643749955258445950943320) (lf 12214362166))) (node (node (node (lf 9731907719) (lf 138554169589866) (lf 9731907719) (lf 9731907719)) (lf 11879686289) (lf 50033349713947) (lf 3506479)) (node (lf 12013756563) (lf 1515703) (lf 132506789404873) (lf 3482023)) (node (lf 34636696870927) (lf 581699) (lf 111225898279995991999184944) (lf 704542)) (node (lf 1400875) (lf 15906611405) (lf 8255266875) (lf 12483076154))) (node (node (lf 11476787339) (lf 133602810945683) (lf 16980353181) (lf 3227973)) (node (lf 47830836371463) (lf 32439015923739) (lf 109412288176133265261609002) (lf 3441023)) (node (lf 1466531) (lf 56630687948871) (lf 134156727894226) (lf 639011)) (node (lf 129205167022219) (lf 62127843385361) (lf 1056891) (lf 16912449603))) (node (node (lf 43431850270727) (lf 16443154611) (lf 860261) (lf 3359063)) (node (lf 32437673631771) (lf 68723570810909) (lf 68727060930605) (lf 15369109520)) (node (lf 56628540137479) (lf 14564335817) (lf 139104933028021) (lf 16912769148)) (node (lf 15906250925) (lf 6241853525) (lf 3260675) (lf 16107044950)))) (node (node (node (node (lf 4764852231) (lf 16643981413) (lf 4764852231) (lf 4764852231)) (lf 26941189333009) (lf 1777753) (lf 3326241)) (node (lf 936845489248256140) (lf 101717107957927) (lf 127558852591782) (lf 3539303)) (node (lf 85837127663781805736280076) (lf 4228341807) (lf 7449960551) (lf 128653330300956)) (node (lf 7046897705) (lf 5436448843) (lf 136905641238745) (lf 12214640694))) (node (node (node (lf 13490266249) (lf 16644980856) (lf 13490266249) (lf 13490266249)) (lf 16174686377) (lf 12765696388745191309338) (lf 3424567)) (node (lf 1243039680132456466) (lf 16711622839) (lf 136905372803273) (lf 3375481)) (node (lf 10551816850933027127310) (lf 11953940565911115726914) (lf 132507057856721) (lf 15435874334)) (node (lf 58827831894059) (lf 43435743043599) (lf 114852675792889672658419804) (lf 131953878499386))) (node (node (lf 13624500363) (lf 133603213598867) (lf 1810649) (lf 3162443)) (node (lf 100065692762246) (lf 94905178124557991190806554) (lf 130307900334251) (lf 85771570872336)) (node (lf 1417385) (lf 13423403142) (lf 133605831098546) (lf 737315)) (node (lf 8633913991695749628042) (lf 16174948553) (lf 1007727) (lf 1876046))) (node (node (lf 25840603750411) (lf 12685058197) (lf 1908965) (lf 3490135)) (node (lf 50029859659795) (lf 12685107357) (lf 132507057873101) (lf 16241524752)) (node (lf 96218610196615) (lf 14564270217) (lf 9298262528114529304756) (lf 11677581358)) (node (lf 1433647) (lf 16443416787) (lf 3449251) (lf 827482))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1982554) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 91277957943850287122169870) (lf 16443482325) (lf 3244301)) (node (lf 43433863667727) (lf 31339772796967) (lf 57731273252903) (lf 3473755)) (node (lf 85232590957988797898440714) (lf 139100906021037) (lf 139104396091597) (lf 10940022812)) (node (lf 100617059360903) (lf 58829174317131) (lf 7986798679) (lf 126455514972206))) (node (node (node (lf 13355786375) (lf 131956831289446) (lf 13355786375) (lf 13355786375)) (lf 97318524526737) (lf 16711885013) (lf 3211559)) (node (lf 5570256915) (lf 1515577) (lf 62129454243881) (lf 3506539)) (node (lf 990895282651873428) (lf 12685090993) (lf 7449731119) (lf 286750)) (node (lf 12416589993) (lf 100344827939109294114947084) (lf 136905573990584) (lf 16241836086))) (node (node (lf 2885902347) (lf 32439284441139) (lf 68725718605901) (lf 3391803)) (node (lf 14295670933) (lf 16711622825) (lf 9150666052579048063144) (lf 3375485)) (node (lf 158331889221648) (lf 1876173) (lf 132506990739632) (lf 16912449566)) (node (lf 129204361732267) (lf 1712209) (lf 139104664527037) (lf 704579))) (node (node (lf 112711552966797) (lf 3825639475) (lf 13060754226330580041762) (lf 3440975)) (node (lf 101165137297544) (lf 103366643826842) (lf 129207784521898) (lf 100065222246416)) (node (lf 1876149) (lf 5973352521) (lf 139104933028083) (lf 15704809578)) (node (lf 7315365933) (lf 1728595) (lf 14093889000144529899582) (lf 16643981390)))) (node (node (node (node (lf 1204363) (lf 15436914790) (lf 1204363) (lf 1204363)) (lf 96218744414351) (lf 48934106587159) (lf 3490077)) (node (lf 95667109314694) (lf 65424633258023) (lf 108203214782563847118569510) (lf 3162467)) (node (lf 102265051635858) (lf 12684992669) (lf 8855504637150434525356) (lf 10469531676)) (node (lf 6715398561535624495238) (lf 58829174300683) (lf 66528306077785) (lf 136351119769646))) (node (node (node (lf 11208417415) (lf 131957099724906) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 16711885001) (lf 3408175)) (node (lf 10403111059) (lf 12416639157) (lf 66528037642281) (lf 3375473)) (node (lf 18144022421519) (lf 1540272) (lf 62129722499121) (lf 12482723870)) (node (lf 15637881001) (lf 14832771277) (lf 8389615707) (lf 12482887738))) (node (node (lf 11476770955) (lf 133602945179827) (lf 14832803997) (lf 3350935)) (node (lf 30238650327059) (lf 33539064487979) (lf 1925227) (lf 3359103)) (node (lf 811043) (lf 47834058006599) (lf 134706483716275) (lf 12215148598)) (node (lf 102816082649227) (lf 44535523123217) (lf 139104597409980) (lf 16107044931))) (node (node (lf 17043571204107) (lf 12416622771) (lf 1089997568963535010) (lf 3178833)) (node (lf 118759605059720) (lf 68723570860085) (lf 62129722712109) (lf 9664380944)) (node (lf 56628540153895) (lf 14564270279) (lf 139104664576181) (lf 1982627)) (node (lf 15906218155) (lf 14228807826) (lf 3162371) (lf 1876054)))) (node (node (node (node (lf 1105927) (lf 16108003440) (lf 1105927) (lf 1105927)) (lf 96218677297294) (lf 12618104419557713788950) (lf 3490079)) (node (lf 114910844559497) (lf 93696104730989123407855638) (lf 127558852821190) (lf 3424615)) (node (lf 51129505521691) (lf 139100905906333) (lf 7584211047) (lf 10469810204)) (node (lf 3288670247) (lf 129206375243915) (lf 113643749955258445950943288) (lf 12214452278))) (node (node (node (lf 13490004103) (lf 16242311280) (lf 13490004103) (lf 13490004103)) (lf 16174686381) (lf 67626072694811) (lf 3522863)) (node (lf 14161240211) (lf 16711622839) (lf 132506789404841) (lf 3539313)) (node (lf 34636696838159) (lf 614467) (lf 111225344864161882050265136) (lf 737310)) (node (lf 32438747504683) (lf 14832738445) (lf 8255135803) (lf 15369453626))) (node (node (lf 13624270987) (lf 102816619585683) (lf 139103053717661) (lf 3293509)) (node (lf 47832447049751) (lf 94905178124558541550665770) (lf 109412288176133265261412394) (lf 3473791)) (node (lf 1859747) (lf 47834057990151) (lf 134156727894194) (lf 1335374)) (node (lf 6862972516324592599178) (lf 12396576851988690042896) (lf 1056887) (lf 704590))) (node (node (lf 25840603766799) (lf 12685090997) (lf 893029) (lf 3408215)) (node (lf 50029859676187) (lf 68723570745373) (lf 110016824868412175078228012) (lf 126453501706256)) (node (lf 88858040197222780681601030) (lf 15638077641) (lf 136905641074869) (lf 100067235512366)) (node (lf 12684992653) (lf 7852499029) (lf 3293443) (lf 1982550)))) (node (node (node (node (lf 4764917767) (lf 16644874360) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 66526426882133) (lf 3178789)) (node (lf 936845489248239752) (lf 101167352135846) (lf 127008761233574) (lf 3342697)) (node (lf 121506572181645) (lf 4228341791) (lf 7449960527) (lf 131951865233436)) (node (lf 11879653543) (lf 7315497035) (lf 136905641238713) (lf 15369420854))) (node (node (node (lf 900812294115631238) (lf 16913416316) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030800529) (lf 12765696388194831515674) (lf 3473719)) (node (lf 10537312403) (lf 1515701) (lf 136905372803241) (lf 3424633)) (node (lf 10551816850933027094542) (lf 1679561) (lf 132507057856689) (lf 15704342558)) (node (lf 58827831861259) (lf 12322920481182758551622) (lf 114852675792889672658419772) (lf 16241868858))) (node (node (lf 7453250302387237781643) (lf 6863008549520194945170) (lf 1810641) (lf 3342667)) (node (lf 14564139159) (lf 103916399648939) (lf 130307900137643) (lf 9663922192)) (node (lf 1482921) (lf 15436669062) (lf 2007157) (lf 1335386)) (node (lf 1417261) (lf 14027399313) (lf 1007679) (lf 15435874382))) (node (node (lf 43432789794827) (lf 16443220149) (lf 1941733) (lf 3539287)) (node (lf 32437673615371) (lf 16980091067) (lf 132507057873069) (lf 136349106503696)) (node (lf 127005338443943) (lf 15638012041) (lf 9298276040562678857908) (lf 11677646894)) (node (lf 26941189349415) (lf 14295916693) (lf 3482023) (lf 1876058))))) (node (node (node (node (node (lf 1138823) (lf 16643981402) (lf 1138823) (lf 1138823)) (lf 91277957943850287122137102) (lf 14832803989) (lf 3178773)) (node (lf 96216999387275) (lf 31339772796951) (lf 56631493189671) (lf 3490139)) (node (lf 102814874558611) (lf 139100906021021) (lf 139104396091565) (lf 95667980976156)) (node (lf 127005875364007) (lf 58829979623499) (lf 7986798647) (lf 128654538260526))) (node (node (node (lf 10134610055) (lf 16242229350) (lf 10134610055) (lf 10134610055)) (lf 132503030849709) (lf 16711885001) (lf 3309863)) (node (lf 10134659219) (lf 66524279136309) (lf 66527500755017) (lf 3244397)) (node (lf 990895282651873420) (lf 12617973936) (lf 1974385) (lf 1335326)) (node (lf 11879653513) (lf 14027432139) (lf 136904768684216) (lf 136351656640566))) (node (node (lf 5033385995) (lf 32439284424723) (lf 51133398229021) (lf 3473723)) (node (lf 117110136348821) (lf 2039993) (lf 8855486620552901755048) (lf 3391869)) (node (lf 319523) (lf 1876181) (lf 132506990543024) (lf 11677319203)) (node (lf 102815948431499) (lf 62127843434573) (lf 139104664395965) (lf 737347))) (node (node (lf 918828891648401546) (lf 4094074931) (lf 13060772240729089523746) (lf 3457359)) (node (lf 118757323341960) (lf 103366643761306) (lf 1941613) (lf 102264245534736)) (node (lf 1026919682631073954) (lf 7047094345) (lf 136905641320661) (lf 16107044899)) (node (lf 11879686315) (lf 50033618231379) (lf 8658067577) (lf 16912449614)))) (node (node (node (node (lf 1335435) (lf 15704342629) (lf 1335435) (lf 1335435)) (lf 96768768688294) (lf 65426781003847) (lf 3408159)) (node (lf 1187857) (lf 65424633258007) (lf 108203214782563297027211302) (lf 3309923)) (node (lf 102265051635850) (lf 16980091053) (lf 9298226494919463764140) (lf 10469621788)) (node (lf 8486285992611741450374) (lf 58829979607051) (lf 66528306077753) (lf 138550143057966))) (node (node (node (lf 13355901063) (lf 16242262122) (lf 13355901063) (lf 13355901063)) (lf 16174686383) (lf 51133398212635) (lf 3440943)) (node (lf 12013723795) (lf 136901614297269) (lf 108807751488355205353373736) (lf 3441009)) (node (lf 17044242358287) (lf 1507504) (lf 62129454063665) (lf 548894)) (node (lf 15637749897) (lf 15906513101) (lf 8389615675) (lf 12482953274))) (node (node (lf 13624254603) (lf 102816485367955) (lf 16980353229) (lf 3547567)) (node (lf 47830836371475) (lf 33539064487963) (lf 67627280850987) (lf 3383707)) (node (lf 1368227) (lf 56630151028807) (lf 134706483585203) (lf 12482723875)) (node (lf 129205167055019) (lf 62127843434513) (lf 139104597278908) (lf 1982531))) (node (node (lf 43431850270731) (lf 12685058227) (lf 1089999767986790562) (lf 3244369)) (node (lf 118759605043336) (lf 68723570860077) (lf 68726792478797) (lf 9664413712)) (node (lf 30239724199943) (lf 15638012103) (lf 134706483601589) (lf 16644333688)) (node (lf 12685025453) (lf 1744981) (lf 3187075) (lf 15435874390)))) (node (node (node (node (lf 1543626759) (lf 1982565) (lf 1543626759) (lf 1543626759)) (lf 1450033) (lf 12618104419557713690646) (lf 3522847)) (node (lf 936828446616682632) (lf 93696104730989123407757334) (lf 127558852821158) (lf 3457383)) (node (lf 51131384602653) (lf 9298010295745849426076) (lf 7584211023) (lf 15369207836)) (node (lf 7046766631) (lf 13691871370) (lf 113643749955258445950812216) (lf 12214517814))) (node (node (node (lf 11342585993) (lf 136355548954736) (lf 11342585993) (lf 11342585993)) (lf 132503030833297) (lf 12765696388745191374922) (lf 3162419)) (node (lf 14161436819) (lf 12416639145) (lf 136904835915977) (lf 3277173)) (node (lf 10551681742394114621454) (lf 680003) (lf 111225898279995991998988336) (lf 827422)) (node (lf 58827831877675) (lf 15906480269) (lf 2072701) (lf 126456320278586))) (node (node (lf 11476885643) (lf 133603213631667) (lf 139103053652125) (lf 3342661)) (node (lf 12282159251) (lf 94905178124558541550665754) (lf 109412288176132714901618730) (lf 3506559)) (node (lf 10773348927599370633250) (lf 98531217785703672605851654) (lf 134156727763122) (lf 704547)) (node (lf 8633859947400709554314) (lf 16174948557) (lf 1056879) (lf 737358))) (node (node (lf 43432789811215) (lf 12416622741) (lf 958565) (lf 3424599)) (node (lf 50031738724379) (lf 12685107381) (lf 110016824881924623227781164) (lf 128652524994576)) (node (lf 88859811120682653817520134) (lf 14027399305) (lf 9298276040563618513076) (lf 102266258800686)) (node (lf 15906349229) (lf 14564368595) (lf 3326211) (lf 16643981398)))) (node (node (node (node (lf 9597689991) (lf 16912449637) (lf 9597689991) (lf 9597689991)) (lf 62125695688721) (lf 66526426882121) (lf 3195173)) (node (lf 1204243) (lf 101167352135830) (lf 1908841) (lf 3359083)) (node (lf 121508719730837) (lf 4228309039) (lf 7449960495) (lf 16241623068)) (node (lf 12416524455) (lf 6241787981) (lf 136905641107641) (lf 126456051843126))) (node (node (node (lf 1138699) (lf 138555109113976) (lf 1138699) (lf 1138699)) (lf 16174686353) (lf 1810525) (lf 3506487)) (node (lf 117110136283283) (lf 16711622837) (lf 132506789159081) (lf 3449251)) (node (lf 10551816850382935736334) (lf 1745097) (lf 132507057660081) (lf 16107044894)) (node (lf 90068884532266470469812234) (lf 12322920481182758551566) (lf 114852675792889672658288700) (lf 136351925076026))) (node (node (lf 42333143965709) (lf 8929043885775664726162) (lf 1777873) (lf 3490125)) (node (lf 14563844233) (lf 102816351084699) (lf 129758144512202) (lf 9663963152)) (node (lf 1876137) (lf 1646665) (lf 68727597867093) (lf 15435874339)) (node (lf 3288703019) (lf 132505178546321) (lf 974959) (lf 15704342606))) (node (node (lf 25840603750407) (lf 16443154581) (lf 2007269) (lf 3359067)) (node (lf 50029859659787) (lf 103916399665309) (lf 139104127639757) (lf 138548129792016)) (node (lf 100616656707719) (lf 8560262142083443769480) (lf 8121147495) (lf 11677679662)) (node (lf 26941189316623) (lf 14832836821) (lf 3514795) (lf 15435874394))))) (node (node (node (node (node (lf 1204359) (lf 16912449626) (lf 1204359) (lf 1204359)) (lf 91277957943849737030778894) (lf 16443416725) (lf 3244315)) (node (lf 96216999387271) (lf 31339772698647) (lf 108203214782563847118798918) (lf 3318163)) (node (lf 102814874558603) (lf 12685058205) (lf 139104127393965) (lf 100066027552796)) (node (lf 127005338427527) (lf 58829979639883) (lf 7986667575) (lf 131953073193006))) (node (node (node (lf 11208351879) (lf 136354877866086) (lf 11208351879) (lf 11208351879)) (lf 11879702697) (lf 1777865) (lf 3162411)) (node (lf 12013707411) (lf 66524279136297) (lf 66527500754985) (lf 3342701)) (node (lf 8117414155484147122316) (lf 12617973936) (lf 62129722695761) (lf 11677319198)) (node (lf 15637815465) (lf 14832738507) (lf 1121530463204868280) (lf 138550679928886))) (node (node (lf 5033517067) (lf 11289650596080848748562) (lf 68725718605853) (lf 3506491)) (node (lf 954862087519248530) (lf 16711622825) (lf 9150634525732254580904) (lf 3416479)) (node (lf 352291) (lf 125358554317000) (lf 132506722107568) (lf 11678277678)) (node (lf 129205167038635) (lf 44535523155985) (lf 139104127525053) (lf 15435874371))) (node (node (lf 918828892453707914) (lf 7852204085) (lf 133606435250403) (lf 3490127)) (node (lf 118759605059732) (lf 102816283967642) (lf 68727060930667) (lf 9664225296)) (node (lf 1368103) (lf 7047159881) (lf 136905641320629) (lf 16107462768)) (node (lf 12684992683) (lf 50033618214931) (lf 8658067569) (lf 737366)))) (node (node (node (node (lf 1335443) (lf 15705350250) (lf 1335443) (lf 1335443)) (lf 96768768688270) (lf 47834326425623) (lf 3440927)) (node (lf 114908697059465) (lf 65424633159703) (lf 128108608643239) (lf 3342691)) (node (lf 102264984453258) (lf 16980091037) (lf 9298240007367613317292) (lf 10469687324)) (node (lf 8486322021408760414342) (lf 99740291179273090748661770) (lf 70926621024345) (lf 102266795671606))) (node (node (node (lf 13356032135) (lf 136355146301546) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 67626072694859) (lf 3457327)) (node (lf 14161207443) (lf 12416639145) (lf 136905372803303) (lf 3457393)) (node (lf 34636696870935) (lf 12617973936) (lf 111225898279995991999184976) (lf 639006)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 8255266907) (lf 12482986042))) (node (node (lf 10403045515) (lf 133603213615283) (lf 14832738461) (lf 3178821)) (node (lf 30238650327047) (lf 33539064422427) (lf 109412288176133265261609034) (lf 3408255)) (node (lf 1400995) (lf 56630687899719) (lf 133605898215603) (lf 12483584058)) (node (lf 129204361715851) (lf 62127843418129) (lf 139104060407996) (lf 16643981379))) (node (node (lf 17043571204103) (lf 12148170901) (lf 827491) (lf 3342675)) (node (lf 1269787) (lf 68723570860061) (lf 68727060930637) (lf 9664503824)) (node (lf 56628540203047) (lf 13490512009) (lf 139104933028053) (lf 16912449571)) (node (lf 11879686285) (lf 6241820755) (lf 3227907) (lf 15704342614)))) (node (node (node (node (lf 2617368583) (lf 1982693) (lf 2617368583) (lf 2617368583)) (lf 62125695688749) (lf 12618104419007622332438) (lf 3178785)) (node (lf 7674638247921714299016) (lf 93696104730988573316399126) (lf 1044962122311188646) (lf 3506535)) (node (lf 85837127537679366701088780) (lf 4228341815) (lf 7584210991) (lf 126454307012636)) (node (lf 7046832169) (lf 1679437) (lf 113643749955258445145505848) (lf 12214550582))) (node (node (node (lf 13490069641) (lf 138554572243056) (lf 13490069641) (lf 13490069641)) (lf 11879653521) (lf 12765696388745191374874) (lf 3408183)) (node (lf 7748434236364146507923) (lf 136901614297257) (lf 136904835915945) (lf 3252619)) (node (lf 10551816850933027127318) (lf 811075) (lf 111225898279995991730552880) (lf 1875998)) (node (lf 32438747488267) (lf 44535523139655) (lf 68727329235005) (lf 128655343566906))) (node (node (lf 13624369291) (lf 133602945163411) (lf 1135028616360984732) (lf 3162439)) (node (lf 12282159239) (lf 94905178124558541550600218) (lf 130307900334283) (lf 3539327)) (node (lf 1482915) (lf 127007083520135) (lf 1099011914909499570) (lf 1335382)) (node (lf 8633913990596238000266) (lf 14027432081) (lf 1056831) (lf 827470))) (node (node (lf 43433863553039) (lf 16443187381) (lf 1876195) (lf 3473751)) (node (lf 32437673615379) (lf 12685107373) (lf 139104396091627) (lf 131951059927056)) (node (lf 100617059377319) (lf 15638143177) (lf 9150688575524852891828) (lf 11677491246)) (node (lf 15906218125) (lf 14832804051) (lf 3350935) (lf 16912449622)))) (node (node (node (node (lf 10134560903) (lf 16913309820) (lf 10134560903) (lf 10134560903)) (lf 62125695672337) (lf 16711885013) (lf 3309861)) (node (lf 1812127763) (lf 101167352037526) (lf 66528037642343) (lf 3391851)) (node (lf 846763051944411276) (lf 4228309023) (lf 7449927759) (lf 136349911810076)) (node (lf 11342766217) (lf 7315529805) (lf 136905574121688) (lf 128655075131446))) (node (node (lf 2885804043) (lf 8855234388183685070992) (lf 68725718605909) (lf 3522871)) (node (lf 12147990677) (lf 16711622837) (lf 136904835670185) (lf 3187075)) (node (lf 18144022470673) (lf 1876169) (lf 132506789224625) (lf 1982494)) (node (lf 102816082665643) (lf 12322920481182758518798) (lf 114852675792889672121417788) (lf 138550948364346))) (node (node (lf 9887652997286160605194) (lf 8929061900174174208146) (lf 14765719760) (lf 3359055)) (node (lf 14564139157) (lf 846779546229620890) (lf 129758144512170) (lf 10939924496)) (node (lf 1482925) (lf 5436416071) (lf 68727597867061) (lf 15436374118)) (node (lf 7315234859) (lf 16174948497) (lf 974911) (lf 16107044942))) (node (node (lf 43432789794823) (lf 9002857885867424759956) (lf 1892455) (lf 3391835)) (node (lf 50031738740763) (lf 139100906021045) (lf 139104127639725) (lf 10469228572)) (node (lf 127005875314855) (lf 1663051) (lf 8121147479) (lf 11677769774)) (node (lf 25841409253391) (lf 16443449557) (lf 3547567) (lf 15704342618))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20fe28985150fb5 0x121a420c371068d 0x145c3c148438afa 0x14843c348459046) (w 0x80a422c8450a26 0x1b34348484780e6 0x212e35e862c9093 0x1af435d484d8d26)) (q (w 0x1aec35e86ac909f 0x214623384928d77 0x1642314c6cd0c51 0x1ed2429c49f0afa) (w 0x1b2c2f1485581fe 0x1b3436546018c02 0x121c42486b890af 0x15f4289849f10a6))) (q (q (w 0x1906366864090b3 0x1ae242dc5fb0d29 0x684264485790ae 0x217e36686aa90bb) (w 0x17fc30a48618d96 0x194435b86a490c7 0x84a279c33909e6 0x5bc10046a5839a)) (q (w 0x18a631486aa90cb 0x1b5a433c6d50bc5 0x21a630a85e30bfe 0x21ae31786b10c21) (w 0x21b639381cd0e55 0x1eba437c1670541 0x1fb2438c5af0b62 0x1fd2439c57d0afe)))) (q (q (q (w 0x21d643988270b06 0x1dea43bc0ff0271 0x1e9243cc78b0afe 0x1e5243dc57f0b0e) (w 0x21ee43d87f50b02 0x21f62be85810f39 0x1cac43fc1b90405 0x96400848818e4e)) (q (w 0x1afc31a488382a2 0x91e0aa82470c36 0x18d61b68491098d 0x16ea442c2770af5) (w 0x221e2f2855f05d6 0x1382348c85f0d21 0x222e107888980a6 0x96a446c86b0271))) (q (q (w 0x7ac2e5488f84d6 0x13dc2a0489183ce 0x194635b86509127 0xcb244ac2bb02c9) (w 0x1d5c0084897845a 0x226e35886649133 0x206c16284290b4d 0xcb22d3c47908fa)) (q (w 0x1a24333489d8472 0x18e2450c631113f 0xc5c39548a38bf2 0x19f6366867c914b) (w 0x229e3d785ab0f7d 0x190a454c5fd0c8d 0x22b630688ab8d8e 0x42454c8a90d09))))) (q (q (q (q (w 0x19f4361475b8eb6 0x1d3e3a78010915f 0xca419681ed0629 0xce42fb86549163) (w 0x1b442f148b38c42 0x11342248346916b 0x22e60f8832a916f 0x225245dc30d0b9e)) (q (w 0x61410648958582 0x22fe2fd862e917b 0x42e086800b0215 0x184c14a85fd0c79) (w 0x11ec23e85c8821b 0x230e35e86749183 0x231e20a88c58c1e 0x20f2464c6cd0ce1))) (q (q (w 0x183a465c7f70afe 0x17fc35948cd9146 0x161c39848cf8a6e 0x1d2c00848d18e52) (w 0x235635886d291a7 0x814317c5e30c5e 0x23662ff863291af 0xc3446dc2210655)) (q (w 0x237e36386c491bb 0x592470c5fd0c25 0x89c0b248e38342 0x1e6c3a5877305ea) (w 0x2252472c1ed0f1e 0xbdc17d881f0ee2 0x23a6110816491cf 0x1e6c3a582f71129)))) (q (q (q (w 0x17f4318474b8f1e 0x5922fec613040a 0xce23abc7eb0eae 0x54417048eb8c9e) (w 0x11f42e548ed829e 0x23b444a88ef88f6 0x207c3b8816491db 0xaec16088ed0ee3)) (q (w 0x1eb42bf87bc91e3 0x1cc42bf874091e7 0x23de214887a91eb 0x23e639485810e81) (w 0x23ee39e85150e5d 0x17de0aa85f70c41 0x23a2310c5630b45 0x79417048e9844e))) (q (q (w 0x238a47ec2f7064e 0x168c2d2847d0ace 0x11f42a948e3829a 0x240617d82e291ff) (w 0x240e171805505c1 0x18da482c1cd09c1 0x242616a89079156 0x137a485c5630aa5)) (q (w 0x1b3432f490d88ce 0x2446363867e921f 0x17943a149138ce6 0x1e341168836922b) (w 0x246644d8610922f 0x12bc3f6491b877e 0x12cc24c491d8fe2 0x12bc3c3491f82f6)))))) (q (q (q (q (q (w 0x212c31c49218f06 0x9ec0d381649097 0x248e0f685a30b4a 0xc34492c2330655) (w 0x5340a8829a924f 0x10a42d389231253 0xac4194832d0b12 0x101408e80c69247)) (q (w 0x9b414d411d84f2 0x1edc2d987fe9257 0x29408e487190e2 0x1c9c18d8774823b) (w 0xc8418c872a925b 0x24ac474492f925a 0x1faa474c929030a 0x1cea494c81b0afe))) (q (q (w 0x1262495c73d0a22 0x6141094931830a 0x1ce428f872e9267 0x1cbc28d873a926b) (w 0x24e624f848a926f 0x14da49dc7390e7a 0x144c24f893b0d22 0x4249dc7390e7a)) (q (w 0x147c3f6493d8e8e 0x1d4c008493f8fa6 0x250613780c68ea7 0x24ee3a0857d1275) (w 0x250e23b847d0aa1 0x4ea4a2c1cb041d 0x251e190820510d6 0x131a4a4c14d0319)))) (q (q (q (w 0x252e2a2854306e6 0x25360bb82270421 0x4ea4a7c6890da9 0x924170495190d2) (w 0x11f42d0495385ea 0x94c14e495588f2 0xddc2a3425381aa 0x17ec357495786e2)) (q (w 0x20ac28e87868d5f 0x145c288878492b3 0x7d4270495992b2 0xeb4287495b83ce) (w 0x1b3434e495d88f6 0xbbc0dc82d68d3b 0x2586314853092bf 0x151c2a183ad0a19))) (q (q (w 0x1ff24b1c15d0356 0x14ba4b2c79702de 0x9cc18a4967893e 0x25ae35c859692d3) (w 0xb8a4b6c47b0a19 0xa424b7c26b04e6 0x212c10349719096 0x25ce35f85ea9097)) (q (w 0x25d60aa80030c36 0xea4bbc49d0b25 0x17ac001437986f2 0x8b42a345eb8bda) (w 0x25e62ad85ba8bdb 0x18aa4bdc1e503ad 0x1e2a4bec6430d8e 0x19224bfc7bd0372))))) (q (q (q (q (w 0x118426e45ff8bfe 0x26060b7848c8c93 0x11ae0a9847708d5 0x18ea4c1c6410d85) (w 0x15c27145fb8bf6 0x14c271463b80aa 0x13dc26f498580a2 0x217e42f865e930f)) (q (w 0x1cf24c4c4f70b91 0x241c169498b845a 0x263635886a0920f 0x7b4107498f8c8a) (w 0x17ec34a499183ce 0x264e0dc84d28bf7 0x263e269898f05ad 0x142a34fc6c70d3d))) (q (q (w 0x12c42a049958a7a 0x18a63148202932f 0x9042fc86390521 0x18e620185ce8bf3) (w 0x19624b8c16f12e1 0xbec2e646598d7e 0x266e10a85349333 0x14d24cec4e70b7d)) (q (w 0x1af4349499f89ce 0x25864b082049343 0x15042a281a7098d 0x268e2128346898f) (w 0x19824d2c3f7068d 0xa52321c6430d8e 0x13122fdc48b0bf6 0x269e2cf85a30356)))) (q (q (q (w 0x164a4d4c1a70b49 0x263426949ab8ab6 0x25740fa88b8935b 0x18ce4678632935f) (w 0xa8414e819d1291 0xcb4139832a919f 0xc4b9864e9363 0x9b419449738672)) (q (w 0x26d6447825b1367 0x26de121824512e9 0x26e62e2827b0af5 0x26ee17d82f908ad) (w 0xa824dec3d9068d 0x12742d049bf84aa 0x270e12a82e69383 0x5524e2c2f705c9))) (q (q (w 0x7b419448b39166 0xba42e749c7865a 0x272e1ff85c89393 0x27363f380f50e1d) (w 0xd62234c47708d1 0x6740b249cf86d6 0xa741508273038e 0x274612a82e305ce)) (q (w 0x1df24e9c4030aa1 0x6ac2d149d58b66 0x8ac10749d78b3e 0x276e12a855893b3) (w 0x16524eec6c70c19 0x1b3a42bc5e310ae 0x178c21a89df9222 0xe041c4897293c3))))))) (q (q (q (q (q (q (w 0xdcc1b4849893c7 0xa4c466813a93cb 0x9cc0fa8164919b 0x279e2d189d70b92) (w 0x1642286c3b10a19 0x150a4f4c49d0ab6 0x139c26749eb8472 0x151a4f6c5a90a22)) (q (w 0xc6c09b49ef895e 0x277433f49f181fe 0xce4328866c93bb 0xf944b9465187a6) (w 0x105420880cd0cdb 0x19b61f3866c93e7 0x123424384a302e5 0x178c097843693eb))) (q (q (w 0x1a5435886d30d06 0xfc4343862513ea 0x27cc00189e30be6 0x160c28a80d10cda) (w 0xfc61c0838906a2 0x12843368417019a 0x123424383bf002e 0x1ac433a86930cca)) (q (w 0x145436886d30d7a 0xe041c483510b06 0x109c2108346802f 0x268e20f89a28943) (w 0x10e24dec3d51379 0x27ce2d7838701e6 0x151c2a081f10a19 0x1a84358868293eb)))) (q (q (q (w 0x440e081648d43 0xb820e0c18702f6 0x4da4fbc27104f6 0x196a4fcc31b01e2) (w 0xc1c785f50c96 0x27ee12a85528cb7 0xb942a385c30a1d 0x62c12d81590336)) (q (w 0x13fc2bd49fd84e2 0xa640b285a513ff 0x156413889fd02fe 0xda41f584950aa2) (w 0xd644e7833d06da 0x13224fec46709be 0x15940b28a0189f6 0x168c5004a038ada))) (q (q (w 0xfd4125829902ca 0xd1c50185510aa6 0x27fc0b24a018342 0xfac2a8855904e2) (w 0x62c500833d096a 0x1d1c249849b0342 0x15c4fe84670f02 0x1d1c27184df0726)) (q (w 0xe4e00584670f02 0x15640e8856d04b5 0x1d1c23383930aa2 0x72402d49fd8016) (w 0x117c0b2808f0122 0xd407384050186 0x256c45c405b8842 0x1d1c075808f912a))))) (q (q (q (q (w 0x23c02d40918f02 0x6a40d2832c80b7 0x1e043a3805b0076 0x23e27b878c80b7) (w 0x364210805b0121 0x13ec0b2405b8016 0x168c4eb89a704d6 0x1554061c4230123)) (q (w 0x6a63c087470aca 0x1794047c08f0f0d 0x231c09b44238bd2 0x23a45cc31f01a6) (w 0x178c42185ab093e 0x1e32047c6d50d2e 0x117c21c84490b56 0x278c1dd83c3073a))) (q (q (w 0x106420e83e70cda 0x4f420a841700fe 0x184c33386790d0a 0xc7c069808f0d12) (w 0x6a43c5877d0e4e 0x1d143bb877b06a2 0x161401e83ed0efe 0x138c23080ef0ee6)) (q (w 0x1de428f805b00aa 0x1e2a02dc9fd0f06 0x16c463c4230352 0x7444e1405b93fa) (w 0x27fe259849493fb 0x15a40b2850f02fe 0xe4c2a881c90ada 0xd043c0874708ce)))) (q (q (q (w 0x281611b832c9403 0x15942aa89a30121 0x281e50081a88123 0x12942434a0980b6) (w 0x1a1c346846513c6 0x129c0b944a58be6 0x18942328487091a 0xc2f986870d1a)) (q (w 0x1a4c09b80d1019a 0x1b4432686bd0c2a 0x24bc2f180ff0dae 0x1ddc4ea877d0e4e) (w 0xf4265877f0e8a 0xd4428f87750b06 0x282e3c5877b0ef2 0x4ac00184a50781))) (q (q (w 0x147c2c180d1019a 0xe7421c412b86a2 0xe7633689e30776 0x4f420e83e700fe) (w 0x19940958415082e 0x185433f86750d26 0x193436386bd0d62 0x1b5c36786d10da6)) (q (w 0x1c9c49785e301fe 0x1e2c50589d50efa 0x1de428f83511412 0x1d143bb89fd0eea) (w 0xf41f684cb0efe 0x1e0c3bd85830502 0xca2252c05b1402 0xabc1964a09861e)))))) (q (q (q (q (q (w 0x594506c2391417 0x15b42b4895b0a1e 0xd0412a855505c2 0x17cc3438624941f) (w 0x121c001819502e6 0x1a4c06880cd091a 0x1b4430986bd13e2 0x16cc04785e30d12)) (q (w 0x1c9c5078775125e 0x1d1c3a287770efa 0x160c140803d0f02 0x147c02a84e308c2) (w 0x1e0c3bd877906a2 0x1b820b9c78b1402 0x106403a845f07be 0x127c20a813d0f0e))) (q (q (w 0x1af434984870256 0x1b4430986670cf2 0x23c2f1844b0d12 0x1dd4497810b0b66) (w 0x5cc507877d0e4e 0x147c1a88a070f16 0x15427184610ef2 0x1dec2c184a501de)) (q (w 0x1dfc3a387450eee 0xf41f684cb0f02 0xf602d8a010f06 0xf421180910f15) (w 0x1e043a3805b1402 0xc7c393403d8682 0x1b1436386cf0bc6 0x96c17282e90b76)))) (q (q (q (w 0x15f428f87470ee6 0x49c382405b8f16 0x16ec22382e90123 0x1b34361812b8b72) (w 0x27f449785e30d96 0x108c2be85ab00b6 0x100c28f878b0f1a 0x15b42b28569080e)) (q (w 0x15442ac87830ab6 0x135c3bc877d0726 0xf402c804d00ae 0x19e201ec4e50016) (w 0x16e20a85e3129e 0x15442aa84670185 0x30e3a387810aca 0x220c2ac84d905cd))) (q (q (w 0x1fc20e839c82e7 0x4f420a841700f6 0x185433f86750cca 0x193436386bd0d62) (w 0x1b5c36786d10da6 0x1c9c2f180d301fe 0xd4428f89d50efa 0x5cc3ba83170ef2)) (q (w 0xfb43bf87450eee 0x16043a38011013a 0x5ce3bd87830f16 0x19b20cac6cf0bc5) (w 0x1fc20e85b90886 0x105420b86c300f6 0x184c33c86cd027a 0x23c2f186890d96))))) (q (q (q (q (w 0x1c9c2d5831f01a6 0x1de41a8851f0efa 0x11842ad85690f1a 0x3bc05885590aaa) (w 0x1ddc3c1877b02e6 0x44272877f0e8a 0x1e2c2c08747007a 0x7ac0e940c38186)) (q (w 0x5ce2ac84e31106 0x4412b80d5016d 0x2ac46740b78e8e 0x95c2aa8407016e) (w 0x119c46380c30ee6 0x1d1c01e801102e6 0xf601e8341072a 0xa7a05bc3050e09))) (q (q (w 0xca2061c17d056a 0x1b1c367417385f2 0x16e42f1839d8d8a 0x15b44ad8164894b) (w 0x13642aa817d05c2 0x5f64ed8255137e 0x16ea26bc6550671 0xbbc04846138d86)) (q (w 0x1e344ad81f70b76 0x15a4203840302ca 0x1e043a3855b0ada 0x13ec3c3409189ca) (w 0x92c2438165093e 0x2442a8855508c2 0x1b3435e86c30d26 0x16cc2f186cb0da2)))) (q (q (q (w 0x5f43ba810f125e 0x1e043a380d70186 0x1df42be8007000a 0x15442b4878c8123) (w 0x23c2f184610b56 0x19a0bec57d0daa 0x25422f81f70896 0x1a403a86e10062)) (q (w 0x278c1dd83c10786 0x105c20c841d07ce 0x1a243338679082a 0x1dcc069831f02fa) (w 0xd443be87270122 0x15f43bc851f0ef6 0x1d143bb81a90f16 0x141f683410efe))) (q (q (w 0x19e3c1803d0026 0xe52048c31f0ee5 0x1403380958682 0x6044ff4067807a) (w 0x12520bec1650a1e 0x5645018493005e 0x15442b6856902fa 0x19a0c0c34108ce)) (q (w 0x1d1c01e8181118e 0x235434a403d8f02 0x211424f88430bc6 0x1a4424340678f0e) (w 0x1a2433c41818a5e 0x34403f813c8353 0x178c1ce85be8c2b 0x34c18f805a873b)))))))) (q (q (q (q (q (q (q (w 0x1896064841480b7 0x1c1232ac1d11105 0x2c0e94691888e 0x17fc36b46c584b6) (w 0x231e2f182d90dab 0x1dd2095c5ab0255 0x193431f48d585f6 0x178c14986d70c7f)) (q (w 0x23562d988d48c9b 0x19da4a7c2ef05a9 0xcb24eac4150d62 0x6ac19649fd8546) (w 0x280611c832a93ff 0x1dd2501c2a30651 0x281e17482ef05c2 0x283e3c089a3134d))) (q (q (w 0xa74508c02b1291 0x106422f4a138536 0x285e2d5805b142b 0x1dd449780ff118d) (w 0x6c450b877304aa 0x90439385ab09c6 0x1e0421489a69433 0xc7c12a87729437)) (q (w 0x1b4c2f18a1d925e 0x127c42186950d62 0x11842a58a1b0f16 0x21143c385e71432) (w 0x1e0c2c187270b56 0x10644ea86949433 0x59c47180c9091a 0x59415b829b053a)))) (q (q (q (w 0x2842471c5830ace 0x275614d829d02b6 0x1dcc47188850af6 0x15542ac8461142e) (w 0x1dec2c183511432 0xea43a387790e4e 0x179c28083ad0762 0x1e0c27e878d0f0e)) (q (w 0xf41a384f9108a 0x1b12508c77d0f02 0x1254017817f0caa 0x5942bd84b70926) (w 0x15442ac84e304e2 0x13f42808a1108ce 0x1d1c01e83470752 0x34c09b403d8f02))) (q (q (w 0x268c1fc89a68d8b 0x21842f14a11868e 0x1a2c35f864e90c3 0x160c3bd464f8672) (w 0x27443b94a198f06 0x1e043a3892f063e 0xbec49749d18e4e 0x287e24f88429437)) (q (w 0x269c2a9878b08c2 0x4ac208855b0832 0x1af436186750d26 0x178c36586d10d9a) (w 0x2d405485ab13a2 0xfac3c680af0166 0xd0427e83b1076a 0xf41f184e50f02))))) (q (q (q (q (w 0x1df450c88450f0e 0x1e0c3bd877906a2 0x28861e1845e8257 0x138c32f837f0775) (w 0x60435584610d9a 0x143c0f58a210a5e 0xd4427287810b6a 0x1e1c24f877b0ef2)) (q (w 0xf141e4864e8303 0x1aac047852f08ca 0x19c433c86cd0d12 0x132c3bf87450eee) (w 0x14ba047c49f09ca 0x28841dd464f9442 0x193c35586cd0cbe 0x107406880cd13c6))) (q (q (w 0x286c0478411082e 0x127c0c0878d0b9a 0xfd41fc83f70f16 0x4ac1a38a1107da) (w 0x1e043bf87450eee 0x1e1c01e83e309ca 0x1c9c3be8a19108a 0x1e0c3bd877906a2)) (q (w 0x1e3427e8a10811f 0x23c21185e70f16 0x23e01e87810f0e 0x10ea095c2af0535) (w 0x3344f183c1025a 0x19d4332841701a2 0x1b1c35e86b10cfe 0x60636786d10da6)))) (q (q (q (w 0x225422f853d0659 0xfdc1fa84fb0e8e 0x1e0404784f9068e 0x6742d2408f807a) (w 0x592327c4b7092a 0xfe42b383470a02 0x197e0e984e28a03 0x19c625b817f0929)) (q (w 0xfd41fb89e70b99 0x19e627e8563068e 0x22561ca800506b1 0x154c24984b70a01) (w 0x119c00380b506b2 0xe5400283928a03 0xd0428781eb09c6 0x23c233850107d6))) (q (q (w 0x1d1c3c0803d0cf2 0x125401783588a03 0x12744f3c4930cf3 0x124c42e849a9433) (w 0x173416d825a90bb 0xe540be855309c6 0xfac1a083f907ee 0xb40ad8159053e)) (q (w 0x6840d58005000e 0x1d1c4f383590992 0x119c280885d007a 0x167a280c781011e) (w 0xe5432f4a23895e 0xd640c5849a8cbf 0x92c127865f000a 0x119c4f384b302ca)))))) (q (q (q (q (q (w 0x13e41a383f90aa6 0x1e043a3850109f6 0xf60478467007a 0x1722047c2b3053d) (w 0x3fc16c45018ac6 0x1e3445b85008cbf 0x1402512c7810bce 0x238a513c78d089a)) (q (w 0xacc230855511fa 0x238e49789db04aa 0x16f2514c1a10989 0x156c2dc4a2b8ab6) (w 0x121c20c8527134e 0x1b2c36686c300b6 0x178c36886bd0d26 0x121a516c583063e))) (q (q (w 0x278c26e836708c2 0xefc1dd807f06fe 0x28b421e8a16945f 0x194c343868d08ca) (w 0x28bc1e183c90672 0x199420b83e707ca 0x1af435886750d26 0x16c2f186d10da6)) (q (w 0x160c26580d3063e 0x10e250bc3510b56 0xdfc3ba8a2d81fe 0xeea517c4dd13b6) (w 0x11842438527002e 0x1d143bb85b9145e 0xd442d585830efe 0x1b2c36686c30ee6)))) (q (q (q (w 0x1a4c36786c70cfe 0x1ac433286d10d7a 0x192400b45278da6 0x10f451083bb06fe) (w 0x10a44d3855b0a4e 0x178c36986b10cca 0x1c9c50b877311c6 0x1ddc2d5877906a2)) (q (w 0xe5c3bf87470e8a 0x160c4228781068e 0xf43c38a250ef6 0xf4513877d0f06) (w 0xce200bc781068e 0x16ac2f145278ca6 0x19fe23085508c93 0x1a4c42988430ab6))) (q (q (w 0x1b4436686bd0d72 0x1b1e24f85e90d96 0x15442ac82710af5 0x56c015818c8d97) (w 0x22142bd829b053a 0xc7c3b982550aaa 0x1ac43698649125e 0x1b2c23088430d2a)) (q (w 0x15f43c087470b6a 0x63639387830f16 0x156426f82db0ee9 0x21642f184610b66) (w 0x1b1e2be85e90d8e 0x1ac436988d50bc5 0x1a3423288430d2a 0x106c19c86530d0e))))) (q (q (q (q (w 0x156c50d86c7083a 0x1e3445b85c90b9e 0x1ddc3bc8351031a 0xe5c265877f0e8a) (w 0x127c2be85e9108a 0x1dec3c187870f16 0xf43c08347002e 0xf5426340178efa)) (q (w 0xaf44d98554831b 0x12ec11981650ace 0x1d1c1ea85410a8a 0x5c3c08347007a) (w 0x3cc05b87748673 0x26f426340b781fe 0x5c3c0803d0672 0xce63448684802f))) (q (q (w 0x168a329c6d50bc5 0x1e044d18685858a 0xa4a363c5650682 0x1b1c00b429381a6) (w 0x1e0c2be80668d8f 0x1b3650e872680cf 0x1722367c3170ee9 0x1641ca46d58892)) (q (w 0x235626f84dd10b3 0x287a329c65305a9 0x238e3c18787108a 0x1b52048c0910e4d) (w 0x17943c689b38ad2 0x199403a83be942f 0xf7c35883c30dc2 0x192403386d3098e)))) (q (q (q (w 0x1b3436a878d0b56 0x15f43c0877d0e4e 0x1e0c28f878b142e 0x1dec3c1877906a2) (w 0x1b1c2a884610aaa 0xf8250ec03d002e 0x117c19680ed0126 0x19c18f87730562)) (q (w 0x1e0c3bc83510e4e 0x150c11981648127 0x1a5c243849d13d6 0x1d41df86670d12) (w 0x131c1ef83c30dc2 0x147c1a884610126 0x1de446a87270b56 0x15f43c087470efa))) (q (q (w 0x100c3c687830f16 0x15b41ff8569080e 0x285c1a0877b143a 0xf400b86c70f16) (w 0x178c4ef8436802f 0x1b1e45b85c88127 0x21624efc3510775 0x79c0e948598682)) (q (w 0x166422f4a1785b6 0xe942e786cb13ce 0x1e0442c8347074e 0x137402c8a170aa2) (w 0x5c48684670ab2 0x150200bc747007a 0x1d409c4747895e 0xa74015829a90b3))))))) (q (q (q (q (q (q (w 0x1d448d8138942f 0x28942f4878a9237 0x21be064886e943b 0x4bc06683f10875) (w 0x1a0c2088417083a 0x238c34a86b10cee 0x1ddc3c38a110f16 0xf8c3c0877f0e8a)) (q (w 0x1e0c1a885db0b06 0x21bc246412f863e 0x1a2433b8697082e 0x160c33286670d62) (w 0x199603a86e087e3 0x199e1e183df077e 0x199c26382b30b45 0xc7c3b9812f07e2))) (q (q (w 0x11843bc872706a2 0xf42f086cd0aa6 0xfd43be878307c6 0x5c3c0834707f2) (w 0xf42a788d4825f 0xd9c24343f1802e 0x1af433a86930822 0xd4432481810da2)) (q (w 0x16ac3bc87270a3e 0x154c23086c70f1a 0xfb41fc812f07e2 0x1dfc3a28777068e) (w 0x5c1f1803d0f02 0x1df43c1877b0b06 0x6060538940825f 0x97a1b3c15308d1)))) (q (q (q (w 0x5340c5425f82a2 0xfc623e85768317 0x11b2234c47d0af1 0x54412e446d82a6) (w 0x74e0a781d284bb 0x7520ebc14f03ad 0x5340c741d5829e 0x15de23c8634831f)) (q (w 0x96a2bac47d0ae9 0x11f4442425b82a2 0x15ee23e857a8af3 0x142a0ecc14f03b1) (w 0x11e4261450b88f6 0x130623c84c08987 0x1322262c4790989 0x11ec28744c988f2))) (q (q (w 0x142623d85088a1f 0x25ea31ac151111d 0x100c4dc4649829e 0x1a4e2f488528ceb) (w 0x221a2b0c4750ac1 0xccc1c846958b5a 0xe3e199838e8723 0x12b20dec1470379)) (q (w 0x11cc27a44ad88e2 0xfa619a83e889eb 0xd520bac14502e9 0x52c23143558662) (w 0x11960a5846488c7 0x2652358c2b10e95 0x35c06146bd88f6 0x1b4647388f08187))))) (q (q (q (q (w 0x1b123a5c1511369 0x52412346c5863e 0x214e19188e8848f 0x702437c5ad12bd) (w 0xccc32d41c1829e 0x220649788808cb7 0x278a442c31f1199 0xcd433648878666)) (q (w 0x16e2c3805a8cdb 0x5f2447c93b0e71 0x17cc001417d8012 0x17d62fa80028be7) (w 0xa2f7c5ef0005 0x186c0aa40038be2 0x186e30e81548be3 0xe8a0aac61f02a9))) (q (q (w 0x1b5c2f143a38cba 0x178e36985e28c3b 0xe8a305c6890c15 0x1afc34543a38d12) (w 0x195e35f86568c3f 0x186a313c6bf0c4d 0x1adc2f7461b8d82 0xe35480028bdf)) (q (w 0x149a2f9c6870be5 0x192c30445278d0e 0x186632586188c13 0x422fac64b0be9) (w 0x55c008414d829a 0x54e0a9801082af 0x420a7c14f0021 0x1c94008415182a2)))) (q (q (q (w 0x19763af80108c97 0x42343c76b0021 0x1c0c00846898ece 0x1aa63b680108d17) (w 0x4235bc7630021 0x240b240118dbe 0x3600681648013 0x118a007c00f02c9)) (q (w 0xcdc2324165866e 0x596237816488c7 0x11b2231c46f08c5 0x6842bb446588ee) (w 0x15de23e867488db 0x23b233ac3ad0d79 0xc6443746bd85f6 0x5f623d817c8d7f))) (q (q (w 0x4bc2f286850f15 0xfe4363878d07ea 0x1e0401e8017068e 0x2bc05989d0825f) (w 0x238a342c34107d6 0x12742cf878b031a 0x268420884870832 0x11842d588b51186)) (q (w 0x1e0436385530f1a 0x4bc34283e3007a 0x6363c18583002e 0x1b0620e841b0a4d) (w 0x10ec20b812d0781 0x178c48888c31136 0x1e32369c195116a 0x16cc2d587751202)))))) (q (q (q (q (q (w 0x152426e837f0da6 0x1a141f1803d031a 0x2cc2c187270efa 0x4bc1a083eb016a) (w 0x1de41a8851f002e 0x3a0c6c7830ef6 0x137c2a981e50ace 0x19dc42d848708c2)) (q (w 0xa843b980d3082e 0x150424e81a71292 0x1e1c1ea8545098e 0x147c1a8818d143a) (w 0x160c00380af016a 0x1dec1f587790e4e 0x5c1f1803d0f02 0x4be09783410f06))) (q (q (w 0xfaa0c6c18904b5 0x79c0074549816a 0x166c2bc82770b9e 0x126c0d0818b053a) (w 0x2bc05a83590aa6 0xd041d383eb000e 0x137402c89e7072a 0x5c0978467121a)) (q (w 0x277a097c781007a 0x1982342c519070e 0xacc3b946d79222 0x1c0e07a894e8dbf) (w 0x542392c0b50aa5 0xfaa3afc00d0012 0x1512392c5510e4a 0x140c36347638762)))) (q (q (q (w 0x17942f4878d0f0e 0x166c19347678f02 0x1db602a81d48ed7 0x15ec17182e102be) (w 0x233a2bbc8b70aee 0x752437c007015e 0x2cc17382e303ce 0x218429a48cd8016)) (q (w 0xb3e16784d2919f 0x1d4471c9dd0271 0xf5450e878691cf 0x3cc36248e9875a) (w 0x1e1c28184c691db 0x24ee1fb89d291e3 0x25062a983f90ab1 0x154434283ff1441))) (q (q (w 0x1b4c2f183e31136 0x146449d89410d9a 0xd441c385830e4e 0x27cc38249498b5e) (w 0x1c9c3bc843d089e 0x23341f5494f8efa 0x257e366892f0ab2 0x3240b3808f0f15)) (q (w 0x105424585910ee6 0x19b41b1836500b6 0xf042ad807b00fe 0x216c0d485510d0a) (w 0x219c1f186b91136 0x257c36986010bc6 0x1e044a48347072e 0x14641b387450efe))))) (q (q (q (q (w 0xd441c385830e4e 0x16bc3c1877b0ef2 0x23e09787850efa 0x15943c685e50f15) (w 0x22a416a49498ad2 0xbec05b87750876 0x17943c685cd05d2 0x34c36f497b8bae)) (q (w 0x199c33188c3082e 0x283c22f89490b46 0xf8c1fa897b0f16 0x250412089490aa2) (w 0xd9c3c083471276 0xe1c2c187270a32 0x1e0c3bd877906a2 0x4bc3c2877d0b5e))) (q (q (w 0x8f43324667811e 0x1e1c44d85450782 0xec44a78a1d0d06 0x1df41c387270a32) (w 0x1de41a8812f0f0a 0x199c47487830ef6 0x23c4365497b811e 0xd043c085890bd2)) (q (w 0x265648c813891e3 0x1e2c4dac42908bd 0x23a4097836711e2 0x23e4bd808f0cce) (w 0x3fc20b89130875 0x23343b9877501a6 0xf8c1f580b510de 0x16bc3338341011e)))) (q (q (q (w 0x1df42c1838706a2 0x1e0c3bd87790e4e 0x25b2047c12f0f0a 0x199e2a0854703e2) (w 0x27b4466c98d0bc5 0x23c63c2878712b2 0x1b542e681f50a15 0x34406685f492f7)) (q (w 0x22bc21c49b98276 0xbbc22380f50b7e 0xeec1a4885c93a3 0x219c478889f08c2) (w 0x274e3c2851b0f02 0xcaa4efc5651445 0x110c33649e38616 0x27b2507c4390876))) (q (q (w 0x1c1423089f30d42 0xe1c21e844b1276 0x1ec0988a0e8d43 0xeec1de83530696) (w 0xce4507ca210263 0x11844f686a3113e 0x1d143bf86cd1282 0x1a842d783870a36)) (q (w 0x21e44e94a118e4e 0x250414c849a93a7 0x161c1a484610ee6 0x1a7430083bb13da) (w 0x127429786ab121e 0x274c2b285a30b3e 0x1e1c273851b0ef6 0x1a845088a210f0a))))))))) (q (q (q (q (q (q (q (q (w 0x1e041a3808f0f0e 0x1de41c387270ef6 0x4bc3c2877d0b5e 0x1a8648881948d3b) (w 0x1c142aa89f30d9a 0x10f422583f70806 0x274e2d7851b0e4e 0x3bc17c86910871)) (q (w 0x13540d882e705c2 0x1a462d789110d3e 0xf7c332c6650779 0x289622f8a118786) (w 0x250423086910cc2 0x146c393892f0d9a 0x27ca513c785070e 0x227c5124a2f888e))) (q (q (w 0x21e44e98a2710ce 0xd1c047869d13be 0xe1c28d87270f02 0x1e143be85af0ef2) (w 0xf8c33f469d825e 0x244434f843b099e 0x277c2728879032a 0x25ec36a8a1b016e)) (q (w 0x1e3445b85690b9a 0x1e041a3808f0d3a 0x1de41c3851b0e4e 0x4bc3c2877d0b5e) (w 0x19fe3c083470842 0x1a8c19c894f141d 0x118434889ed0cc2 0x1dfc366895f125e)))) (q (q (q (w 0x1dec2d783410e8a 0x1de41c3851b0e4e 0x954503469d8f0a 0x161c2df81b10ee6) (w 0x654361877509a6 0x244433e89d1131a 0x253c38286d58d06 0x1dec2d7843d089e)) (q (w 0x274e3bc83870a36 0x16bc22386d513e5 0x286236ac3870a36 0x1aac4f6852f08c2) (w 0x139c330890f0d3e 0x1b841eb845e940f 0x288450383bd00ea 0x23c273869d13a6))) (q (q (w 0xe1c28d87270cfe 0x1a7609787850ef2 0xa842aa80af07d5 0x27d4257848f0aee) (w 0x24bc18f877308be 0x23c3c086cd12be 0x15de09787270b6a 0x244425788790329)) (q (w 0x146c3c0894f13ea 0x253e1ea87850ef2 0x6542a084af10f1 0x27cc36a891109ca) (w 0x146c3bd85af088e 0x15dc4a7845e8dab 0x23c34e878707aa 0x1e142d7867f0682))))) (q (q (q (q (w 0x15522bbc5b5025e 0x8c43b6469d8af6 0x1b8417082e30656 0x4c438283cd05f2) (w 0x1a8c3308339145e 0x11841c389ed0d22 0x1de439386cd125e 0x1d143bf877b12be)) (q (w 0x1e142d7867f0682 0x4c609789590f0e 0x1a460b285f50d1d 0x21741f183490da5) (w 0x21e447884610d96 0x25642da85af0f02 0x10a43c283870ef6 0x23c09887790e4e))) (q (q (w 0x15dc097867f0682 0xbd41f5869c8263 0x10a4158832904a6 0x1b34497831f0ee6) (w 0x2449e42538e4e 0x8cc34ec00d001e 0xca419582c10576 0xf8c2aa48f18f02)) (q (w 0x10ec4a7c241127b 0x1dd42bd80ff05aa 0x23c417482f9060e 0x21e40ca88ab1222) (w 0xe1c28d85af0852 0x94c3bc86d50e0a 0xf541a085b50aee 0x23c09887270cfe)))) (q (q (q (w 0x1db2098c12f0f0a 0x173c17182e10a0e 0x26541de4253889a 0x2dc36ac0750aef) (w 0x1d41e6857691e3 0x24bc50d82528aef 0xf5c33242538d9a 0x6d445946658786)) (q (w 0xb5416b83ef04c6 0x10e421d81990952 0x2dc42b85910eea 0x173c2ad82e905f6) (w 0x1ddc3bf87810d8e 0x1c9c22683970e8a 0x2444455878b070e 0x21e430086b9032a))) (q (q (w 0x19fc098878d04a6 0x1e143bc851b0b5e 0x30c3b94199825e 0xd244e784c900b6) (w 0x133c230885d13ce 0x1e0420c819909ca 0xe1c393877b011e 0x94c43c81950d3e)) (q (w 0x16bc33f81310f1a 0x4bc3c287790a36 0x27a42a041998f0e 0x10640cc85030d8e) (w 0x1e2c226878108be 0x227c33286010d72 0x94c2d7887910ce 0x146c1c381310f1a)))))) (q (q (q (q (q (w 0x1de4393812f0f0a 0xeb44da41998cfe 0x19fc22681990a02 0xe72098c1310f1a) (w 0x1e143c3895909ce 0x94e25789f48333 0x233a131c2fb0b9d 0x66c14d439d89ce)) (q (w 0x4c6098877c87df 0x17943c389df0f15 0xff4224878d0bce 0x19fe20f89de8ccb) (w 0x179c2f287870f16 0x1b8409f88f08d9b 0x128422f83c307be 0x1e143bc8727070e))) (q (q (w 0xc3c38285d70baa 0x19942e6812f12f6 0xd1c366878d1292 0x1df404781310f02) (w 0x1794129878a8ccb 0x22dc50e878d0f0e 0x23c09787810762 0x4be098866511d2)) (q (w 0x150418684b30d39 0x1e1c2b585030b9e 0x17942f487670f1a 0x1994474808f0f02) (w 0x26d2129c12f0262 0x4bc098866511d2 0x4da097c2530f16 0xcaa098c86711c2)))) (q (q (q (w 0x1b5c21a425385d2 0x1b3627285b88ccb 0x1a723b3c4e511a9 0x233e3c082bd0586) (w 0xf02474c21513f9 0x217c1dd48f19136 0x15124a4c5150a5e 0x101c091495989f6)) (q (w 0x2dc07985cd0e0a 0x13944cd40b781de 0x257e17d85cf0656 0x138c4cac1eb0a1d) (w 0x1724272852e9337 0x274e013814c936b 0xd4c4efc34b110d 0x284448c885893d3))) (q (q (w 0x22ca4fac3df0dc2 0x8fa278c4f109de 0x281e196832903da 0x283e11982f70655) (w 0x1e22508c8610a5d 0x111c21b4a19825e 0x2d44374a1b81e6 0x287613d85ce90df)) (q (w 0xca2512c27b07e1 0x28942e74a278562 0x1e0434e4a258b92 0x2782518c56b0d3b) (w 0x25ca4f0c51b070e 0x11541a3407f80fe 0xf8c21a445388a6 0x13741bf84349467))))) (q (q (q (q (w 0x28d600b846707c6 0x272e51283fd1395 0x235251bc23d0655 0xdcc2a14a398676) (w 0x28e451a4a3b8a8a 0x8f42a34a3588ce 0x28fe23386ca947b 0xd4c20a80150781)) (q (w 0x290e23384dc9483 0x16442cb82670ac1 0x15862b5855284cf 0x17d22cbc17f053d) (w 0xefc1dd8041002a 0x105405083e90cde 0x1041c840a18822 0x5a1c8c3bf0776))) (q (q (w 0x5e3c08a3f067a 0xf40f5833b0a1d 0xf62338a4309c6 0x291624d836d0929) (w 0xb8a523c1590315 0x2752524c5550b8a 0x15ea4eac57b0af2 0x1ec4b94a4b84f6)) (q (w 0x290c1d388d4949b 0x9b412e4a4f88ce 0xdc41bb889294a3 0x294e08382e486e3) (w 0x14a42c94a5583a2 0x1e0c1a880668a53 0x154c13b829c80cf 0x2bc05a800f0316)))) (q (q (q (w 0x151c0cd802f09f6 0x291442888d507d6 0x1e0423380170962 0x19b252bc33d0676) (w 0x10dc1c083890c2a 0x117c21e86158872 0x6544318911084e 0x295c3c1851f0c3a)) (q (w 0x1d143bf872701fe 0xd743ba88790ef6 0xcf43c089bd0efa 0x1b2a52cc789025e) (w 0xd9c21d8a5b87c6 0x199c39384b101fe 0x146c1c381951222 0x1e044de8a590f0a))) (q (q (w 0xcf419d877510f2 0x29663be8789025e 0xf400b837f1465 0x76c0c985f69467) (w 0x139428786950a62 0x118c245868f11aa 0x19c1a8849f08c2 0x1dfc2658a330f06)) (q (w 0x1dec3c6878b0e8a 0x1e24097833b0eea 0x244445a89a10efa 0x178c357819511be) (w 0x21e452c87870a2a 0x139c16784388d2b 0x1a543c28199070e 0x24443be87750f1a))))))) (q (q (q (q (q (q (w 0x1e1c28a81950d3e 0xfaa0ccc87914b2 0x5c167c3950016 0x132c2318067007a) (w 0xcf419d877b0f16 0x10fc293868d14b2 0x66422187770efe 0x4bc1ae877d0f1a)) (q (w 0x118452d40178f12 0xe1c4f6843b0333 0x5c393878501fe 0x14540ca89110d3e) (w 0xcf43be8a590f0e 0x1e043ba8789025e 0x221a00bc8790f1a 0x109c097469581a2))) (q (q (w 0x9544ea855494b3 0x16c208877307c6 0x1a524eac8790ef6 0x10dc20b843501f2) (w 0x162c36685408d2b 0x1b2c2308487093a 0x275420d869507c6 0x237c213845f087a)) (q (w 0x65446189a11222 0x1e0c28f8351116a 0x1e2c3a2877f0f02 0x5c43c877b0f1a) (w 0x4bc1ec835d067a 0x1a563be87270f12 0x1a542588a570ccd 0x1e24097833b07b2)))) (q (q (q (w 0x1b3642887828d2b 0xe1c4f0819913d9 0x66628a81950d3e 0xe1c1a886cd0f09) (w 0x1b8403a83bd077e 0xf0c1ed837306d2 0x1e24213845f0d9b 0x1454433889f0ef6)) (q (w 0x286443c86950f0e 0x14c24eac77d0e4e 0x19c24f84610ece 0x6643c28a330f06) (w 0x26ec1958789042a 0x1e2c3c089d5087a 0x244400b877b0f1a 0x14542f186af032a))) (q (q (w 0x1df443c86950f0e 0x5e50c833d0676 0x5c033c5ab0ef9 0x47407640178f1a) (w 0xb9208ec32901d6 0x1a5617b8199838e 0x1d9e19d84b10ccd 0x172a4eac2550535)) (q (w 0x1ab427f884f1356 0xa8c0d18537047e 0x26ec1958329042a 0x1e1425888929357) (w 0x28ce28f851b0f06 0x1e0c1a984611085 0x28d444384dd093a 0xf9c1bf84f71126))))) (q (q (q (q (w 0x10dc21c878507ca 0x114438280f313e6 0xd743a2877f087a 0x28cc3be87270ef6) (w 0x117a51ac12f07b2 0x26844888a35084e 0x21e43c588b5032a 0x1e2409783d91466)) (q (w 0x28c42e54a35802e 0x117c25e89bb141e 0x1e141b884f71126 0x28d42d985af0eea) (w 0xcf419d801707b2 0xdc63be8789025e 0x1e22366c6cd025d 0x3cc30a4a3194b2))) (q (q (w 0x117c21e84510e0a 0x226c47086cd1462 0x6542f188671222 0xd7400b87450efe) (w 0x21e43bd8789025e 0x1e1c28a877d0e4e 0x1aac4af461586e2 0x14541e186cd121e)) (q (w 0x9641f5474588be 0x119c2e085510aa6 0x294063490f949e 0xcb2052c0eb01da) (w 0x257e26181ab034e 0xfac07281811491 0x14003802d0212 0xcf401b837d06b6)))) (q (q (q (w 0x1b841e689aa86b7 0x257c1ad87870a2a 0x116c4878783093e 0x1e1452c874508a2) (w 0x18542d985af0eea 0x1c9c3be83710f0e 0x5c3c5877b10f2 0x1e24097833d0676)) (q (w 0xdc6181869c802f 0x1e1a30ac9190779 0xcb23a2c5151466 0xec44ca4879847a) (w 0x23aa487c4dd09c6 0x62a1c8c3910cb2 0x246624a8493005e 0x257e249836b13cd))) (q (q (w 0x1fa4cac2c50659 0xeac420407f80f6 0x13e42a043fd87fa 0x26ae0d1869c9083) (w 0x173a518c2c50b49 0x1732519c4ff0606 0x2c412e4a3585fe 0x221a524c2e105ca)) (q (w 0x9241714a5781f2 0x9ec2344a5985fa 0x297619e8a1894b7 0x248628f85151241) (w 0x13fc50c84bf0d39 0x297e4de88929433 0x2462420c9bd1081 0x7d42e64a618c9e)))))) (q (q (q (q (q (w 0x299612a82e294c7 0x299e2b3824f0aa9 0x26aa534c85b090d 0x26ae2a0854709f6) (w 0xdc2535c5050b95 0x161436f437184e6 0x121c23087248dbf 0x22d44d0877b06a2)) (q (w 0x127428a8a5d0dbe 0x10942d184b50f06 0x1b7e00b8789025e 0x139c23088d50f09) (w 0x26842dc848709ca 0xd4430088b50d86 0x1e3419d877b0b06 0x12d43c1849d0a2a))) (q (q (w 0x156c00b8789025e 0xbdc19346df8dbe 0x1e3403386de94db 0xe5426d839280cf) (w 0x119c01e835711aa 0x1dec2c1878310a2 0x1e2409785250676 0x10940338a30807b)) (q (w 0x19e00b8789025e 0x16942b389ab0ccd 0xe4e4de84b90b3e 0x29743c080670f0e) (w 0x1e2409784250676 0xdcc22f4067802e 0x5c3c4812f084a 0x1c9c366845e8ccf)))) (q (q (q (w 0xf4433889f0ef6 0x1df42d585150cce 0x1094033843d0f1a 0xf600b8789025e) (w 0x178c267858302c9 0x1b34330889b0d3e 0xe1c3bd872708be 0x145401e878509ce)) (q (w 0x16ac21e8017084a 0x1dfc21f85270d1a 0x1e24097835d0eee 0x19c3c6877d0886) (w 0x29743c08392807b 0x19e09784250676 0x1e24033803d0f0d 0x9ac170403d802e))) (q (q (w 0xdc42e58a1909b2 0x268445a85b30eea 0x1c942308367090e 0x1dec3be83510b06) (w 0x12744eb85a314ba 0x167c25a87831242 0x4bc212803d0ac6 0x74a00bc0170f12)) (q (w 0x15cc2d1403d83d6 0xcf42b789a680cf 0x23ac32c838e86e3 0xe4e27f85ca871f) (w 0x8d627d82350a89 0xea2b7c0ad05c5 0x6c1aa4573834a 0x28921aac4130822))))) (q (q (q (q (w 0x1a7232cc34709fa 0x1222330c30d0612 0x4ea253c4a702d6 0xb14194466781a6) (w 0x1b7e2ad87248d9b 0x1dd643383390871 0x96a3bfc0d313e1 0x9ec194478384da)) (q (w 0xcaa490c57b0af2 0x8cc2a289ab83ea 0x289625989ea9433 0x4f252ec25905cd) (w 0x29be07f843913ba 0x167a4d2c3a71349 0xddc42e4a71896a 0xb1c2d24a738926))) (q (q (w 0x156c4da4a75896e 0x29de44182e2936b 0x244e21a8913082d 0x1de2454c8a905ad) (w 0x22dc32c4017802e 0x173c4f586608cb3 0x12e4047878893d7 0x1732047c787095e)) (q (w 0x15ac2e54a798ad6 0x29f62ff82d694f7 0xcb419581ab0cc1 0x4bc4e5853b14ff) (w 0x9dc194412f86ee 0x198434e89cb8b9a 0x22ec09785470472 0x17942f4878d0f0e)))) (q (q (q (w 0x116422e84290f16 0x69c330412f802e 0x22ec467832d0652 0x2a0600b85e70f1a) (w 0x2a042d288bb119d 0x5c2f3878d025e 0x2a0e0f885ca9503 0xcac194859b119e)) (q (w 0x22dc51884bf0cc2 0x1e042f3878d1502 0x23c25fc12f002e 0x8cc4d58542811f) (w 0x233e2d288cf1503 0x168c194840314b5 0x4bc04788ce950b 0x29fa047c4bf0f0e))) (q (q (w 0x172a25fc45f0a7e 0x8cc29d869d04ee 0x12f4330832b0652 0x4bc3c084bf116e) (w 0x17a43c385e50f1a 0x12fe00b808f0f16 0x27d4187813f0e09 0x14f405b86e10656)) (q (w 0x1e0422f89bd07be 0xe1c393812f0baa 0x12fc4f584230f0a 0x17a43c385e50f1a) (w 0x23c3c587790efa 0x239c4f940b7802e 0x1e1437080f3027e 0x11444498a3d0e0a)))))))) (q (q (q (q (q (q (q (w 0x12fc05b843d08b6 0x1e1c3bc87270efa 0x1e2c2f285e90f1a 0x11a200bc017011e) (w 0x1574278408f87fe 0x3d421b40b78abe 0x108e233885c825f 0x11a601580af0299)) (q (w 0xb9a25fc5af0f3d 0x119c2714661839a 0x1c1617785be8dc3 0x1df625484ab09e1) (w 0x26723c0c511133d 0x16cc51647858b52 0x3e407e85f28f17 0x113c22583468f1b))) (q (q (w 0xb9413682e6919f 0x3c00688d291cf 0x8b42a2499d8f36 0x2676004899c933f) (w 0x27ae1ff83f50aa1 0xb924f9c0870421 0x14f410749f5839a 0x27aa516c1cd120a)) (q (w 0x8941074a7f88ce 0xfd61fa83ea950f 0x84a544c26d0b99 0x1252324c2110c92) (w 0x11744cf4a8b82f6 0x14543d085230ee6 0x13e4250499f8f26 0x14543cf87a1133e)))) (q (q (q (w 0x267e3cd87930a36 0x138c26f83a90729 0x26763cd899c951b 0x8dc547c2c10659) (w 0x2a4e15d83289523 0x8c44f14a95860e 0x2a5e12c82e293c7 0x267254cc3070651)) (q (w 0x63a54dc30b060e 0x119c4cd4a9d8342 0x159c2a9499b9486 0x5ec1064a9f849e) (w 0xbdc17a899c9543 0xb9405882e09547 0xaec160899c954b 0x2aa60798138954f))) (q (q (w 0xf141dd839b0a5d 0x21243558697113e 0x2ab617786fe9557 0xbbc35f89830f09) (w 0x260e0b382048d7f 0x2abe0ac82251295 0x18a2319c6330409 0x542314c7810372)) (q (w 0x9c412d4151815a 0xa7a3c0c5590aa2 0x5341094ab1830a 0x6840c54ab3829e) (w 0xca255ac4930936 0xf426e4ab78346 0x1394270403d89c6 0x2aee4aa881a9573))))) (q (q (q (q (w 0x802313c6270be1 0x7d42874abd91b2 0x9c014849a957f 0x2ae60d88ab89583) (w 0x151a561c4af0929 0xb4a562c3c3093a 0xc5e18b824305d6 0xcb2563c5070b9d)) (q (w 0x12e42a04ac98336 0x27ac2b187249597 0x13fc18185ca959b 0x18d413584790ebe) (w 0x2b342d189d70b3e 0x158c2a98551016a 0x137c1d484e2959b 0x1dc04186da8753))) (q (q (w 0x1cbc03986e8959f 0xf3429b4ad1959e 0xc8418e872895a7 0x34c2c3841295ab) (w 0x1cbc078870c95af 0x3c438d4ad98f56 0x137a56dc7b90e7a 0x161c3f34add89f6)) (q (w 0x15c1ca4adf8f2e 0x137c0fa84e305ca 0x9ac3af81c70752 0x2d42d1863513ae) (w 0x10a42cf84790aa6 0xd6455a46358aa2 0x2212570c395000a 0xd441e0488581a6)))) (q (q (q (w 0xb92571c7df1046 0x2afe1d484df157e 0x1a1a572c22b0df1 0x1a1e40b800d0012) (w 0x2b9e11382210011 0x2ba610681e703ad 0xc6c35888db154d 0x3a575c2b1063e)) (q (w 0x243a74aed8e6e 0x8323a7c7b3001a 0x34004814f029a 0xc7434e873715df) (w 0xac44ce831f15da 0x192a576c2bb0582 0x1ca2578c00d0012 0xc7436748a5914a))) (q (q (w 0x1ac418c87728d9f 0x2292358c2b10d9e 0xac417b86b115d6 0x274a358caed0656) (w 0x1b3e107820d009e 0x274e18f831b0f1d 0x192a3a7c00f0e9d 0x1cdc573800d001e)) (q (w 0xac4110899d063e 0x1ac635882c10576 0x1ac4048cad50121 0x274c45246b18562) (w 0x2bae55286ce95ab 0xb92576c00f15dd 0x2bb40df8aeb95d6 0x1cdc5784aef8e6e)))))) (q (q (q (q (q (w 0xfc2578c737001e 0xa82579c5cb0806 0x15e257ac18301ae 0x25b257bc5531282) (w 0x25b62a18547075a 0x2be617381e705c5 0x126a57dca4506b1 0x119c24a4afd88ce)) (q (w 0x2c0613982e095ff 0x2c0e0d1819d0419 0xc0c27f8af31465 0x2c161818a4895e7) (w 0xfc2583c3f707d5 0x298c2e446398c72 0x84c0e1864894c7 0x2c2627f84de8c93))) (q (q (w 0x9ac5804b0b8386 0x15d631c85749603 0x150a31cc9bd0a8d 0xe1c1dd4b0d89ee) (w 0x2c461c383bc961f 0x22341c8f10d05 0xf02478c2bd0586 0x19962f085db0cca)) (q (w 0x2c4e3ca831d0ef5 0x10e258ac5630b95 0x1a0e2f085db0d06 0x19b258bc2f50651) (w 0x142a58cc3890702 0x172c0e68b1b8762 0x9dc5808b1d8b9a 0xca4472832c963f)))) (q (q (q (w 0x1ac419648e58d62 0x88458b8af09643 0x2443588b21044e 0x2c8c18f88e49647) (w 0x239604881f90592 0x842591c1a501c5 0xc7c4ce4b25833a 0x7345464b2795e2)) (q (w 0xbd458083289653 0x2cb60e684e29657 0x2bb249ec55b1279 0x2cbe17b82f51606) (w 0x2cc619d833d08ad 0x1552599c2c30659 0x1cea54bca970166 0x2c6c2e64b3589ce))) (q (q (w 0xbec1954b1b8b96 0xbd458f8328966f 0x2ce60bc89f2963f 0x2cee04380850c95) (w 0x2cf61eb83db068d 0x96012802b0421 0x54259fc57d0c01 0x9614f829b004a)) (q (w 0x7c40ac815f15dd 0x70c56e415183ea 0x168c1bb8a2895df 0x145c29b4a298b42) (w 0x2d0e2d587329683 0x1cdc45b8b458e86 0x84402881d6968f 0x6740ac8b031693))))) (q (q (q (q (w 0x127c2984b4b8346 0x2d3e01b80e4969b 0x1d9a5a8c2fb064d 0xcba5a9c33d137a) (w 0x2622197c19d0336 0x28d24c4c4f7143a 0x16c439f872b0ad6 0x2d0c3a189890e76)) (q (w 0x2d0e45b85ce943b 0x2d0a5aac4af0a85 0x141439b83d9061a 0x4be2d9812e96af) (w 0x15c62b882ff0b95 0x2d66580876d12dd 0x1cca5adc2b70b49 0xe1c21c4b5d870e))) (q (q (w 0x179c2738a1096bf 0x2d861bb84c89423 0x21425b1c1b909a1 0x2bc25b2c37706d6) (w 0x12dc24a4b678c9e 0x7d409386fe96d3 0x139428789d103ee 0x8425b5c7430b56)) (q (w 0x2bea5b6c495034e 0x119c57881d302f6 0xdb41ac4b6f80b2 0x2dbc0ac81c31232) (w 0x119c003825104ae 0x15140f68af096df 0xa7a5b8c4b30b9e 0x96c5b884c90356)))) (q (q (q (w 0x152436587250ad6 0x293c1ca8341074a 0xb401784db0e6e 0x2dbc325835713ce) (w 0x2ab25b7c46700b2 0x98c3654aad824e 0x293c1ca83410a92 0x136c233873716de)) (q (w 0x1c1f5454980b2 0x28e45b8c35916df 0x136c2a485591282 0x2284102454988ce) (w 0x15c172825a9473 0x2bc40bf83950016 0x1b2c13884ff0b86 0x291416785510ab2))) (q (q (w 0xea426f8737067a 0xea444a84670a92 0x1b2a2a4c4670a92 0x119c1a38b7109fa) (w 0x9ac13780e896e7 0x138c52181eb02fa 0x119c4a08a7f0682 0x6ac1fd80e882fb)) (q (w 0x13dc2b484c90aa2 0xb45b98a7f02fa 0x1cdc4f383590046 0x5f62a48a4308ce) (w 0x8045688215012d 0x151c39e4b73840e 0x1b6c56783bf079a 0x178a567c523012e))))))) (q (q (q (q (q (w 0x15ac3a185e50b5a 0x2bc448c824b0aa6 0x22fc44f8acf0336 0x1cac2918b730c62) (w 0x7440258727125e 0x1cbc1a48985039e 0x6c452181eb0e82 0xdb41b4854909c6)) (q (w 0x29140b388f506de 0x3a25bac46702fa 0x15645bbc4690152 0x6740bd803d04b2) (w 0x290c0f5856b15e2 0x2dda5bcc46709c6 0x1c945bc86cb0af2 0xdbc5228b750c96))) (q (q (w 0x5f419e836b06ae 0x5f623387370a92 0x290c27181eb16cd 0x119c19d836b059e) (w 0x2dc40be85670aca 0x74a2a4c17d0aca 0x1254017817b0caa 0x5f42338af1096e)) (q (w 0xbc12b864a96eb 0x96a5bbc4951232 0x1c0168b79853e 0x2ddc248859b06b2) (w 0x2dd40ac81c70386 0x159439b83470752 0x119c2ac817d0ace 0x16ec21e8aac96eb)))) (q (q (q (w 0x7dc0fa86c30b72 0x137c2f3860109ca 0x2bbc0e1873d11f6 0x16b4233815916ee) (w 0x1ca4452858716ce 0x95c05880a70e56 0xd5c398864b1106 0x15645ba836b096a)) (q (w 0x119c2ad85670a92 0x18d22a4c74302fa 0x119c2ddc5530496 0xf404a8b70955b) (w 0x25623385510c92 0x2bc404a82550c69 0xbc4f384b7155a 0x2d432583571582))) (q (q (w 0x119c2a485510aa6 0x2244486409582fa 0x92c3388af109fe 0x119c2b18acd0aa6) (w 0x167c25a835886af 0x2c002855107ea 0x119c0be8357012a 0x291414c85a48a93)) (q (w 0x15941a3836b096a 0x2bc40e483a90a92 0x25439b824b0ce2 0x1526233817d06ae) (w 0x193c530815115e1 0xea41a3836b096a 0x159c12d865509be 0x1423387370aca))))) (w 0x5f41ab80950016 0x119c2a486350a92 0x36b82fa 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(11,11677450286),(18,6789226074625692450954),(30,8670987639222433071242),(45,316949526353235657380768178207),(51,1121515068766748853),(63,16617053865335653605904364094353457167),(71,1135041812513890484),(72,12215238719),(73,2596450522304369823761299306692634),(74,76171292811814380229443614),(80,31243321883027760387928165185027878913998720614434),(82,7969948304130679472264),(91,20771641895413477735266988153133924386),(97,12282306695),(133,12483526811),(134,86744781268205005653196822),(142,121510531891336),(149,100617260703910),(151,12765561280206010277917),(152,2596450522304369688620871469711382),(166,91819019944070),(167,94018043199622),(168,1067455927769473054),(169,124804368777350),(170,14905419600110310195234),(171,99515601338502),(178,23757373539),(185,12550865053),(186,10847144912192706764806),(190,9150679564477508673566),(192,116560246309013),(197,819750800968704134),(198,69822329082286605218234503),(199,1035927981128999046),(202,15348267597156779409470),(204,1058449279075852442),(212,3514711),(222,10994736881380184383498),(224,69823878608786598065922194),(233,837765199746654346),(234,1053937981860438154),(235,1053944578930204810),(236,1053944579064422538),(282,1085496716772614289),(291,30225137972940911122120722),(297,1441853),(301,837769598330101906),(302,1089971177462849682),(303,1089973376486105234),(305,139104060407995),(307,7627107077052457967527538069274708),(329,767558490878627124790486777887),(359,116562394185931),(395,94905289075238411425980458),(407,12617851047),(412,3514715),(426,6937391257021560563716393039151176),(427,9335174031210683621406),(429,344406135330450239110954833149961732063377),(435,15705358563),(437,8966176092742223290398),(440,76473745650164372365574357),(444,977373487780929670),(455,2150183031385254387290908018622474),(456,3724374190010358685525486784792619268230922306),(457,1139544861915447469),(462,21270183535852147492034940453547130928),(465,129661279064764051601571852),(468,129207784546474),(500,1522266157712302098),(503,828762948696940713),(504,1117027414004367540),(506,14564352146),(510,125359158403281),(529,614091710584585833374241325254),(553,1139536064882999453),(561,23757406307),(562,16242262243),(564,116009685147786),(565,16242229475),(566,136355079839911),(592,15302598860),(594,2596457951153826611659595391402046),(595,886401642488302673346198691881),(598,13282196226605859799080),(607,1053942376617959478),(608,1117024664621465800),(609,1117024664621465768),(610,1080992019110232232),(611,74962293209726508034818248),(612,1117024664621220008),(619,15052993570294320398402),(632,20771479616325677961960456857401491490),(633,2515288693821595292415957181939756),(634,13429788193594314162220),(640,1139547611231781084),(644,1135039063399416012),(645,1080994218401956012),(646,9298226494919463903404),(647,1135039063399170220),(659,14942313105852063088706),(660,7626502960197445134178155145658417),(688,1139544311555596466),(695,846779544618852499),(696,1139547610761617589),(697,900817241917956230),(698,9150688575525389566132),(699,2292184655900296876319123580338193),(700,1135043461982617785),(701,1135043461982617780),(715,1040432681274646678),(723,1876088),(733,9187577560622870315189),(753,15643415502336132235326),(757,14351864145614343323654),(758,132506722107567),(759,14647012050793696149510),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15089887040847405711394),(764,127246046980276953306030118),(765,19608344260406571403115386503294140438),(766,86744486120295427716988942),(767,3547451),(768,15237587132714522099774),(772,3350811),(773,3514653),(777,124524082349806706056069180),(778,10588926538254060699662),(780,3350817),(781,14499591230488700059682),(782,15938563407515485061182),(783,3187043),(784,1139547611231617208),(786,12618253054838158581830),(787,11031603344631304355874),(788,174245343343139296966760895555639070547982),(791,11179303436498420744254),(793,21269940117222110271070761202089246734),(794,9187577560622870315190),(796,1085495068847669424),(797,129207784136843),(799,3547447),(800,3383611),(801,2744635),(805,80273610948638),(806,2596450522304369688634067220054038),(807,1121523315976634537),(808,247613398288011824690650169360),(809,2596450522304369688636266511745050),(811,3187015),(812,76473708765686172980248776),(813,262466865186225991416331452422),(814,1035908187906162790),(815,777463220266303735857462722591),(816,1058448728716075162),(818,227808473316528056540720521230),(819,86441406115168227067944974),(822,2028466291749516060052333485178886),(826,1067481768574460076),(828,1044962122311205063),(830,3383643),(831,1121529914053157077),(833,227808473205825071900833038350),(834,100949254004974105169363023),(835,1089970077414260882),(836,1080944184179867760),(837,702641815480746012),(840,30831261152755906758393862),(841,13872496542763753201752),(842,129205167038618),(846,810743601982406702),(847,3416427),(848,12802616914984861286462),(850,1058448728514674830),(852,1116972981198831736),(855,3481969),(856,1515583),(859,1053922586415644778),(861,3088753),(862,139100771786924),(863,2596457948433337581042625440620570),(864,122408203798455938494070850),(866,10551929453568162258970),(867,1139544861982884040),(869,76171477315282266889027794),(870,2039996),(871,792729753094414482),(872,102816753746044),(873,1427413770109361527243751217473391537794039839),(874,2231263150686984742230787879026705),(875,2842959),(879,133605831114869),(880,1094503917571096746),(897,777464128104497185438401183773),(898,940873120095352194018654511133),(914,134156727894228),(930,76472232841479148536455214),(931,1121528814205984976),(933,102266796662930),(935,8412553066109837049914),(937,80273610948686),(939,98967590600790),(941,80273610948698),(943,8412526043962317013138),(945,1085489020191482032),(947,9298244509318174605513),(949,1121531013027561648),(950,1053937981860438171),(952,1135006073687965820),(954,2596450522304369823761298769821722),(958,20771641885508748347590385332159676450),(959,86441553801713007995387935),(960,8966135548799832473746),(961,851282596369686674),(962,114852675792884724251983932),(965,12765561280205473407007),(966,122407096840658888262115334),(1055,15435964527),(1056,8892389116999087325389),(1057,108203325463028289376108614),(1058,131956831797359),(1059,747749031476021552104815714321),(1060,3383655),(1061,93998041037982652673867790),(1062,2941231),(1063,3449209),(1064,1094503917638443206),(1065,8523422686684984516783),(1066,8486339999518284832795),(1067,2596450523211359444474287360557112),(1068,86441110967250403264249873),(1069,3481959),(1070,74962256293719262832951494),(1071,3023183),(1072,13614273654228081557566),(1073,3547423),(1074,747749032988717620942231429162),(1075,15790989454925808648254),(1076,10589007626139715092542),(1077,2482463),(1078,1058439924568932382),(1079,1035943925054292115),(1080,15704998011),(1081,15436030071),(1082,16644882551),(1083,86441553689123015767613454),(1084,16174743697),(1085,16644489335),(1086,126456051998839),(1087,747749033136291575730931097614),(1088,747772005198944158732723142670),(1089,1094477525801844870),(1090,292180145474209424785656766478),(1091,2028466290842674116885172300431366),(1092,1062978716085379211),(1093,8707921645472109117579),(1094,11179006149439151882254),(1095,5030631862442428602321373407526942),(1097,1139543212648366288),(1098,112163810771143),(1099,16174743727),(1100,80273610948694),(1101,3481935),(1102,16174743721),(1103,3514703),(1104,2744623),(1105,3449143),(1106,102266795712542),(1107,138550948356154),(1108,104878816136379232241926170),(1109,3416379),(1110,2580767),(1111,3121499),(1112,1135009373028253852),(1113,2028448957264014187371642338213922),(1114,15495841549746455822398),(1115,139103523545288),(1116,292180448849430017756132270106),(1117,16980345005),(1118,1040432131049119914),(1119,3481903),(1120,16980418780),(1121,3449175),(1122,2810143),(1123,2596450522304369688635716151885850),(1124,3383639),(1125,138555109113975),(1126,13392912725343566938174),(1127,125359158263965),(1128,12214788126),(1129,819735405792378934),(1130,129758144512204),(1131,2596450522304369688629668636573710),(1132,3547439),(1133,12617900205),(1134,16979976365),(1135,3416445),(1136,3514655),(1137,12802319627925592424462),(1138,12550848575),(1139,102816485294234),(1140,466993),(1141,14315123807345938333762),(1142,86441553801710807428620317),(1143,16980418748),(1144,1121521663957368967),(1145,136351925067834),(1146,16643973150),(1147,14564114551),(1148,136351656632350),(1149,16107036702),(1150,102816686686381),(1151,133606032556210),(1152,139100771729562),(1153,103366643826827),(1154,1062978718233223343),(1155,93998483759847569669636138),(1156,93998483759847569669636122),(1157,1139547611231699122),(1158,1094504467595583658),(1159,9298240006267967611082),(1160,3416411),(1161,2474746153303426691882579531448342),(1162,138547123134494),(1163,1135004421198839854),(1164,8560329705972183711912),(1165,2231263150686837168278198202613777),(1166,1121524407836917846),(1167,1085494517078286505),(1168,138555110105300),(1169,2039991),(1170,16174776493),(1171,16980517037),(1172,16644874359),(1173,131957099716638),(1174,102266258841646),(1175,12483674175),(1176,1044962120432017583),(1177,1040432130981970062),(1178,15435948062),(1179,15704383518),(1180,886401642488316187993707167782),(1181,133605831188693),(1182,133602609111123),(1183,15435948118),(1184,133605831123122),(1185,16309330130),(1186,842269899086741643),(1187,272361317486784133336708333582),(1188,316946806196426601916638249030),(1189,74962293209726508034556072),(1190,100617059377294),(1191,134156726722611),(1192,2596450522304369688620871469678606),(1193,102816619602090),(1194,16711983288),(1195,132505715417264),(1196,1085496716772638893),(1197,129206173802669),(1198,1135039063399211180),(1199,127558852821209),(1200,21269940117223320082334091369322430478),(1201,76171219020309195453202601),(1202,1035927975893524519),(1203,911162559004888583535338512464),(1204,9298010295746184970396),(1205,124524082331790107717861432),(1206,9298244509318241452204),(1207,102816753819802),(1208,750227330918927611300604690479),(1209,2028448957264014187361744988487686),(1210,2028404384168011861222355525255174),(1211,113647623803040771750133816),(1212,114856992344515369245704252),(1213,76473561182725833756418252),(1214,2580783),(1215,9150422825756194070571),(1216,886400735498758529246915125295),(1217,91280061088855168773382158),(1218,129207784038539),(1219,1139543212648317098),(1220,1139543212648267957),(1221,97318524026910),(1222,3481963),(1223,20272958268203758727243901650770149402),(1224,103915594293390),(1225,896305464738883709021490470959),(1226,2039984),(1227,1085497268072218825),(1228,139104597278907),(1229,76171292834334579537576138),(1230,819754099772031030),(1231,119309226336310),(1232,3449191),(1233,136904500256972),(1234,1026942225236975816),(1235,75264635363109006095352008),(1236,1121515066820534441),(1237,15906242733),(1238,128452869835063674763034666),(1239,138554573168849),(1240,1482928),(1241,139104530301141),(1242,7464553198299336090702447876309072),(1243,16616688732438838669006218255830958086),(1244,67962582269071984779177599206112215050),(1245,995412079573180603),(1246,132506453704913),(1247,1094477526070509718),(1248,136905573728361),(1249,1094477526070542490),(1250,102815948423322),(1251,1507501),(1252,139104060407869),(1253,139102986404021),(1254,85767678812187),(1255,14564253830),(1256,316950433490412300313517580317),(1257,102266795712543),(1258,1094477526137757862),(1259,136905573990569),(1260,96218677125262),(1261,1094498968359362743),(1262,2842911),(1263,16617195862012337906097615151594356742),(1264,2596450522304259143296857049522238),(1265,11611119761),(1266,127007620407462),(1267,127558852821192),(1268,2028466291749552967052931537059858),(1269,133605831155925),(1270,13356005721448725102666),(1271,1121528813870252208),(1272,10551947470165694996502),(1273,792729752825897095),(1274,1058449279075868826),(1275,134702725243050),(1276,10551803340134145040406),(1277,1099011914909311159),(1278,1441849),(1279,15637807273),(1280,16174776489),(1281,1540153),(1282,12349415569),(1283,1080965077316993168),(1284,16980050077),(1285,12282364073),(1286,16174735529),(1287,16174768301),(1288,2535603293493525574027490672377918),(1289,8486331036855090659496),(1290,14765654105),(1291,101167352135815),(1292,16174940333),(1293,104576695632173038821433373),(1294,1085488468623056926),(1295,108203325476542386793103430),(1296,14765719633),(1297,1121530463808970968),(1298,132506990731433),(1299,1540279),(1300,75264635363109006095089831),(1301,114856992344515369245573180),(1302,72846451542859436610936974),(1303,104576695564619044209549341),(1304,16712007896),(1305,1139539913106481325),(1306,1139544860908806325),(1307,16174776465),(1308,101251595955670977813463054),(1309,132506990485680),(1310,132506722107537),(1311,623996742166823858302160109778),(1312,6937411064062484277705970576605191),(1313,1094504467595583690),(1314,127008761258150),(1315,819750801304248454),(1316,8929070911221921120426),(1317,1135043461982617789),(1318,136126905264829674339568550660943521112070),(1319,1094504467595583709),(1320,1089975025887764626),(1321,846779545692643467),(1322,1058449279075721355),(1323,16617195854583186365523331486006337542),(1324,842273747780214938),(1325,1135041812513849533),(1326,1094477525197996179),(1327,9335137998015416795348),(1328,75264192600716640590938286),(1329,139104597278893),(1330,1094478076094898330),(1331,1121529911972421813),(1332,128452722261108885795127366),(1333,1139544862318100653),(1334,102816686669997),(1335,2474681780118525095303483404501006),(1336,1121530463137759433),(1337,74962256293719262833090758),(1338,136904701575337),(1339,8965964399367460831366),(1340,1139544311153000629),(1341,1139544312226742453),(1342,130870721258093759498108954),(1343,1094503917571219669),(1344,16175136941),(1345,1139544858761240749),(1346,9298280542512569057464),(1347,1085463729074946190),(1348,1139544860908757171),(1349,1044962122311000233),(1350,129207784259722),(1351,1441961),(1352,1384593),(1353,1540277),(1354,1482909),(1355,9003105586046356045971),(1356,12349513885),(1357,851280396406726710),(1358,1049465169229701254),(1359,1121529913046163637),(1360,1040428282691272873),(1361,851283146125410358),(1362,103366643761299),(1363,101717040791606),(1364,86441553689108172293513230),(1365,888879638002590319308438085702),(1367,74962293209726508034547885),(1368,1040432681274695830),(1369,788210208669253766),(1370,8523413684433464967302),(1371,12617916585),(1372,129206173147179),(1373,15369437304),(1374,130870278536229392593797158),(1375,76171182131347188388020378),(1376,127008760782983),(1377,1121528813870399654),(1378,132502963167313),(1379,1139531665762648237),(1380,12349415591),(1381,1121528814205796553),(1382,9335174031210683580598),(1383,454655794037428545122790885164342325927966),(1384,9664061455),(1385,911162558709727164256622084113),(1386,12483739711),(1387,12617969311018801094687),(1388,102265051004955),(1389,1080966175620202523),(1390,1085496717980573866),(1391,12214788186),(1392,69823804929912089393676462),(1393,827016490277817638926735196174),(1394,133052786663440),(1395,1026919682966675591),(1396,70729134154481968390389898),(1397,846779546095444138),(1398,8412526042313250930856),(1399,1085496717980590253),(1400,98967590600734),(1401,76473708765686170228523181),(1402,100617260753031),(1403,9298276039463032791218),(1404,102816283992218),(1405,1040455772092547206),(1406,1094503917571063974),(1407,1094503917638443174),(1408,102816753819818),(1409,101716571013289),(1410,76473487157030168680571050),(1411,14832787602),(1412,1139539913509019818),(1413,1139539913509036205),(1414,1139543212648366256),(1415,100949364703452945466384454),(1416,100949364703452945466384398),(1417,100067235774527),(1418,1139547611231781052),(1419,12550865077),(1420,2028466291749516073564784185065478),(1421,9335151511563211866284),(1422,626471413208682846405227020459),(1423,9335133468024087371948),(1424,1441855),(1425,828759649557856404),(1426,833262699832221838),(1427,819754099772031039),(1428,1058470169796796554),(1429,12550840490),(1430,1058470170803527855),(1431,68915745429568572125208746),(1432,138553297805468),(1433,16711549097),(1434,1053911039865626654),(1435,16980074672),(1436,792729753027223687),(1437,788210208870621214),(1438,125358554357905),(1439,124826313791199014309126206),(1440,111225898279992691584794671),(1441,1139540463399272636),(1442,16912441374),(1443,121509457649694),(1444,70729023428980979902275750),(1445,1053944579802652841),(1446,911162559004888583535338512432),(1447,972888030498160785),(1448,139100771778736),(1449,9298244509318174769353),(1450,1121528814205984944),(1451,1139543210903052318),(1452,8633918501343362138284),(1453,1121523865061089449),(1454,58829174300702),(1455,104576584884155152513753114),(1456,1117024664621359272),(1457,896305464738883709023101083695),(1458,1094503917571219657),(1460,1121523315976249510),(1461,2810220605469944627125446577548452588469837854),(1462,8523413671788208767118),(1463,14228807815),(1464,116562394153159),(1465,50182575933695422328311225742340210726),(1468,56221839824645732097507474)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088318,get4 s2088318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c56788a116e5 0x2574393892f0336 0x73c0e8804b15e2 0x23ec39781b103d6) (w 0xea4167419f82ce 0xdac4a0855909c6 0xd240cf42cf88ce 0x125402c8a43130a)) (q (w 0xb3c0e48af1096e 0x154c2b38357012a 0x67e233817d06d6 0x13e41a389570c9d) (w 0x12dc24a819b033e 0x1640e48a4315e2 0x154c4a08567059e 0x5f41ab809506d6))) (q (q (w 0xd1a04ac4670e6e 0x266a0bec4f90962 0x15ac0be84c90676 0x154c4a08567033f) (w 0x290c55a8af10496 0x1402c81cf0392 0x119c24d81a10e6e 0x192a0e4c09510a2)) (q (w 0x154c0e980b5030e 0xb3e2b38a9f0aa2 0x93c325818703a5 0xdae2a88553016a) (w 0xb3c1b5856d033d 0x1cdc0f584db15e2 0x2144233849b0342 0x2ad20cfc1c9012a)))) (q (q (q (w 0x1b2c234829d16de 0x9dc2b587370ada 0x57c167836b04e2 0x119c04a849b0392) (w 0x10f409186fe8a93 0x16b421d843501ea 0x164420c80e68c93 0x1ccc3248681109e)) (q (w 0x61c436864b0166 0xa7447c854903f2 0x1d0c1f184690bca 0x9dc13e856b0d96) (w 0x156c2b6827104f6 0x57c167836b0e82 0x1274233849b0e6e 0xdfc0e4809510a2))) (q (q (w 0x2ad213ec19f1486 0x15ec003859b053a 0x70c1fc854d07d6 0x21440d0827d15e2) (w 0x119c04a849b08d2 0x63432542cf8392 0x154a1b5c0b5031b 0x71c0e4836b059e)) (q (w 0x68413e8af10b6a 0x25442884670936 0x1c12b8ab4859f 0x173a0c6c49b031a) (w 0x219c19c8435087a 0xdfc39e85e90a2e 0x1c9c0f3819f1486 0x23d43a083e3125e))))) (q (q (q (q (w 0x154c16787430ac6 0x6342ac87330b66 0x71c39581c90386 0x126c0d0827d15e2) (w 0xdae04a885108ce 0x1d0c1b58b570a89 0x71c0c68559059e 0x9f457881e50386)) (q (w 0x126c0d081c9033e 0x67e04a885108ce 0x7e455a802b01d1 0x25c36d40e98936) (w 0x14c42978215079a 0x23ec2d986010d56 0x261402687330e5e 0x3a439381870c96))) (q (q (w 0x9bc47c872b114a 0x154c125824f04d6 0x17a41b9837b0ad6 0x1cf42648a7315e2) (w 0xd5c27b84ff0e82 0x126c0d0849d0e6e 0x1394271809510a2 0x3a6233819f09be)) (q (w 0x57c0c2815104b5 0x2b4410e896082a3 0x24bc4c280970db6 0x59c428849d031a) (w 0x137c27280950936 0x1c9c28b8467033e 0xa9415386268393 0x814148803f037a)))) (q (q (q (w 0x1acc46c863f0402 0x25c36d821d0a62 0x23e40488ab51582 0x72416482550e52) (w 0x9040a887270a2e 0xdcc1bd857b0aa6 0x1c8c3a084c9067a 0x59c24e84cb0e6a)) (q (w 0x254428849b0342 0x1d0c39e85e709ca 0x7dc0f881db02be 0x137c07483a90a1e) (w 0x18d201fc467033e 0x214425a83470aca 0x119c0cf83a9012a 0x15c5b541bd8e6e))) (q (q (w 0x6f412a872b031a 0x15440a883fb0e66 0xd1c2b2893b1282 0x179c0af803f096a) (w 0x214439b873d0a1e 0xea426f80950936 0x119c0cf84e306fe 0x49a01fc0e90e86)) (q (w 0x61c325804d00ae 0x1ccc4e886ff15c2 0x93c136826f0e56 0x25042f28a1d0496) (w 0x5f43a08af11276 0xfc25784b115ba 0x68439b80e90e86 0xea404a88510936)))))) (q (q (q (q (q (w 0x137c27284e306fe 0x250201fc467033e 0x2b740be8af104a2 0x214424d81a10e6e) (w 0x119c0cf84df012a 0x1594211404d807e 0x12d41a340e9867a 0x2bc427f80e90d96)) (q (w 0x1cdc05a82510aa2 0x254428849b0342 0x119c0cf83a909be 0x15ea01fc04d007e) (w 0x143a074caf109fe 0x12d4074815f0ad6 0xfc2a98941068e 0x67c26f83a9009a))) (q (q (w 0x254428849b0342 0x1dd201fc73708ce 0x39a026c31901ea 0xdcc26440958d62) (w 0x49e1138a0a81d3 0xf820a8c37f0d05 0x20c20c6c33d0682 0x144106419f870e)) (q (w 0xa6c056825e80a3 0x115c22f41bd853e 0xec19d833d06ea 0x9e404a80ed01ae) (w 0x8ac57883070612 0xca419682270442 0xc6c45284190d62 0x222a04ac2c9125e)))) (q (q (q (w 0x14410841c9839e 0x1241da806480a3 0x76e09181290b9e 0x97e11c823315e1) (w 0x1cfa137c3df15a1 0x12ec4b6427d807e 0x3400786b6859f 0xb0c15e880f11e2)) (q (w 0xd9c0bd8aec8633 0xb140b9435788ee 0x144c59f86b886d7 0x8cc4ce43f98d26) (w 0x8dc4ce43fb8472 0x16cc53744358462 0x7e00f803a88d3 0x1e4a2a4c0bf01d9))) (q (q (w 0x147443f456d8106 0x19260f886748c4f 0x143232ac8e513a5 0xac4553450d88f6) (w 0x19d629187448ce3 0xc5a340c00f0ebd 0x179c3c243178b5a 0x1c0e2d587028d07)) (q (w 0x2bca253c581094d 0x11ec0be472782be 0x1d1628a8ad282fb 0x1b2a3afc5b116c5) (w 0x16b44e846cb9286 0xdc61a283708eeb 0x1afa1c7c333071d 0x57c58f46bf8bce))))) (q (q (q (q (w 0x21b64aa8a288f0b 0xfe2167c159059d 0xc6c23443f98bd2 0x21fe2d789e088d3) (w 0x1df2278c47309e1 0x11cc05b477d88e2 0x222e2888a10816f 0x18a2026c5b30099)) (q (w 0xd6c59846298a3a 0x22462d58a1a86b7 0x199a43bc31b10ed 0x96454b4667863e) (w 0x1d7e28e875e914b 0x15da478c161155d 0x16a444545778a2a 0x18a62f386289117))) (q (q (w 0x154a3a7c7b30e9d 0xefa47cc9410af6 0x250e2f0807106a6 0x19e642884670cf1) (w 0x124601784911539 0xc9a4abc2c915a9 0xaa457649618552 0xd4424549d1855e)) (q (w 0x2786347846293a7 0x2352508c3a50729 0x11dc50dc34308f6 0xabc154869c943b) (w 0x11e423d85429453 0x1f941a8882894df 0x79c45e88f0952f 0x291426448bd83ea)))) (q (q (q (w 0x127c41e4aa7892a 0x1640e94aad9052 0x74a557c4df09ba 0x2434521805903ca) (w 0x2b3e514832880b3 0x24ba569c34f0cd9 0x9ec2d04ae18592 0x1b6c1e6872e95e7)) (q (w 0x2b84590831b0456 0x9c4436888e963f 0x175c14f829d02ce 0x2ac458f8525042a) (w 0x89c1108af10552 0x255c570831b1642 0x127c2d08740911f 0x214c1944b3f893a))) (q (q (w 0x2bc4154873716af 0x2c8457082270442 0x1cfa5b1c9570636 0x127c59f87410ace) (w 0x2bc41548b630e72 0x2c8457082270442 0x223a59fc31b12ae 0x177c39883510c4a)) (q (w 0x232418d872f012a 0x85459f85370d56 0x175c2f08b1f1642 0x2545ab8738812b) (w 0x88457882a90e6e 0xc6c5908ae1044e 0xc24194409592ae 0x137c1d4850e8c4b))))))) (q (q (q (q (q (q (w 0x208424f882e911f 0x340078ab292af 0x2ace110822715ce 0x24006800f0d51) (w 0x2bec24d46a99036 0x206e1c384d48937 0x262a57dc2a90651 0xc6c5908ae1012a)) (q (w 0xcb450789d0812b 0x1cac1168a6f11ca 0xe1c30a431b812a 0xacc45e4615826a) (w 0xcb4195865513a2 0xace18d822d14de 0xc6e17b82f515d9 0x195612f83210d39))) (q (q (w 0x254c3b6c76d05c5 0x2bea45ec2f502be 0x244497898b85ea 0x8e432a49d18566) (w 0x19564e882b30466 0x2bc2570c4d90a85 0x283c1578a290642 0xacc048892f065a)) (q (w 0x29aa159c65513a2 0x1e22282c5050aea 0xbd434e819b13aa 0x3c343465583da) (w 0x3c0a949d1902e 0x28a623b8009001a 0x532124c2490d01 0x8845364a6b801e)))) (q (q (q (w 0x1be41e687e0963f 0x13a62748972967f 0xc9c10681770635 0x254c104832696af) (w 0xb6c5ab495385ea 0x2d5e0ae8227064e 0x4225b1c227064d 0x2d9e55282e500ae)) (q (w 0x2dae3c9831f0e5d 0x2b525b7c1cd15d5 0x8dc5784b7391ca 0xca419682f705ea) (w 0x2dde12a82e096eb 0xa725bdc02d053d 0x2df612a89d50056 0x1cac45e88fd15e1))) (q (q (w 0x15d42e548bd812a 0x254472872a91fb 0x2e065bb873e96ff 0xb84173804f1321) (w 0x2e16055829c9707 0xbdc17a8ac915e1 0x1cac3588b7f0536 0x26143524ac9812a)) (q (w 0x2e2612a873e970f 0x2dfc04a872b1592 0x223c0f884de9593 0x2e3610e86da9717) (w 0x2543958ac91701 0x61414d4ac996fe 0xa7406a864a9703 0x1ac404a872b16fa))))) (q (q (q (q (w 0x1cac5c4873f16fe 0x126a06acb7f012a 0x66c590464b82fe 0xca416d829b117a) (w 0x2b2406a81d10396 0x25439586b116fe 0x10dc49e85bc81ab 0x180419c86c3117b)) (q (w 0x1ce249ec5ab10ce 0xd443974ac98a26 0x2861a880a09643 0x1cfc5bfc03f0e75) (w 0x168404785a49713 0x28a2047c2c3096e 0x1ada156c2ad056e 0x203c007800d0012))) (q (q (w 0xad40bb829e8d6f 0x219c2408744901f 0x1844470891b0d5e 0xf3443b85b301fe) (w 0x6fc552448180ea 0x3c004814e971f 0x2e4e51488f89723 0x3c00680090ea5)) (q (w 0x5bc3c947538fb2 0x21341024b958fb6 0x148428e8820909b 0x24b64968016972f) (w 0x21dc5ccc0f10e21 0x12bc48c4b9b8272 0x1a044858686973b 0x162455d800f1452)))) (q (q (q (w 0x1a1e1948309061a 0x263a5cfc5630b41 0x2542d881b90a3a 0x2e862d882d6931f) (w 0x2cca5ccc0ff1731 0xb143438ba38472 0x2e964de845e8d0f 0x2bb25d3c2fb05c1)) (q (w 0x1dc3f04ba994de 0x17ee0b785fa9757 0x4a4091804900c9 0x3d407f86fe80cb) (w 0x2c3e28d8b0e975b 0x1e4a5d7c0f30e11 0x21da5d8c79f1622 0x2ece04a820310d6))) (q (q (w 0x1972008c00d0021 0x202c006800f0012 0x80c45083bc8cbb 0x2ece0398bb29143) (w 0xf0255ecabd0c39 0x14841a88bb58106 0x2ee60698294976f 0x1582329c0950ca5)) (q (w 0x71c5844bbb849e 0x2dde0e38b769613 0x25404f8245052d 0xed61da850e977b) (w 0x1fca5dfc32101a9 0x11e42cf4bc18b0e 0xe1c4104bc388fa 0x2f161df83bd06a2)))))) (q (q (q (q (q (w 0x189c3cf816f1041 0x14743ee4bc7840a 0x139c3af4bc98a46 0x2f36005825a9797) (w 0x1d4c12489530535 0x1f641938b1f044e 0x5dc5ab829a92a7 0xbd417b87530d62)) (q (w 0x1de45b580950f56 0x8ac1954b57977e 0xb8414c820c979f 0xaa43a981bf0442) (w 0x1de45ab8953055e 0x2543d58bbf16d6 0x2d5e12a855492a7 0xefa5b5c2310655))) (q (q (w 0xe725e8c3510a3e 0x10e25e9c5e7079a 0x4e2454c5b31152 0x2f5e07f8bd580e6) (w 0x2f6628e81b91765 0x2baa5edc0730e61 0x21bc1f54bdd83ea 0x2f7e346816490df)) (q (w 0x2f8615382a50bed 0x22625c1c1cb1705 0x119c3f64899820a 0x13ca5f1c5851782) (w 0x2144a243a18742 0x16a4288839c810b 0x13ce560849a873b 0x17aa4a2c19b1231)))) (q (q (q (w 0x10a42d140fb81f6 0x119c0bd8b6897cb 0x187407f8a7c96d3 0x2f9e04a893f0fce) (w 0x26f45f4c17d0a89 0x2fb61ef854497d7 0x117a53eca7d0c39 0x16f45f7c419087a)) (q (w 0x25042ad8b3d10ae 0x2fc630086c30aa6 0x2fce2ac894107d5 0x2a3c5fac9b10ead) (w 0x25045f5863897ef 0x1fbc3f88467045a 0x24fc3e9851b0a2a 0x8b41954beb8fd6))) (q (q (w 0x27643754bf98fe2 0x6c443b885900d2 0x161430e8be710c6 0x1f4c07f80950fda) (w 0x159c15e89c093b3 0x1fc437587570e8a 0x8b4113822b0442 0x19fc4de49c1842a)) (q (w 0x22f25fdc9ef17cf 0x1d5a45ec8df1222 0xcac4d88bfd8616 0x2a8445e84470e1e) (w 0xb5c43d81b11382 0x238445586af10ce 0x16b404a860d0c22 0x2a3c3ab4bff8fa6))))) (q (q (q (q (w 0x8ac4d889911803 0x216403486eb179e 0x300e07f809510ee 0x3fc2d68bff13b1) (w 0x27663ca87d31806 0x2fec0138a8f031d 0x1fc4116820f041a 0x27642f285e70fea)) (q (w 0x183445582d70362 0x2543f587d31806 0x2aca4ecc0ff0b5a 0x1a4194832b0576) (w 0xcaa5fdc7eb10ee 0x219c43d87d31382 0x1abc47085ad012a 0x2fe24e0cbfb0c22))) (q (q (w 0x276417489c10bce 0x1d5a4e0c7310fce 0xcb418589d98582 0x2a825fcca950656) (w 0x59c1064b499692 0x1eb45f589c097f7 0xcb44c889689383 0x1d5a5f5c32b17f2)) (q (w 0x2fe454a82270442 0x2ff61838bfc97ff 0x25a414881e717f5 0x2fee195832d0546) (w 0x1f4a4e0c9c10fe5 0x300e11687f10a2a 0x1f4c486851b0fdd 0x1bac1068087031e)))) (q (q (q (w 0x25a409f81e703ea 0x2fe45478beb0e1e 0x4f2602c32d0656 0x25416b88ad915a) (w 0x300e6018c04980f 0x1d5c09f8a950e1d 0x89c11582210dd6 0x2fec0788908980b)) (q (w 0x16b42da80950e1e 0x242619582e90f5a 0x1cc42da8c030fe5 0x28bc3f34bfb9382) (w 0x1f4c48683390fde 0x834043818f10ce 0x1eb42d6809517d6 0x79c43d870f151e))) (q (q (w 0xcb45fc896903ea 0x1fd42f2832b0b6a 0x4fc3758bfb132a 0x27046028bf90e1e) (w 0x3fc3f340878e62 0x1cc45fc89089383 0x21e04387f29213 0x2fae2b382bd0b45)) (q (w 0x17aa5fdc22d0fe1 0x9ac3ab4c03819e 0xcac19482270442 0x9b44c883149813) (w 0x16d409c80691812 0x3c416a864711c2 0x1c3c17780950e62 0x9043d685ad17fe)))))))) (q (q (q (q (q (q (q (w 0x21ec4844647810e 0x1cc43238c05132a 0x21e04382410f2a 0x1f4a323c55b12ed) (w 0x2ec06c4909879a 0x38c01083788177 0x9e6139827901ce 0x18e21bcc0271539)) (q (w 0x2cf422f49778972 0x30162b185cc953b 0x1d5c604c3091525 0x21c3fb8221044e) (w 0xc241868c009817 0x302c04387f71803 0x2162043cc0b0656 0x1d5a605c51510d2))) (q (q (w 0x19fc31c4c0d861a 0x1fb43f587f1123a 0x18d42728978981f 0xd842564979921a) (w 0x194a256c489091a 0x187431f8245177a 0x118c2534bbd812a 0x17ac2f985f10d1a)) (q (w 0x25e623389789823 0x241e04a89070521 0x3042609c2a712e9 0x90c168813d019e) (w 0xa946094c11812a 0x304414b8291019e 0x219c470816f177a 0x22d44d0861d0c7e)))) (q (q (q (w 0x30460d981b7012a 0x304e15381690521 0x80460ac2150655 0x305e17481b9012a) (w 0x25407b8245118d 0x305e0b48c169833 0x306e103812d052d 0x17c423181970911)) (q (w 0x1f42fa85eb0d1e 0x5bc100820700f2 0x81c144813c832f 0x3de07b80fa983b) (w 0x17c407b88ad05b1 0x5b4147828b02d2 0xa3409e40fb812a 0x17c2145c095059a))) (q (q (w 0xbb40b6816901ee 0x231c16983171836 0x18742ff863f11b2 0x1f4a07bc0950b5a) (w 0x29f2146c77b0a46 0xa342d682cd812a 0x1eb439889c1010e 0x1fdc3fa85e510f6)) (q (w 0x119c57b8328862f 0x1f0c26581970fda 0xba43bd87550fd2 0x306418b82eb05da) (w 0x268430e88d90f2a 0x17944638241116a 0x21ec3fb85ad0fea 0x270404a8087051a))))) (q (q (q (q (w 0x26da0cbc7ad0e62 0x307403c807d182e 0x238446c81970fde 0x1f0c433861d118e) (w 0x1e5404a87550fd2 0x21c14685ad0ef6 0x179443d87311382 0x1fdc18b82ed0fea)) (q (w 0x86437541978f5a 0x119c5f889b7040a 0x1fb406782850512 0x1fa43e18c11027a) (w 0x6cc0db87550fd6 0x219c47081b90fde 0x90404a861d11b2 0xc5e2f285ad0ca6))) (q (q (w 0xc5c456c0830fa5 0x300a18bc9c10f2a 0x7fc14b40cb8196 0x304c2f880cb027a) (w 0x18fc18b82eb0596 0x1f0c433861d11c2 0x1e5404a87550fd2 0x6dc2f289c10b5a)) (q (w 0x1fd443d81970366 0xa3439887f70ef6 0x303a0cbc7ad010e 0x80c103821502de) (w 0x22fc0ca85e7115a 0x7fe39886451156 0x187447088d91839 0x8cc3ab431790ce)))) (q (q (q (w 0xc942b381a714fb 0x10a41628be51462 0x1e5418b85e70fe2 0xb6416b82e9115a) (w 0x16b43ca809503fe 0x81a0ffc7311382 0x301c322828f117e 0xb62147c09505ae)) (q (w 0x18c445588e10516 0xbac07d82070c56 0x16b404a828f05da 0x1fa43e181ff115a) (w 0x1cc44e087950eaa 0x1a34231848881f7 0x28c42f9849d03ff 0x33c14487ed0852))) (q (q (w 0x1b0c4d0813d12f2 0x219c30088b511c2 0x1fbc3ca87550f86 0x1a6c23184ac8517) (w 0x86460785f70d1e 0x1d543f48205042a 0x5a44db428f8b12 0xbae0d981b702da)) (q (w 0x17c443180cb0279 0x1f0c14782190d32 0x32e10287550fd2 0x151425d84fb17e9) (w 0x32c37583df147a 0x1fc41758205042a 0x90c122828b0bce 0x2543aa87e90f86)))))) (q (q (q (q (q (w 0x6c44e085ad0f2a 0x6e43f781b3036e 0x26f411989588197 0x159c2b284bb0eae) (w 0x10a41628be51462 0x1fac32985e70fe2 0x247210cc9c10b5a 0x28c42f9849d03fe)) (q (w 0x238409e80cf0852 0x18b431885e71342 0x91417580cb0516 0x1d543f487c30432) (w 0x27042d68795012a 0x6e43f781b70362 0x32c17486cc8197 0xa340cb80fb0e62))) (q (q (w 0x21c3bd87ad0fee 0xd1c25a8a608197 0x18d42b283a91346 0x1fac2c28be30fda) (w 0x22b406540cf8f2a 0x6c40dc87ef019e 0x1fdc3bd819701f6 0x1eb4043828d0e62)) (q (w 0x1cc44e086528197 0x32e06587f2819f 0xa5207dc2bd0651 0x129a0cbc20511d2) (w 0x9144db85f513c2 0x866296848a83ff 0xa32145cb0d0fe1 0x119c566428d810e)))) (q (q (q (w 0x154c3238494851f 0x4043f342ed88ce 0x4b609687308203 0xa541518c01064d) (w 0x8041038215025a 0x148404a82d7062f 0x127c14544a782de 0x8142458215093a)) (q (w 0x6e29080150036 0x1fc410282151619 0x123424e849f0032 0x2f8434784630912) (w 0x6cc0ff801b052a 0x1f0c3f784a7036e 0x148404a87550fd2 0xc5c5d0401982de))) (q (q (w 0x25d20ffc0950372 0x6dc0d982a50036 0xb4c6098291052e 0x2543aa87e90f86) (w 0x7fc3f7801902de 0x22ac46c863f1342 0x65430e88b5177a 0x6604a852102de)) (q (w 0x265a00dc3091819 0x173c3f8845313ca 0x5943af84e509d6 0x4042f989b70d1a) (w 0xb5c3f789cd061e 0x91414182eb05da 0x1fac3f487c30482 0x59c3f680950eaa))))) (q (q (q (q (w 0x1fc2080c16902da 0x261c272849d0a62 0x7fe233890d092a 0x1f603e80790be5) (w 0x1a4205ac0b504b5 0x189c269875f0082 0xa2e04a81e103c6 0x13d4313855b0a51)) (q (w 0x13941cd80410b96 0x1a9c0b2875f09aa 0x26dc2f885f70c3e 0xa0c17687ef0516) (w 0x90412182450596 0x2543aa87e90f86 0x59c3f682e90b6a 0x1cc2020c16902da))) (q (q (w 0xba419441699382 0x231a141c2a302db 0x1fba145c09502d2 0x6c40dc81fb03fe) (w 0x1a7c3f680410516 0x213c30e88d9032a 0x25430086ab116a 0x13dc2a2404182ce)) (q (w 0x7fe04a862e83f7 0x18fc16b812d0529 0x2540ca861d1156 0x7ec4d989bc825b) (w 0x4b4103428b89ee 0x1ae2096c09503fe 0x5bc3f682ed0c02 0x1d5a0ffc7f302ce)))) (q (q (q (w 0x154c27f85c3065e 0x119c176890d0ac2 0x22d400c884f0fda 0x6604a87950fe6) (w 0x8e400d8a7b0ead 0x1fac27b828b0466 0x4b40d880188517 0x90404a87ef03fe)) (q (w 0x6e409640198f2a 0x1a7c4278100825b 0x2540ca88b51156 0x64096816f0fe6) (w 0x5a45d040198f2a 0x40604a862b1156 0x4b610388ad0e61 0x4060dc80950202))) (q (q (w 0x1f4c4e08083180d 0x40414481698e62 0x1fc414587ef0372 0x1e543f980190bd2) (w 0x187446c812c8033 0x1060b780408203 0xb2c3f980950202 0x29f2080c7950032)) (q (w 0xca4549832b0582 0x7fe2f487f1025b 0x1fd400c82e90202 0x21a409e401990f6) (w 0x26dc04087310203 0x5a40db81b305a2 0x2543aa87e90f86 0x2063e98285054e))))))) (q (q (q (q (q (q (w 0x1fc4096889d0035 0xa8c04081698bd2 0x1eb414680190506 0x32c043877b0f2a) (w 0xd6200cc87b0fea 0x6bc24c80230072 0x6c11c82c10966 0x6542f487f1025a)) (q (w 0x22ac0b3816f0fda 0x1e5404a82d3120e 0x1fc42f480ce8103 0x2040dc87ef0516) (w 0xa8c0b480ce8103 0x18fc30e40818102 0x2540208290819f 0x25406780810f2a))) (q (q (w 0x280c04082e903fe 0x1eb4146808105d2 0x1fd406580870ef6 0x663f9801910f6) (w 0xd9a020c2c517c9 0x112439289a314e2 0x301427f8507116e 0xb0c00d8757162a)) (q (w 0x2062b187eb057a 0x12dc043c3670e49 0x1b1c60284fd0036 0x268c212841f089a) (w 0x158c0408621173e 0x1fcc00c80cb0fd6 0x20643582028033 0x1eb400c85b30fcd)))) (q (q (q (w 0x32e233849a8033 0x33e0f281f109c1 0x4b613b82730b95 0x1582012c0510049) (w 0x151a0b4c4670496 0xfc20d9c4b107ba 0x79c48641b7880e 0x12d421585a483ff)) (q (w 0x9cc14d42838572 0x20c43b428584da 0xa2e25e83468513 0x148c2d983871325) (w 0x189c4be8ba0851b 0x2dac3ab42a58372 0x6415482af17fa 0xcb411b8bfc854f))) (q (q (w 0x2daa153c2a70652 0xaa415787570036 0x8dc00d42b98032 0x6e15c8329065a) (w 0xae6416851b0fc1 0xb2e2d485ab0ffd 0x2672168c57f1071 0x25b2169c2fd0602)) (q (w 0x60c01242ed837e 0x60e0e58a52804b 0x24006814d0541 0x40a0e5c249001e) (w 0xb9218bc5ef0c0e 0xe6e0fa832f83d6 0x19ba1eec5ab1179 0x28c1f481030c12))))) (q (q (q (q (w 0xcc419a84168207 0x7f4108801687d3 0x7f610a806902ce 0x24ac39e803f1591) (w 0x129e23383a888a7 0x1c62256c5ab1005 0xd444c044bd88ce 0x24dc01f893489a7)) (q (w 0x15342a7863489d7 0x7d40f68b5489eb 0x14a601489ce8a0f 0x1f7a2a6c54b0929) (w 0xea2a7c51b0a22 0x7944e2403b86f6 0x12b441d456194da 0x148c29087da895b))) (q (q (w 0x279c28f880a8bef 0x11dc19f84790fb2 0x182625b84988c0f 0x18ae2c385830f39) (w 0x6fc111c223041d 0x15b62b687288c8b 0x2b7218bc759062d 0x20c09d4647838e)) (q (w 0x1a3e0068b908cdf 0x1a46007800d0211 0x2d0234dc5af1059 0x5bc46b46a790c2) (w 0x72a3aac5850a42 0x72e14e82b50556 0x137a3b6c76d05c1 0x6623f4ca290d1e)))) (q (q (q (w 0xc0c19741998606 0x1f542d787dc865f 0x148c28b87de9017 0x340a6829a90d7) (w 0xcbc47e489d8012 0x23bc171868104aa 0x2002197c1590606 0xb9a456c71b01e6)) (q (w 0x4c2348c68f0d22 0x2f4245ec0ff0b66 0x194a463c16f1472 0x16b440348d78482) (w 0x11d42388590920f 0x2fcc481815288e3 0x1e5a495c25516fa 0x25ca4acc7e701a6))) (q (q (w 0x54c5f9497381f2 0x200a0a9c25516fa 0x714172469b8d36 0x22660838898838b) (w 0x42600280070211 0xe6e1cd81c709bd 0x3ac07184010301 0x606340869081c7)) (q (w 0x220a0e2c3010389 0x42200c2e314aa 0x1a02008c009001e 0x84071469184e2) (w 0x8606b8a17053e 0x169206bc0ff0f1d 0x115456340e38976 0x1a0444e44558626)))))) (q (q (q (q (q (w 0x241e2d98906913b 0x72a4bac97f105d 0xad42cb41cb84aa 0x240c50b814e8b2f) (w 0x212c14b497985c2 0x192e233864a9097 0x25f60d5819d0929 0x72a168c2d10fe5)) (q (w 0xb1c071497f96ee 0x26060b789d281c7 0xb2c40385af1061 0x20ac2d788008597) (w 0x134e2c384d29327 0x265e41b85ab1001 0x27063ee84e70fbd 0x1e522d1c27b0b45))) (q (q (w 0x273631587ed0b0a 0x34004800f0d15 0x274e1a887b48d17 0xc4e18983110e9d) (w 0x27863a0857d0e71 0x34004800f0d11 0x1d643e288b28d13 0x7d44b648b38ff2)) (q (w 0x2d42a94a178a86 0xc0c4bf40b58aa2 0x159c2d047278e4e 0x28e619d842292ff) (w 0x160c2098ad30829 0x197e0dc865e94a7 0x16bc07e838d0875 0x29860f2868e871b)))) (q (q (q (w 0x1a3a282c30d0a09 0x29b617182e705ee 0x29c61c380f30aed 0x29ee3978bd70dd1) (w 0x28a253ec2331451 0x1252563c30d0612 0xb0419681a70336 0x20bc2d788049593)) (q (w 0x2b4e5c6873c959b 0x154a56ec68117e5 0xd9a2a9c26d04f6 0x6e44154af78932) (w 0x1a045c94b0d8f72 0x2df617a8a9296ef 0x1caa44ec00f1139 0xa7a5c6c7ab0106))) (q (q (w 0x2e461968a070336 0x2e4e3ef821d0dd1 0x1cca453c907114d 0xcaa483c72b0b66) (w 0x16ac3764bbd85f2 0x28a450d818097af 0x2a3450d868e97c3 0x16ac3fe4a1b9452)) (q (w 0x2f5e5eb86fc97c7 0x2daa5f8c57f0fc5 0x8e444e4bf585ee 0x2a54194832d0616) (w 0x16cc3dd4c018562 0x28a456e4c039006 0x243ad4add801e 0x6f23adc00f001a))))) (q (q (q (q (w 0x30360bf84b7173e 0x208a344c8130d11 0x16bc5af4c0f86a2 0x1d6e3fd875a96bf) (w 0x42608c68f174d 0xc345b540118de2 0x1b840f58a4296d7 0x8c411e86889827)) (q (w 0x30662bf8756982f 0x1ce260dc2371665 0x2fc43e94c1d96fe 0x20142bf87e697e3) (w 0x1c7c2bf870e983f 0x1fc42bf88349843 0x6f614281bc9847 0x30963f289c10b7d))) (q (q (w 0x242a55dcabb0d01 0x57c282490b8d02 0x2abe27b8aae8a0b 0x309e3df80ff100d) (w 0x30a637680ff0dc9 0x2efc3d58a7b0fa9 0x1efc0dc883094f7 0x30b623c84929857)) (q (w 0x29ae006800914d5 0x1f524b5c60112d5 0x4dc0418b8d01fe 0x2c6a617cbbf0276) (w 0xc341c94a839506 0x1eac2d987d48727 0x30c624f896a9637 0xc3427f85750725)))) (q (q (q (w 0x30ce24f87da8727 0x56411c84b312d9 0x30de01689ce986b 0xca261cc0f30f5d) (w 0x9b45094c3b8616 0x15f424f86a6987b 0x27e44f887108d4f 0x30fe27384a493f3)) (q (w 0x1a2a446c88d0405 0x15fc3f7468b8e2a 0x249618589249883 0xed25d5cbab0df1) (w 0x41c0e241f783ee 0xed611b8c16838b 0xb52182c3050625 0x25416b42d5812a))) (q (q (w 0xb6604a82d885af 0x2d4a189c0950e05 0x2543134703867e 0x2d4e04a8ba08c4f) (w 0xe4a282c6870a09 0xd0c420439382be 0x2e862c38bb89083 0x2d32047c15b011d)) (q (w 0x56c13c4b4d8bd2 0xa9604a82a484f3 0xa4a197c15f065d 0x147c26942938b0e) (w 0x1c162d6870489a7 0x25ea4a5ca6f1295 0x1454555497b8892 0x18a604a86289557))))))))) (q (q (q (q (q (q (q (q (w 0x22a25cdc0951735 0xcf44bb48a9812a 0xe8623983a092ef 0xc5a175c14905d5) (w 0xc743aa43178f8a 0x260628f89808eab 0x197a15bc2b71819 0x4fc538465f8b5e)) (q (w 0x228629188a094e3 0x17ea5dcc095178d 0x5244db45fb863a 0x212e18e884a936f) (w 0x2f4a393c1610e4d 0x147c4634bc78a36 0x120628a8480918f 0x1542050c51f0141))) (q (q (w 0x144c50f4bd388ce 0x2e8618f8ba0981b 0xa4a5a6c5131699 0x15a44bd4293863e) (w 0x22162c3888492f7 0x260245cc5871171 0x56c15b49818b06 0x197e04a865e856f)) (q (w 0x17ea5cbcb971771 0x179c1ce45fb8b0a 0x2ee62d48bc6873b 0x1a3a463c31d118d) (w 0x1a046084bc783d6 0x1bac2bf86fa9823 0x306660c86a8982f 0x282a0f2c1e503a9)))) (q (q (q (w 0xaa43124a0b846e 0x2c8659087388c4b 0x310e37285b30dd9 0x1c22622c0f50e41) (w 0x2aa2623c7af088e 0x1c84624c073027e 0x2efc3a186fd100e 0x200c624871c9897)) (q (w 0x23845df873f0df2 0xbdc17a86a89893 0xbdc17a89d0989b 0x314654a89d0989f) (w 0x2e6a629c3510ff9 0x2e6e601886711c2 0x18a262ac3cd17a1 0xfa43e14629879a))) (q (q (w 0x316607a86be98af 0x223a62dc2b10659 0x53424d4c5d83ea 0x28a4004800d001e) (w 0x11f41a2872498bf 0x2d3435d869298c3 0x1aee0c28aa68d27 0x20fc411851f0fbd)) (q (w 0xbd417b869c907f 0x147c3f2469d925a 0x28a44298afa98c7 0x88411386bb08ee) (w 0x319617c8a2690a7 0x2ea2567c69d159d 0x2834567822d1362 0x2ea62898c30959f))))) (q (q (q (q (w 0x2ba246dc30b11b5 0x214c0c2832b00a2 0x1856079861490a7 0x19f416a894f025d) (w 0x874314412f8c82 0x1ccc2238c588c53 0x1cf4395873b0dfe 0x19f61548a988c83)) (q (w 0x1b2a4a7c2151305 0x40ba49839276 0x52430d82470c46 0x11bc239875e8003) (w 0x78413281930002 0x189c32f8b53040e 0x146c3ed40018372 0x91e631882882eb))) (q (q (w 0x1a4a132c3ef1425 0x89c19643ef89ca 0xa6c10482e088df 0x22f43ea461b8492) (w 0x16cc40046238f56 0x79c557465f8f72 0x147c3d54693930e 0x9c454448bd8f6a)) (q (w 0x5d60ba8820930f 0x5d428c851f0fb9 0x2c4059855882eb 0x1cec5af872e9427) (w 0x173c2ad83ee9513 0x13f436343ef8b9a 0x11ec2a046c78676 0x111c3824aaf88f2)))) (q (q (q (w 0x2ba63ea870d0f56 0x2ba2539cc2d14e5 0x26944874ae99382 0x18a24d2c93b0d96) (w 0x66c167462980ee 0xb3e5ce84af092a 0x3940758275018d 0x2d4e27b88d4892b)) (q (w 0x1c7a616c5691331 0x20bc41e88350d7e 0x17a42f288368d7f 0x1f945af88069863) (w 0x31144034c599062 0x153c28a882a988b 0x17942f3883498c7 0x2ba42f387de98cf))) (q (q (w 0x1cbc43f873a95d3 0x259c3ed4c698e66 0x319c4e087df0fc6 0x3fc21b496782ea) (w 0x31b618380fa98d7 0x31be1c38bad1151 0x22a607a82ef1151 0x235c49e4c71870e)) (q (w 0x6e463748d7812a 0x31ce2b38a2298df 0x31d63ff851b0fa9 0x81a4eec9dd16bd) (w 0x31de0b785850c5e 0x131a3b1c3ab0ec5 0x2d6a1d5c3ab0762 0x318c3ee4b5b8976)))))) (q (q (q (q (q (w 0x3d446b454f8a9e 0x2f0c4d34c7985de 0x1a0c4578b5e934f 0x2cd659a873c915f) (w 0x26a616189a91665 0xa3263dcc311079 0x1d2c2aa4c7d89ce 0x11be160846e98ff)) (q (w 0x320654a88db1452 0x6ca641c38713d9 0x13dc51d41b3845e 0x32162d98c6a9477) (w 0x321e3f185e90fbd 0x322641785e91055 0x322e40285e91001 0x32363a085e90e79))) (q (q (w 0x323e41385e91045 0x1bea648cc0d0e71 0xb52649c5e9079a 0x4ba64ac5b3175a) (w 0x320a097c5b301ea 0x325e1f1855108c2 0x2f3a63dcc6718f5 0x22443974c9985d2)) (q (w 0x179c2dc4c9b8e1a 0x1a022dcc9c10fbe 0x29da64ec24f037e 0x32741714a778306) (w 0x61c4f94c9d85ca 0x27764ee813893e7 0x1f943ee89c109a1 0x5ec3044c9f8a9e)))) (q (q (q (w 0x4140a782e08c13 0x60c53b81059106 0x1cec641873c829f 0x41c0824a778e86) (w 0x328616380ec820b 0xcaa0e2c1c50019 0x53e17c814f15ce 0x2b9e1d883a71209)) (q (w 0x328e1fb840316ad 0x1e5a086c10d0cdd 0x2d7439d44bf897e 0x93c113868096bb) (w 0x23bc0e68ba715d6 0x28a44854ca585f6 0x1f9428d88309217 0x32a63508a2e994f))) (q (q (w 0x10a422f82c51509 0x31b44e84a858d0e 0x5a636cba3124a 0xaf40334cab841e) (w 0x11ac26f882c80cf 0x111c079813f13ba 0x1cfc28381f503ce 0x38c03389d11006)) (q (w 0xf7c37c87e10bae 0x1c7440b89bd083e 0x1a1c41d8a8518da 0x26444e840678d9a) (w 0x8b44d88ba30656 0x19c0348077002e 0x175c54283df0df2 0x10a451840678fc2))))) (q (q (q (q (w 0x2a1607a82a4883f 0x9b455d82f704b5 0x11dc4de4c6d864e 0x22a622388a8995b) (w 0x2e92657c16f1095 0x15125d2c4291786 0x102658c4fb019e 0x19c5d28cb38aca)) (q (w 0x23164628416974b 0x19a25cc4b91461 0x8cc3b183471966 0x12e40718bc315ba) (w 0x10a40338ba517d6 0x63e013818e80cf 0x12e61ea853911a9 0x14e63068911086d))) (q (q (w 0x1d8e16182bd15d9 0xde61068379041d 0x2e961c38bc50fdd 0x27c609b89f1175d) (w 0x1dc25d7cbdb0dd5 0xaf45e2c6890bce 0x2d9c2714bdb8586 0x6e44504b67839a)) (q (w 0x248c3d148a1870e 0xefa659c2d11782 0x70c1064cb58106 0x3c409c4cb78442) (w 0x206040813a9973 0x4ee3a381f113dd 0x1d1e16082bb13a1 0x32ee07283fd0135)))) (q (q (q (w 0x32f604a88e50f75 0x41c172804b0249 0x41e250845e8097 0x2efc28b821d108d) (w 0x19940998912908f 0xef2099c5df0bb6 0x60c5b346658dae 0x41420041839652)) (q (w 0x1006462813c820b 0x1b5e27b8a3b1685 0x26a462c0ff05ad 0xe5251dc1ed03e6) (w 0x34c4a34b29874e 0x32fe0f3868e96cf 0x5a580cb011491 0xce45af498f931e))) (q (q (w 0x78c0ef82d69983 0x78e23e89bc83bf 0x2ea592cb2515d9 0x6bc07680eb0056) (w 0x2d6c11d82c7006a 0x27c43d7402b8976 0xe9446a403593f2 0x2f8c41440bb89ba)) (q (w 0x139446a89c081db 0xdc429a846b0fca 0x1f8c357859f0aca 0x1f6c2c186a70bc6) (w 0x164a0d7c7df10d6 0x1f8442786791866 0x8ee5f887e3116a 0x1de424c89f306b1))))))) (q (q (q (q (q (q (w 0x13c2163c86b107e 0x127c5d4852f083a 0x8ec33c855f0fb6 0x1d443e083c30fc2) (w 0x1f8c1f6833d0fa6 0x1f542d585e30d5e 0x3342f5423b97e2 0xe1433688eb082e)) (q (w 0x13444f68013008e 0x11841a483590952 0x27044f384991116 0x1abc11d89670fba) (w 0x6542f181a90d3e 0xf0c3f285ab10ce 0x1f7c3a887c10fae 0xfb419e87d30faa))) (q (q (w 0x6446438bf10fc6 0xd044bd87e08477 0x12ee4da859286e3 0x127c3ed86790fc1) (w 0x178c42786af0976 0x30b43f044bb916a 0x8ec1b884bb1636 0x6ac0ce81a3058e)) (q (w 0x1f7c22d83c30546 0x63419e872f12a6 0x8ee6438bf10fc6 0x8ee11d8a050319) (w 0x28cc2b48a3515b9 0x202c2d587e50fc2 0x124a163c7d5068a 0x1f821b8c9e706d2)))) (q (q (q (w 0x3a41b884bb88ce 0x1f824b3c83f0a9e 0xf841d683a51486 0x8ec0bd8b3d13ca) (w 0x153c41f877912ce 0x1e4a1d2c7d910d6 0x1a409e80d310a6 0x2d0a109c72f0426)) (q (w 0x327c26882e909ca 0x279410981b1059a 0x219c47087ab0fb2 0x1f7464381950d3e) (w 0x2b1c57487e48427 0x2e8415183291902 0x59c0c2817b0f26 0x3fc23084bb0426))) (q (q (w 0x228c3ea872f0f56 0x2c6c0ca88df116a 0x27241664213990e 0x1d7c0dc87e509ca) (w 0x12ec3ee475f9796 0x1a7c10980170ebe 0x2c6c3d5819501fe 0x321c39787d50fbe)) (q (w 0x22ec284421388c2 0x1d4a1d6c3ad0a16 0x2cf411d8b2b17ea 0x14d42688b930362) (w 0x1a7c1e187df0fb2 0x321c2f186af032a 0x14265f88953074a 0x142e4e082630fc9))))) (q (q (q (q (w 0x202c3ee83ad0a12 0x84c23087e108ce 0x1f4c5f8845b074a 0x139428543ad92a6) (w 0x2a8418d450988b6 0x134410a81b115d6 0x1a7c35785090a6a 0x202c3ee81950bc6)) (q (w 0xf0c64387df0fb2 0x116c1d2821308c2 0x1de44a987d317e2 0xcb2109c4bb075a) (w 0xdcc26481a712fa 0x164a109c21306e2 0x1c942ad85c31406 0x28cc5dd87530476))) (q (q (w 0x16ac05d87e50fc2 0x18044278b1b1016 0x254c29b86ab0d5a 0xf0c6438bf10faa) (w 0x1f6c24f83a508b6 0xdce3f187df0426 0x1f9405d888b0fb9 0x26c43a988bb03ea)) (q (w 0x2e4c59e823b0656 0xf0c5f889530fb2 0x84c3ed849f08b6 0xdcc10a87e30fbe) (w 0x2ec46f8ae8875b 0x7d446d81950fca 0xc6c3a98b1b11ba 0xb043ec832b1362)))) (q (q (q (w 0x8541d68779065a 0x321c5f8895306e6 0x9c0444373874a 0x79c4c881c9041a) (w 0x2a3c5638753135e 0xdcc1b3832b1362 0x28cc65240278426 0x180458d85ab0fca)) (q (w 0x9c10a85370d56 0x321c5f887d512a6 0x127c1d2845b0786 0xd9c3f187df0fb6) (w 0x9e109837308d6 0x95442381b1174d 0x16ac5ca88d90fca 0x1a9c31986b31636))) (q (q (w 0x5c5c98ad10a6e 0x1f544a986e9004e 0xe941e18c870e5e 0x1f8c3ef87db093e) (w 0x9e109837308d6 0x2e520e4c2c71635 0x6be0d7821518b6 0x83413081c30d1d)) (q (w 0x1f943bc821509e2 0x26cc0d785370326 0x14bc1a7816709ca 0x268435784870912) (w 0x8ec0e488b50bc6 0xf5c59e84c107da 0xd9c235802707b6 0x1f6c24f837308c2)))))) (q (q (q (q (q (w 0x116c22e83a50426 0x1f643a887c10786 0x1f8c3e989530fbe 0x2e82013cc8717e2) (w 0x2cdc3f24193972a 0x8543ea8b1b0b56 0x6145d08792835f 0x31e43f041c982ce)) (q (w 0x84e3d5870d088e 0xc3417b830b0fca 0xcac4d88a910ea6 0x2fc43ea8215035e) (w 0x1f9458d8212835f 0x1f5418682f70616 0x84c54887528427 0x165211dc32b1362))) (q (q (w 0x1f943be80b70836 0x12a425584e5025a 0x213c35785370a6a 0x1d443e088b50bc6) (w 0x117a130c2610546 0x26c01b80e1119e 0x2fc411d42c780c2 0x1704392423b990e)) (q (w 0xd3e2338a4f0892 0x1d4c22f81a712bd 0x119c3f28bbb069e 0x1f5458d880b0b56) (w 0x111c46b87e086e7 0x1eac56c87e50e1a 0xbd418483071636 0x8dc194875305d2)))) (q (q (q (w 0x8ec3ea8c8717e2 0x9821d2c23b0462 0x1f4c118875306e6 0xe943f081a312a6) (w 0x2fc43f187db0476 0x1f7c6438027035e 0x66402b8b288477 0x22da0ccc0cf1466)) (q (w 0x1f6422c845106b6 0x117c20c83ee84c3 0x56c0d580a486b7 0x98613084c3035a) (w 0xd6c22c84510892 0x16ac3f287e105f6 0x14dc35586011636 0x6bc11d847f093e))) (q (q (w 0x1f8c3ea89530fbe 0x6be0138c8717e2 0x112422c802704c1 0x8ee23f87e108a2) (w 0x85429582530b7d 0x65446f87e5087a 0x24ac2bc8b5684a7 0x5c0038b9507d6)) (q (w 0x11ac4828489020a 0x295446a8b2908c2 0x2fc44a9844f0896 0x1e41c7410588fe) (w 0x6c400b835f0406 0x118427089051086 0xf9421c89a506fe 0x326c59880f30fc2))))) (q (q (q (q (w 0x1f4c3ec87d70e1a 0xce424f843d0e5e 0x22fc45a89a110ce 0x2704273839f09ca) (w 0x16ac2f186af169a 0x1f7c5f88c870faa 0x41203cc7e50fc6 0x1e4227844b1376)) (q (w 0x94c5a684e51382 0x22d42f189a10d5e 0x127c11d87e50b56 0x1f8c3ea89530fbe) (w 0x1e60d78c8717e2 0x16fc3f084e5149d 0x16ac21e8c87184a 0x1e4a082c7d50fca))) (q (q (w 0x10dc56b80ef14ca 0x90414987928477 0x8ec1f1855516ae 0x14c42ad858b0b1a) (w 0x1f4c3ef89c10b72 0x8ee2d58c870fc6 0x139449d86df0949 0x1f8411d8a4f08ce)) (q (w 0x237c357810505d2 0x94c0d483391146 0x219c45a81950bc6 0x1f543ef87e50b56) (w 0x41621e8c8717e2 0xf9421c83850ca1 0x1f7443380930672 0x3cc3f0834f1016)))) (q (q (q (w 0x114445b870d06ba 0x1f5c03c87db020a 0x1f544a987d90f82 0x321c5f8872f0fa6) (w 0x1e621e81af011a 0x22dc3868c790fc9 0xe64328835d119e 0x24c21c87e107ca)) (q (w 0x1eac43380ff0672 0x1f5c21e80791636 0x1f544a987d90f82 0x321c5f8872f0fa6) (w 0x194a03cc1af011a 0x2d5c12087ab02da 0x1644064855b053a 0x213c1518793082a))) (q (q (w 0x22d44b5805b0352 0x254c217843110ce 0xf8c5f887e30e5e 0x4163ea87d30fc2) (w 0x16dc17485cd0fc9 0x1eac07f878b0ca6 0x156c14e8b570482 0x1e4c20a85910192)) (q (w 0x6a419c884f0546 0x219c45a896b00b6 0x1f841f1872f12a6 0x1e4a0b6c7d50fa6) (w 0x1f6406480d30396 0x16442ad89988397 0x72c20a88c90d72 0x202c2d587e51466)))))))) (q (q (q (q (q (q (q (w 0xd7c082816d1636 0x1f8c397836306ca 0x1f543e987e117e2 0x19441cb8106820b) (w 0x1f043eb83e5020a 0x2343e987d50fb2 0x41c27e8262820b 0x202c58d87d902db)) (q (w 0x94e3ea85ab0fca 0x3f41fc83f30125 0x19ac32b85eb06aa 0x3441af865107a6) (w 0x10642098411019a 0x6a4083845f072e 0x1e4082825310ce 0x1f043eb808d035e))) (q (q (w 0x254c3ef87d90ea2 0x1f8c39787d30faa 0x1e60138c8717e2 0x84c093826d0d01) (w 0xa8c3bc829d0652 0xd540238ba9108e 0xfcc47586570bd6 0x1f043eb80930876)) (q (w 0xf3c3ea87d90ea2 0x2b5c3c986e907a2 0x104c06880cd0192 0x178c45f83390e5e) (w 0x1f9419781ca820b 0x17ac475855d0fc2 0x3bc07f80fd0f56 0x1d443e087d7020a)))) (q (q (q (w 0xf441e787e30faa 0x33456b87930dd2 0x416397841301a2 0x5c0b38ad10409) (w 0xa8c2968ab1053e 0xfe442b85910fb6 0x178c45f88b5109e 0x1e4c3f18953020a)) (q (w 0x104c064872f15ae 0x72a082cbf10fa6 0x16ac3f287e10e4e 0x3243ea8b1b1016) (w 0x6bc0828866835f 0x254c56b84130f26 0x4165f8872f0fa6 0x202c2d5816d0fc9))) (q (q (w 0x6a44338b1b02db 0x2fc43ea89530fb2 0x904158829c8427 0xbec3d580ff0ca6) (w 0x1cbc3ea8a2705d2 0x23ac1b0888a84a7 0x289a130c5eb0cb6 0x11c131c2cd05d2)) (q (w 0x321421d843f04c2 0x1d443e087d701fe 0x98643383390e5e 0xe5c1308c650f55) (w 0x1f9464d845f0942 0x6bc433833904a6 0x1e4c06480cd01a2 0x2b5c2098411020a))))) (q (q (q (q (w 0x1f544a987d90426 0x28545f8872f0fa6 0x1eac07f8092820b 0x15ca0d7c7d51636) (w 0x8408e82fb1662 0xac45138c65065a 0x53c3bc421388b2 0xce43f08ad11936)) (q (w 0x1f942d5886712a2 0x202a0a7c72f0fb2 0x1af404982538332 0x1c34194832b01e6) (w 0x34c0a7845105f6 0x1f545be82130f26 0x2fc421e81af0fa6 0x29b20a7c9530e5e))) (q (q (w 0x1934049824101de 0x1f9415182c10b56 0x1e4c228817301a6 0x4fc5be82130e1a) (w 0x41421e81af029e 0x1f4c3ea89530fb2 0x4163748bf10e5e 0x8ec00b8bd30325)) (q (w 0x15ec3c982a3042a 0x5cc5de82f91902 0x10f43978b7d0426 0x228c43383390352) (w 0x1abc0ca88df116a 0x254c3f285ab0bc6 0xf8c22586cb17e2 0x9c03c81050fc2)))) (q (q (q (w 0x1f543e987df190e 0x1c3409f88ec829f 0x2384109814f0f26 0x254c3f285ab10ce) (w 0x1e43748bf10e5e 0x53e3ea87d3190e 0x34c35e82530261 0xbec3c983290656)) (q (w 0x4fc3e989530426 0x114438680f30dd2 0x2fc40a7872f0faa 0x2e20a7cc8700f2) (w 0x17408b811904d2 0x1ac2f5866d0c0a 0x4fc5548623002a 0x114445b870d06ba))) (q (q (w 0x1f643a887c10fae 0x10f43e983e707ca 0x1f5439787ab01fe 0x2c6c43388e10c16) (w 0x904326405d92a6 0x1e4c151855501a6 0x2a5451383290af6 0x235c38682e90896)) (q (w 0x3fc02e87e518f2 0x10f40a78b1b0f56 0x1ba45f8872f12a6 0x1e408287e107c6) (w 0x1f4c3ef8c87004e 0x32043bc405d8faa 0x1eac07f813d15a2 0x219c47087d50e5e)))))) (q (q (q (q (q (w 0x14a449940b99636 0x1d7c0d887791262 0x165c3ee8c9f0992 0x1e4c60687db147e) (w 0x2e406480d3081e 0x109c21086cb08c2 0xf8c3f187d908be 0x9c03c81050fc2)) (q (w 0x3fc02e87d30fbe 0x26843ea872f0f56 0x2c6c0ca869f116a 0x45e5f88953190e) (w 0x1c3408cc44718f1 0x1f845f887e5022e 0x1eac58d87d5190e 0x289c1558cbe822f))) (q (q (w 0x127c3ed8ab11266 0xc40786b504ce 0x32420587930ef2 0x29ec034801500d6) (w 0x4fc55486230efe 0x1cbc3ec87510f82 0x1f4c1f383e50dd2 0x219c47087ab0faa)) (q (w 0x254c58d88b5109e 0xc4413f40038b6a 0xaac2b58987017e 0x1d4c15a8a08802b) (w 0x1cbc0698793002a 0x29cc52987da802b 0x2e4037806b0692 0x115400a813d082a)))) (q (q (q (w 0x117c20c84a1072e 0x6a408b80030e1a 0x1eac43380ff11c2 0x1f643a887d71636) (w 0x2fc43f1872f12a6 0x1e408287e10dd2 0x1f4c3ef8c87004e 0x5ca001c05d0faa)) (q (w 0xb043a9401581be 0x4a2035cb7d02e6 0x1ac1808063002a 0x563ec845f0942) (w 0x2bd40a68991171d 0x9544df87791706 0x2aa43c9806915a2 0x238406480d30396))) (q (q (w 0x1ba409f88670262 0x1c340b6872f01e6 0x1f8402e8003002a 0x1f4c3ea89530fb2) (w 0x1e40138c8717e2 0x154c0bd800c8007 0x60c0298b871322 0x73423386e1151a)) (q (w 0x153c3ec87e1002b 0xc4358779107e 0x2a9c2798b6c80bb 0xcb41048a8c80c7) (w 0xa8c1208bf30016 0x2fc44a981c9052e 0x119c39787d301a6 0x2fbc635406b82ce))))) (q (q (q (q (w 0x6c4546406f8826 0x1e04120800b05b2 0x22ac03783e30ab2 0x18f431b81a90672) (w 0x1f84233806300d6 0x2fc43e9879301a6 0x20fc2a785d9004e 0x3fc001886b0ef2)) (q (w 0x1f54397805d0f56 0x61425d8062804f 0x153c41f8779004e 0x1f92001c00310d6) (w 0x2a0c19540278bce 0x153c233883e80bb 0x1ae162800280c7 0x842037c1c30445))) (q (q (w 0x7b43a940799566 0x1b342b3832d1352 0x1f840018be50852 0x2e140a9400380d6) (w 0x103c1e0406b84aa 0x22ea05cc89f027a 0x2e941de410588a2 0x10ec1c68972822f)) (q (w 0xd2c4888443087e 0x1b4c0ca887f06a6 0x49c44e414d870e 0x9ec1368554829f) (w 0x1d3c157814e82a7 0xd440a8416d8f66 0x243403480f30f6a 0x256c4c88709188e)))) (q (q (q (w 0x5b40e1830b03ea 0x3541f187bb02a6 0x1eb456a892f12a6 0x54604a87bf0f5e) (w 0x24341bf89d30265 0xc2c0fa895b188e 0x4ce04a87af0386 0xf741a88673082d)) (q (w 0x311c3da80c901e6 0xc1c5c0829d0e12 0x4cc0b682a904da 0x254c06a85df0bae) (w 0x1ebc3d68ad5125e 0x54417480950f7e 0x1d3a099c0950f76 0x54646d81270cfa))) (q (q (w 0xba409988af0f6d 0x3cc15987b912a6 0x311c06a87af0e12 0x1efc4978ad502a2) (w 0x4ce56a8a27012a 0x14bc220821f0741 0x19b424e84370e8a 0xd2c1c083891262)) (q (w 0x250c1de87b50692 0x1abc44d8c55077e 0x4d430686111222 0x17842ed85d70c2a) (w 0x2543d8874d0f52 0x4fc03a83cd01e6 0x203c46e874e826b 0x1d3a0b6c0c91812))))))) (q (q (q (w 0x1b945058b6b0c4a 0x4cc2da816d026a 0x1eb43d781510e12 0x2544978ad50f72) (w 0x4ce159895301aa 0xc9a09ac2af16c5 0x4d658f81350c36 0x2a3a0a8ca2716e5)) (q (w 0x2efc0a8869d0caa 0x5465b981330d62 0x25340bb80510111 0x1ac41138a05004a) (w 0x5ca012c15116e6 0x4d2028c1330d62 0x205a09ac16305ea 0x604514847d13f6))) (q (q (w 0x2c7c0128051026a 0x4cc5b986b102a2 0x25544948ca8804b 0x2f840c0868b0d6e) (w 0x5cc3ad85ab15e2 0x1c9440b4051804a 0x27420a8c47d068a 0x28a40a8816d95ba)) (w 0x5de041813c82a3 0x10ec09e83b9082d 0x307 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,270909244806653756441376290972276108620462227275857934),(1,1966158),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(10,8966176092744169513135),(11,11677450286),(12,12483739734),(13,139100704350294),(15,900812294585450633),(16,101167351955591),(18,63),(19,138547123069006),(21,9187564034976151478417),(26,86445058993837034822688790),(29,1049431081818857606),(30,8670987639222433071242),(31,133606435250206),(32,2040052),(37,990895284665163915),(38,2596440616365539814190241200594973),(40,3793266212225327708514082347663439),(44,73450951463264431780536494),(45,316949526353235657380768178207),(46,1139544862251368636),(49,133606770761839),(50,66498447197157976588845200),(51,16712081537),(53,8965959894120512315530),(55,1058442131310518414),(60,1026919682832384142),(62,122406174417886809864421391),(63,16617053865335653605904364094353457167),(64,2231218575475399152275542543351822),(66,842269899086766219),(67,1099011915446534356),(71,1135044011537260713),(72,12215238719),(73,2596450522304369823761299306692634),(74,516155),(80,3813882065799145179862286789995005869484949538),(82,7969948304130679472264),(90,9003105606937009897652),(91,2535600817311215543840439949131810),(92,583972063768460197102252216125010213027854),(93,129758144512209),(97,12282306695),(101,1094503917570801798),(103,129206173704365),(106,516126),(107,6863008500583537827867),(113,136905372663977),(116,1117024664621293736),(118,138553901146214),(123,11693407055853687609605208276125465695437935886367),(125,16711647413),(128,2596450522304369688620321378320398),(129,27203930368164196423786506),(130,16979959965),(131,125359091220684),(132,10470252679),(133,12483526811),(134,19607715401707689469509943051329724438),(139,827014676889079199337888210958),(140,4928942484120846370365938355101725),(142,121510531891336),(147,12282355881),(149,100617260703910),(150,139104060121269),(151,1022612225890252600466699935773),(152,2596450522304369688620871469711382),(153,1523775),(154,842274297670443183),(157,1121528813870252205),(166,784731264173390151623108669921538524129892449543648460831),(167,8412544060560386678956),(168,12081004712),(169,133604757184693),(170,14905419600110310195234),(171,99515601338502),(178,23757373539),(180,9335147005214604058805),(182,125356406571176),(185,12550865053),(186,15705358447),(187,86441110967258649601458198),(190,8892398125847945208020),(192,8412557569709464420508),(193,31608786724013025220750873899685824830026885054486),(197,819750800968704134),(198,131955691233424),(199,1035927981128999055),(202,15348267597156779409470),(203,51513710416552889898523691794812813326),(204,1139539910891806893),(207,9298212923638247186507),(212,3514711),(217,1085494517279613073),(219,1117027414004105365),(222,8929075414271926919334),(224,69823878608786598065922194),(226,8412557569709195894923),(233,837765199746654346),(234,1053937981860438154),(235,1053944578930204810),(236,1053944579064422538),(237,76472675504789025985822864),(239,11585104777371481120794),(241,134706349375697),(242,1053939631262097546),(251,138554573168781),(253,1139543212648169648),(254,34088149114895),(255,8966180598543021482157),(268,7261394826112782513242778978623526),(282,1085496716772614289),(291,138553901154415),(292,8412557571359201657000),(301,837769598330101906),(302,1089971177462849682),(303,132503232192542),(305,453124744506213887964929671194),(306,8486331036855090684078),(311,132505177284623),(316,851279846583746704),(318,15772475422),(321,136904701452471),(322,103916131229862),(324,86441553765684210439553055),(325,8892380107599735521449),(326,109411771653779054783848495),(327,9335174031210683621558),(329,11437373169657520209951),(338,32340979549718945017839630),(339,102265118662742),(342,1121521114201645228),(347,9335174024610325127337),(348,16242262127),(355,68916446396831225829630097),(357,16913350779),(358,316949526648482626907777875994),(359,623997044324487282064853745838),(360,16644980855),(361,6973711533059362496566),(362,11585104750433446281242),(363,11585104750433446215706),(373,247607957310063223079140941863),(374,623994626214584604382704558251),(386,1139514620849135674),(393,11585118278274758623261),(395,27202970889757340920266758),(396,1121524962492252266),(397,8412566580757278351528),(412,3514715),(423,1139544312159985885),(427,70730536080009972552138919),(435,15705358563),(437,16711639197),(440,127558852821201),(444,8597218666330316988586),(456,3724374190010358685525486784792619268230922306),(457,1139547061408850093),(461,1058470169796780186),(462,37783285803524144297918512),(465,129661279064764051601571852),(468,129207784546474),(469,74962293182703810289180872),(474,98967925956720),(494,8458366497383761163934009743867930),(500,1540295949585768470),(504,1117027414004367540),(506,14564352146),(508,36876702132791713634910270),(509,1085467577835462710),(510,125359158403281),(512,2393539759583294891704046590279694),(527,2040040),(529,614091710584585833374241325254),(538,819754100107386934),(553,133606769811486),(561,23757406307),(562,16242262243),(564,27808651491856696255627278),(565,16242229475),(566,136355079839911),(567,1433769),(568,13872528070710259392600),(576,174243349298274473371797157549224933711889),(584,128106460790951),(586,7969948288735503335560),(589,127008760971398),(592,15302598860),(594,2596457951153826611659595391402046),(595,1094503917571121322),(598,16913416315),(604,1085496718450770129),(606,8966158076141804273692),(607,128655075270710),(609,1117024664621465768),(610,1080992019110232232),(611,74962293209726508034818248),(612,1117024664621220008),(617,108202661326189092844003375),(619,15052993570294320398402),(628,153825742750172195952898288657786420150278),(629,16308363294),(634,9187573052623585460403),(640,1139547611231781084),(642,139104463233197),(643,1121528813870096557),(646,1135037413930541228),(647,1135039063399170220),(659,14942313105852063088706),(660,14564253839),(668,10588980588047464284186),(676,972878686729773192),(678,9039999098385983758502),(679,16108044399),(681,133605830926517),(688,102816686645402),(694,100059182391311),(695,846779544618852499),(696,1139547610761617589),(698,9150688575525389566132),(699,279798327893830694733579763729),(701,1135043461982617780),(721,1121515067156136117),(723,1876088),(733,9187577560622870315189),(753,15643415502336132235326),(757,14351864145614343323654),(758,132506722107567),(759,14647012050793696149510),(760,14315123789751604543522),(761,14942159955973048975366),(762,15089733908562725388294),(763,15435948079),(764,127246046980276953306030118),(765,272378244514438202784450207766),(766,86744486120295427716988942),(767,3547451),(768,15237587132714522099774),(771,1876079),(772,1121523314097250473),(777,124524082349806706056069180),(780,3350817),(782,15938563407515485061182),(783,3187043),(784,1139547611231617208),(786,16980041909),(787,11142315338119512449038),(788,37783101309046414865981457),(789,126456051982423),(791,11179303436498420744254),(793,21269940117222110271070761202089246734),(794,9187577560622870315190),(796,1085495068847669424),(797,129207784136843),(799,3547447),(800,72544183090859547539398686),(801,2744635),(802,842269349196734606),(803,1085496717980688557),(804,130307833077937),(805,8966176092741149466758),(806,2596450522304369688634067220054038),(807,1121523315976634537),(809,316949526648482626907777941530),(812,76473708765686172980248776),(814,1035926881885814886),(815,131953878589552),(816,1058448728716075162),(818,12802535827099206893582),(819,10551929453568162258958),(822,2028466291749516060052333485178886),(823,86441110967258649668608022),(824,12416548918),(826,9334989360532122624079),(828,1094503917638443208),(830,12282405021),(831,1121529914053157077),(832,1026919683100868776),(833,14020088508102268911676),(834,100949254004974105169363023),(835,16980582641),(836,1080962878159519856),(837,810742502202245148),(839,1026919682631098536),(840,1103507265045233832),(841,76473450479738993235148974),(842,129205167038618),(845,16242262139),(847,3416427),(848,12802616914984861286462),(850,1058448728514674830),(851,21270122686145945190466385291262689327),(852,1116991675178483832),(855,3481969),(859,1053941280395296874),(861,74962256293718160435437736),(863,41875712499088502384089682609608974362),(864,122408203798455938494070850),(866,10551929453568162258970),(867,1139544861915775181),(869,9298276039463033012434),(870,2039996),(871,792729753094414482),(872,102816753746044),(873,1427413770109361527243751217473391537794039839),(874,2231263150686984742230787879026705),(875,9335137998015148032176),(880,1094503917571096746),(897,1135039612953878729),(898,114852675792881974466011165),(914,134156727894228),(930,111225898279992691517685777),(931,16241860780),(933,102266796662930),(935,837768498281513018),(937,98967590600782),(938,38690127697123120131727374),(939,98967590600790),(941,98967590600794),(945,9187505471139035340972),(947,9298244509318174605513),(949,1121531013027561648),(950,8633923006042299809964),(952,1135006073687965820),(954,38690238400125353480118301),(959,86441553801713007995387935),(960,8966135548799832473746),(961,851282596369686674),(962,1139542659670909103),(966,122407096840658888262115334),(1012,8707921674059747000488),(1037,896305464738879200475201789994),(1055,16108011631),(1056,1085496718383546573),(1057,108203325463028289376108614),(1058,131956831797359),(1059,11142342353119804121105),(1060,3383655),(1061,2393596696664114799487050347364366),(1062,108505150873358752861700110),(1064,1094503917638443206),(1065,74962256307231708298010799),(1066,8486339999518284832795),(1068,86441110967250403264249873),(1069,3481959),(1070,74962256293719262832951494),(1071,3023183),(1072,13614273654228081557566),(1073,3547423),(1074,747749032988717620942231429162),(1075,15790989454925808648254),(1076,10589007626139715092542),(1077,16107036719),(1078,9187577558973266985127),(1079,1035944476689227950),(1080,15704998011),(1081,15436030071),(1082,16644882551),(1083,10551947470165694996494),(1084,16174743697),(1085,16644489335),(1086,126456051998839),(1087,316948317316753594907674402878),(1088,747772005198944158732723142670),(1089,1094477525801844870),(1090,26296202859679909463449614),(1091,2028466290842674116885172300431366),(1092,1062978716085379211),(1093,37783285803524145908678718),(1094,2231218575475399152275542543384590),(1095,9298240006267967209642),(1096,12765709898993713274909),(1097,1139543212648366288),(1098,112163810771143),(1099,16174743727),(1100,842259452384034902),(1101,3481935),(1102,8412544060560386654376),(1103,3514703),(1104,2170443156859309931684232843091982),(1105,3449143),(1106,1099011912359174291),(1107,16912957563),(1108,4612095886679368613917),(1109,3416379),(1110,1080949679992332315),(1112,1135009373028253852),(1113,27203930336646697224339496),(1114,15495841549746455822398),(1115,139103523545288),(1116,26599578080272879938953242),(1117,16980345005),(1118,126456320352314),(1119,3481903),(1120,16980418780),(1121,3449175),(1122,94905178255162930744344607),(1123,255041945181199821217651351566),(1125,138555109113975),(1126,13392912725343566938174),(1127,125359158263965),(1128,12214788126),(1129,819735405792378934),(1130,129758144512204),(1132,3547439),(1133,11745468573),(1134,16979976365),(1135,3416445),(1136,3514655),(1137,12802319627925592424462),(1138,12550848575),(1139,102816485294234),(1140,466993),(1141,14315123807345938333762),(1142,86441553801710807428620317),(1143,16980418748),(1144,9150670557827942441133),(1145,136351925067834),(1146,16643973150),(1147,14564114551),(1148,9298276039463032750258),(1149,16107036702),(1150,9335169527061367193780),(1151,133606032556210),(1152,139100771729562),(1153,103366643826827),(1154,1062978718233223343),(1155,12483256350),(1156,62128178995217),(1157,76473745663674068514472104),(1158,1094504467595583658),(1159,9298240006267967611082),(1160,3416411),(1161,2474746153303426691882579531448342),(1162,138547123134494),(1163,1135004421198839854),(1164,8560329705972183711912),(1165,2231263150686837168278198202613777),(1166,1121524407836917846),(1167,1085494517078286505),(1168,138555110105300),(1169,2039991),(1170,16174653597),(1171,16980517037),(1172,16644874359),(1174,12483674158),(1178,15435948062),(1179,15704383518),(1180,886401642488316187993707167782),(1181,133605831188693),(1182,330784038566516350809177764173717298446362),(1183,15435948118),(1184,133605831123122),(1186,70126220951324129169359015),(1187,272361317486784133336708333582),(1188,316946806196426601916638249030),(1189,9150670557827942449320),(1191,91280430280468210943123470),(1192,2596450522304369688620871469678606),(1193,639039),(1195,9150639029324163661929),(1196,100061598179351),(1197,129206173802669),(1198,1135039063399211180),(1199,127558852821209),(1200,103366375415984),(1201,76171219020309195453202601),(1202,1035927975893524519),(1204,9298010295746184970396),(1205,2596450523211359417449391061450808),(1206,9298244509318241452204),(1207,102816753819802),(1208,750227330918927611300604690479),(1210,9150639005139001606187),(1211,1121528813668868272),(1212,6936818046012461826194),(1214,127008761127081),(1215,1121529913448792245),(1216,108202698242195238399959087),(1217,9298276039463033086162),(1218,129207784038539),(1219,139102986346675),(1220,1139543212648267957),(1221,12550856885),(1222,3481963),(1223,430835778616378462887769235482),(1224,103915594293390),(1225,131957099815024),(1226,2039984),(1227,138554572234864),(1228,139104597278907),(1229,76171292834334579537576138),(1230,819754099772031030),(1231,119309226336310),(1232,3449191),(1233,136904500256972),(1235,9187577558973267247304),(1236,16711876777),(1237,15906242733),(1238,128452869835063674763034666),(1239,138554573168849),(1240,1482928),(1241,139104530301141),(1243,2028404386284037923462673126735878),(1244,67962582269071984779177599206112215050),(1246,132506453704913),(1249,1094477526070542490),(1250,102815948423322),(1251,1507501),(1253,139102986404021),(1254,15436529783),(1255,14564253830),(1256,133052987965608),(1258,1094477526137757862),(1259,136905573990569),(1260,101716906573910),(1261,1094498968359362743),(1262,2170445636063934506370168323784718),(1263,16617195862012337906097615151594356742),(1264,136354877857822),(1265,11611119761),(1266,127007620407462),(1267,127558852821192),(1268,2028466291749552967052931537059858),(1269,133605831155925),(1270,13356005721448725102666),(1271,1121528813870252208),(1274,1058449279075868826),(1275,134702725243050),(1278,1441849),(1279,15637807273),(1280,16174776489),(1281,1540153),(1282,12349415569),(1283,1080965077316993168),(1284,16980050077),(1285,12282306705),(1286,16174735529),(1287,16174768301),(1288,14027415690),(1289,133605830647955),(1291,9298244509318241558704),(1292,16174940333),(1293,1058444880022667402),(1294,1925349),(1295,108203325476542386793103430),(1296,14765719633),(1297,1121530463808970968),(1298,132506990731433),(1299,1540279),(1300,124806650757288),(1301,114856992344515369245573180),(1302,72846451542859436610936974),(1303,104576695564619044209549341),(1304,16712007896),(1307,16174776465),(1308,614091710584585833374241366214),(1309,936852637952909448),(1310,132506722107537),(1311,623996742166823858302160109778),(1312,6937411064062484277705970576605191),(1313,1094504467595583690),(1314,127008761258150),(1315,819750801304248454),(1316,8929070911221921120426),(1317,1135043461982617789),(1318,136126905264829674339568550660943521112070),(1319,1094504467595583709),(1320,1089975025887764626),(1323,16617195854583186365523331486006337542),(1324,842273747780214938),(1325,1135041812513849533),(1326,1094477525197996179),(1327,9335137998015416795348),(1328,1026919682966642856),(1329,139104597278893),(1330,1094478076094898330),(1331,1121529911972421813),(1332,128452722261108885795127366),(1333,1026919682631073959),(1335,16175112368),(1336,279806791001833873330267201553),(1338,136904701575337),(1339,896344759624742092240539213854),(1340,1139544311153000629),(1342,1085492316847087784),(1343,1094503917571219669),(1344,16175136941),(1345,9335151511563211866289),(1346,264946673683342639256731623438),(1347,1085463729074946190),(1348,12766200791903456444442),(1349,1044962122311000233),(1350,129207784259722),(1351,1441961),(1352,1384593),(1353,1540277),(1354,1482909),(1355,1135033558256771143),(1356,12349513885),(1357,851280396406726710),(1358,1026941675816779921),(1359,1121529913046163637),(1360,1040428282691272873),(1361,851283146125410358),(1362,103366643761299),(1363,9150666051479267508390),(1364,86441553689108172293513230),(1365,108505815185859775874834502),(1366,9298276032309361516649),(1367,16175112400),(1369,1026919682966675598),(1370,8523413684433464967302),(1371,12617916585),(1372,129206173147179),(1373,6789212565475876470904),(1374,2596450522304369688629668636606502),(1375,76171182131347188388020378),(1376,127008760782983),(1377,1121528813870399654),(1378,132502963167313),(1380,15503999145),(1381,1121528814205796553),(1382,136355146326136),(1383,132503433478190),(1384,9664061455),(1385,1080943078694838302),(1387,12617969311018801094687),(1389,1080966175620202523),(1390,1094500065857601704),(1391,12214788186),(1392,8892389116999019921579),(1393,827016490277817638926735196174),(1394,133052786663440),(1395,1058467422225785007),(1397,846779546095444138),(1398,8412526042313250930856),(1399,1085496717980590253),(1400,98967590600734),(1401,1121523863249158325),(1403,1053969871388852390),(1404,102816283992218),(1405,12617965749),(1406,1094503917571063974),(1407,1094503917638443174),(1408,8929070911222122463402),(1409,101716571013289),(1410,76473487157030168680571050),(1411,14832787602),(1412,1139539913509134509),(1413,1139539913509036205),(1414,8855491099955487432747),(1415,12322906976431257542726),(1416,100949364703452945466384398),(1417,100067235774527),(1418,1139547611231781052),(1419,12550865077),(1420,2028466291749516073564784185065478),(1422,626471413208682846405227020459),(1424,126449676247070),(1425,828759649557856404),(1426,68915597824085837187743886),(1427,819754099772031039),(1429,12550840490),(1430,1058470170803527855),(1431,68915745429568572125208746),(1432,138553297805468),(1433,16711549097),(1434,1080992561818869790),(1435,16980074672),(1436,792729753027223687),(1437,788210208870621214),(1438,125358554357905),(1439,133050571563089),(1440,111225898279992691584794671),(1442,16912441374),(1443,121509457649694),(1444,579425760714622238660811366566),(1445,1053944579802652841),(1447,972888030498160785),(1448,139100771778736),(1449,1139543212648317132),(1450,1121528814205984944),(1451,1099011913835569335),(1452,8633918501343362138284),(1454,128648162664478),(1455,12765628834750780792858),(1456,1117024664621359272),(1458,1094503917571219657),(1459,2231280474593020521624332713320462),(1460,9187573052624927580329),(1461,16979959953),(1463,1058449279075877039),(1464,116562394153159),(1466,102816686415902),(1467,76171477315282263801692328),(1468,56221839824645732097507474),(1469,896317493198766215),(1470,1532085),(1471,133606165790750),(1472,1040432681274720431),(1476,15503015966),(1477,9298240006267967250602),(1478,102258474082319),(1480,8855265918329013059728),(1483,747786514375139103323181146126),(1484,85765866643483),(1485,329424238894743278413679518577639916036110),(1486,75264524642109965081100456),(1487,1139547611231748280),(1488,11437373169657520111647),(1489,16712081577),(1491,139100771729578),(1493,133050571022351),(1494,85768014356507),(1495,79170608947215),(1496,827014675118191768261771051022),(1497,2231290379322260624283360104275985),(1498,100949364577342809379823647),(1499,100949106358957323512569887),(1500,309520677302469789538792636433),(1501,1139544311555645621),(1502,12550799517),(1504,16241319991),(1505,16711983320),(1506,9298239976027773534337),(1507,1067478468093370536),(1508,15704383535),(1509,109412398870107956040917039),(1510,837769598330101899),(1511,12617900177),(1512,12322888959833724805134),(1513,1099011915513651410),(1514,86440483710397902728937489),(1515,138548129783824),(1516,264946673646399610962649014289),(1517,9298280541410641150081),(1518,8744598960837414461610),(1519,27112816739),(1522,16712106168),(1523,9187573055923462897873),(1524,72846451650961772264423600),(1525,136905506881717),(1526,132506990280849),(1529,133605830836370),(1530,12550774929),(1531,11812569174),(1532,11812446294),(1533,97318524026966),(1534,103915124400214),(1535,11745337430),(1536,132506453467293),(1537,16241868923),(1538,1139547611231649980),(1539,302075505649831975439258796046),(1540,2072757),(1541,21270122678718303810871297096793931793),(1542,13208413754460270772294),(1543,8855473044873370263623),(1544,9335079424828491792552),(1545,1094503917571096749),(1546,1540145),(1547,136349106495504),(1548,1116991675178483831),(1549,16711491729),(1550,133597777149982),(1551,16643973210),(1552,136349911801884),(1553,136355548946544),(1555,1135009369000501275),(1556,837748697608708112),(1557,9298212957725321977899),(1559,10552375305533225426966),(1560,138554572284025),(1562,1135039612953878697),(1563,14564253847),(1564,837701418608730139),(1565,12349448349),(1566,69520208325863988654358696),(1567,21270183535852147602728917345766178878),(1568,128650981597290),(1569,102264246067216),(1570,1134992876326314011),(1572,1932177291519066159),(1573,10552672603039532548143),(1574,1116996623987441784),(1575,133053592068264),(1576,133052451061917),(1577,1035877398157582407),(1578,100949475365900790123339790),(1579,188024407744534),(1580,12766281934764289785882),(1581,1499312),(1582,76171182140359338062487722),(1583,1040456870329155752),(1584,16309330146),(1585,131957099716687),(1586,12550856861),(1587,136355549028477),(1588,70726883345414015433555998),(1590,55617303123356873911320696),(1591,386269634417324117662334672943),(1592,309517351981630540618521722909),(1593,9187573055923462799541),(1594,15704383578),(1595,2596450519886259794987226644168718),(1597,138555110064257),(1598,896306371543924372040243961903),(1599,9003105598140916875410),(1600,15235145885),(1601,109412398870107956041179215),(1604,1117024664687747178),(1605,136355549028442),(1606,136355549028382),(1607,1117024664419311718),(1608,108207346902780901425987614),(1609,9150233649832362909775),(1610,11585257889863274291250),(1611,7342836464707931695615793362001999),(1612,11745239101),(1614,73450656103665879947215002),(1616,1121515065813663880),(1617,1094496219781619895),(1618,9335147005211651203244),(1619,138554169589871),(1621,792727002435534894),(1622,132506386596049),(1623,2393596711171409115816885468971022),(1624,1085496716772851885),(1625,1982583),(1626,100949364581849157786263583),(1627,129204361732262),(1628,86440483764441098257408014),(1629,564567457559596648879363293320),(1630,16241836095),(1632,15827788350986566361114)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eec16b8ab90b7d 0xdfc5138b7d05d2 0x111c5178439105a 0x16ac33e871d01e6) (w 0x26c457280168327 0x23b409e813f0106 0x1c720d7c0d301e6 0x64c3d181af152a)) (q (w 0x22ac48888df11c2 0x32cc3f9819510ce 0x64e2d5802502a2 0x53438b84bd0aa5) (w 0x1c0438983510652 0x6544888891082e 0x9443381a918ae 0xf8c0a9414d8b56))) (q (q (w 0xb8a0a6c14d0652 0x1eb4174890300d6 0x111c2d58119127a 0x81410a896080d7) (w 0x18441ee88bf05d2 0x5c041813d0c1a 0x3cc03588731702 0xa6c0b3829d0192)) (q (w 0x19f438784470496 0xaa449187f50bca 0x24fc5c0801680d7 0x18943fb41af8a46) (w 0xaa412581af00d6 0x66c0de406b8fe6 0xcb4194875705f2 0x4fc60541af9876)))) (q (q (q (w 0x211c55c85348393 0x72e1e68515043a 0x1fbc0e58bff002d 0xf341de837f070e) (w 0xcb20e5c51500ea 0x7341168aeb165e 0x14fc247820c8427 0x1cc45d78138843f)) (q (w 0x8ee547831a8447 0x64129c23d18b5 0x8f45fa8bf684c3 0x1ac3f3426184c2) (w 0x6415880031162 0x6c39887ad012a 0x2df400dc261054e 0x1ac548875680d7))) (q (q (w 0x178a00dc01b17ea 0x30c5fe406b935a 0x24343f64261944e 0x2ee42d587ef0eaa) (w 0x4143f887f718f6 0x2c043ab81f10466 0xdac160887b14c2 0x1e5400c817305f2)) (q (w 0x943bd821504c2 0x1d45ff8a9517f2 0x1fac39887e70fa6 0x1cc2130c01b0dd6) (w 0x1bac130870f027e 0x298417242618036 0x5cc17c88990346 0x192c3f642678fd6))))) (q (q (q (q (w 0xf3415286a70fde 0x2ff40d787f50bd2 0xac449187f105d2 0x16cc07f8c01144e) (w 0x148c13387ad0032 0x2a545fc877b042a 0x4fc03a870f17fe 0x9439887e70fa6)) (q (w 0x98400d86eb0fd6 0x6be16081728037 0x31a130c4b30a8d 0xbe417240c7880a) (w 0x9a61398af284cf 0x139c3fb83031629 0x15c43ab427f89ca 0x1394273827f0fee))) (q (q (w 0xbdc1108aea84ff 0xaf44bf4297837e 0xa601483588537 0x182453a852900f1) (w 0x1fac14b875702f6 0x21ec47b8a3080f3 0xbd417b8756854f 0x2fac05983f48557)) (q (w 0x1fac03c8c9d14ce 0x6c11142b38556 0x1cc215acbf50bbe 0xb940d882030106) (w 0x5c2ee82b501de 0xacc07d87570bbe 0x236443187d30556 0x247413f85310d66)))) (q (q (q (w 0x174c153849d096e 0x161443d89cd0bba 0x9fe00c87951782 0x12d40e384a7068d) (w 0x1e43f589190eae 0x18d42b28019153e 0x9fc3f789cd08ce 0xa9e43d87951782)) (q (w 0xad625b895f14e9 0x9fc3f78467054e 0x1e545e0887b139a 0x9fc10a8b3284ff) (w 0xacc4e642a790f6 0x643ca8bc110f6 0x2fd437542d9854e 0x9fc00c821d0603))) (q (q (w 0xc0e2ef82d9002e 0xb842a5845d1445 0x2d544f78507178e 0x1d5c18187f1173a) (w 0x2f0443d89cd0fd6 0x9fc10a80190f2a 0xc9a16cc2d9054e 0xa9c16c82ab057a)) (q (w 0x6443d827f042a 0x15415981d484ff 0x93c0af82e305c2 0x640ad8a9f08ce) (w 0x62153c01905ea 0x7fa159c2a700f2 0x119c15a875703ea 0x179c300861283ff)))))) (q (q (q (q (q (w 0x156c16cc5a909ce 0xb0c17d85a10fee 0xbdc3ab84b705d2 0x1dec28b81ff0fde) (w 0x6413f82b31626 0x119c15a41ff854e 0x1bac5dc87d28567 0x1fdc10a82370fde)) (q (w 0x2e7c1938b130566 0x9fc25b82c300f2 0xace0ff82a70032 0xad63e98bb90601) (w 0x2c4c13f8019182a 0x1fdc2b1805c8587 0x7fc29287ef0586 0x17615382b30eae))) (q (q (w 0x2a945c5859b18d9 0x71c31a891905c2 0x6402e8467051e 0x1d5c0ff85890a4a) (w 0xa9c03c82a70566 0x2d643ab405d8032 0x2f3c1958329046e 0x1f9a03cc7ef056a)) (q (w 0xbe4341870f088e 0x1bac03c81ff85d2 0x180436187d31772 0x1fbc2d485110bd2) (w 0x180436181fe80f3 0x1fbc2d485110bd2 0x6413f805d0fea 0x1fd403c82150656)))) (q (q (q (w 0x239400c827f00ba 0x6203cc0190fee 0x133442342a791ca 0x1abc45f88670a6a) (w 0x874288861111c2 0xf342d787d48567 0x88c47082b310ce 0x1bac3bd80ef0e62)) (q (w 0x29845fa88dd05ca 0x2a0c0d182770eae 0x6c17d832b0652 0x17a400c827f0fd6) (w 0x1fbc288805d0fea 0x1762928079054e 0xe6c02b84a70729 0x2b243ab8c13038e))) (q (q (w 0x2cc1f5407988ce 0xb8c2ac89410567 0x1e415ac24f0aa6 0x17600c805d08ce) (w 0x1e60fa81f116dd 0x640e68ca5111d 0xb0419342c38a4a 0x6430086c303fe)) (q (w 0x23942f385a904fe 0x89c3f685130032 0xb0c3f787f700ba 0xb045a841ff82b2) (w 0x7fe11381ff0032 0x63e107818f0419 0xad40ff82970ead 0xa5c00c41ff8032))))) (q (q (q (q (w 0x93c17a82e08587 0xc0e00c81cd0603 0xc0c11382c30ead 0xb0e02e81ff06ce) (w 0x3bc3f384471279 0x73457582e90cc2 0xc462d587e68607 0x144c244885b0bc6)) (q (w 0x2264387431b8bce 0x21b42a586610606 0x179c18d849f0fea 0x11843f685130a4a) (w 0xd9c0e6820d02ce 0xc0c65287f68607 0x8340bc819d04fe 0x734161818f02b2))) (q (q (w 0x17400c81ff06ce 0xca20bcc01911ca 0x7fe19682370556 0x83600c877b175e) (w 0x1f9a0ffc1ff0031 0x81431888e11552 0x145c1068b1302de 0x1dec0ff86eb043a)) (q (w 0x7fe39887950036 0x640ff81730e1d 0x1fb402e87f282e7 0x2fd4368417382e6) (w 0x2c040f588fc83ff 0x8744848632841b 0x1bac5d785e9093e 0x145c16281ff0fea)))) (q (q (q (w 0x1743f6816f0b6a 0x5cc3bd8b130f2a 0x83436841ff8032 0x5cc0ff82c50576) (w 0x7fe00c82fb0b6a 0x2c4c13f8c151579 0x1fdc2f3877b0a2e 0xaec4ec420d83fe)) (q (w 0x18b42fc82e08587 0x2fd410a8baf040a 0x1e543bd85170656 0x641518b1304fe) (w 0x1fba181c1730586 0x6c40e3820d0b52 0x7fc3fb80190606 0xcaa0ffc1730586))) (q (q (w 0x1fb402e8b0114c2 0xaec16081ff02de 0x5cc3bd87eb0f2a 0xbdc161405d8032) (w 0x1760b9801900ba 0x17602e81790fe5 0x84424b83690051 0x5ce259817b04c2)) (q (w 0x5e62a18bdd12d9 0xef40ffc89f10cd 0x1d5c15580fa841b 0x17943fa8a0f1746) (w 0xbec500875681f7 0x98602e87f10032 0x1743f88a0f0031 0x15544528b068587))))))) (q (q (q (q (q (q (w 0x984127856b1332 0x643f982fb0586 0x16bc1c3806a84c3 0x8e44ff406b8a36) (w 0x6402e87f10556 0x191a181c32b0587 0x14743f687ef08ce 0xc4455e431b8a42)) (q (w 0xad2197c52102de 0x6c419787ed08ce 0x1d5c12782e10eda 0x9fc3ca81f90466) (w 0x9843fb80fb0fe6 0xb0c00c805d0fe2 0xc0c0d38215054e 0xb0c11680168587))) (q (q (w 0x1743f882a70606 0xb0e02e8bfa854f 0xaac3ab824f0ed9 0x1743f882390466) (w 0xc0e16180190fe6 0xcbc3f684671231 0x1d5c12782e10362 0x1e5411c82330556)) (q (w 0x1fdc07d87f304fe 0x6402e87f104c2 0x1dec5898215054e 0x2192155c3030586) (w 0x27f414842c38a42 0x1f9c2d5861d0c7e 0x5bc290831d01f6 0x1743f8827f0482)))) (q (q (q (w 0xaac13087f70032 0x2ebc10343038f2a 0x88a197c2e70362 0x218c197822381de) (w 0xef2197c01b11b2 0xc4430e435586fe 0xc4607d808d065e 0xc4437583df1479)) (q (w 0x98413f83030fee 0xa9c00c805d0fe2 0x1e540b78521063a 0x218c11182e48607) (w 0x7d43f785a90c3a 0x6c18d81eb09f6 0x9843fb80fb04fe 0x1fcc3ca831d0032))) (q (q (w 0xa9c02e87f10a86 0xdc207dc08d0556 0x151c07d896d08ce 0xa9c15583030fda) (w 0x1743f887f304c2 0x3ec1ef86ea81f7 0xa9c02e87f10a8e 0xbb40bc40fb8556)) (q (w 0x5e43f5821282f3 0x1fc41558261054e 0x6407d877b00ba 0x8444f280288033) (w 0xa65768357123e 0x1763998c7512a1 0x4f207dc9150e81 0x1e3a111c73312b2))))) (q (q (q (q (w 0xcb2130c09511ca 0x1a1213fcb6b0ce2 0x135a153c5af03fe 0x2982155c3c9078a) (w 0xbb619583290346 0x1a3a181c66d0821 0xcb44d88991033a 0x8ac5e7820f0422)) (q (w 0x1d404186f70f0e 0x1cf43ef80691026 0x200445684388623 0x68c344431b887a) (w 0x1734194832b04ee 0x9de228830f020a 0x34c37b83b504fd 0x9fe09c813d027e))) (q (q (w 0x118c2c784871045 0x20cc30f8415069e 0x2c641f288eb01a2 0x10dc1db83991912) (w 0x230c4d0831b16be 0x9fc306860f1222 0x2004456835d1812 0x1d943e5843d116e)) (q (w 0x174c2e888131022 0x20d418885d70baa 0xc6e63d82770e36 0x152c23382650f41) (w 0xb5417586590d8e 0x6c43dc8b0d0752 0x223410282e905f6 0x8543c38329027e)))) (q (q (q (w 0xb0445588bf0dee 0x18445488a8f08de 0x22b413f86890c1a 0x108425084271176) (w 0x1c6c18d845f1812 0x20443e58c7b04ee 0x175c2ea85d11026 0x9961e183110fbe)) (q (w 0x1b3421485c508bd 0x26a40b642778082 0x1b3421489c704f6 0x99440982c50082) (w 0x2a320b6c7f10e7a 0xbcc2f8426588ce 0x233426a427f85e2 0xbc6320874285ab))) (q (q (w 0x1ee2179cb7d0301 0x219a188c80101fe 0x2a8218dc5e70a26 0xaa409a432f8452) (w 0x20cc0338838826b 0x3521a7c5e70bca 0x2ac2b7435b863e 0x8cc11c89d08157)) (q (w 0x7ec0d3889286bf 0xd8e039888c86c3 0xcac19481990e8d 0x12b434d8c0305f6) (w 0x17344fb8a4886cb 0x27604e85f486e7 0x19621c2c40701c9 0x134a1c6c421084e)))))) (q (q (q (q (q (w 0x17642ed8083109a 0x257405d438f82de 0x20ac4ee88008733 0x18ec55f439b8e7a) (w 0x73426f41d183a2 0xe861168a6e873f 0x1c721d2c93b0e49 0x92e120824b0626)) (q (w 0x22a2189c86910ed 0x137c26e81b106fe 0x5845f3813a875b 0xede1e683be876b) (w 0xee60ce896f0d1d 0x5fc247897f1451 0x8ac19642ad855a 0x21d449189cc879f))) (q (q (w 0x4061ad810087a3 0x281a1adc28111c9 0x1aa21e9c32d0336 0x2dac1f7c6890bd2) (w 0xfce63d8a0b0c4a 0xca2013c0270fbd 0x1dc21fac2a9050a 0x101e35484058bca)) (q (w 0xd8a1a7c34f1075 0x2f643f7436381e2 0x1f8a205c7310dd6 0x248c1ee84118bca) (w 0xbbc22387e10496 0x183445586250fca 0x19f4386813f1972 0x5c374875315a2)))) (q (q (q (w 0x8b4119823d0472 0x1eac3ea80ff18b6 0x92e00189530e5e 0xf7617a84051899) (w 0x25e2202c40715f6 0xaa417a829d0156 0x92c3ec87530492 0x92c0018a0d141e)) (q (w 0x1d0c47a839c8157 0x28a447f424996fe 0x270c0f383b90497 0x2994139819d04aa) (w 0xa8612a829d0542 0x18e21dcc15f1609 0x8bc2a3428b8516 0x110623d8bc6885f))) (q (q (w 0x1e12125c24b0d1d 0x1540f282ed045a 0x2e9c19588ef05c6 0xbb202ac87105f6) (w 0x79619482e10576 0x25da22ac3411081 0xc84337447b867e 0x123e2918cb48913)) (q (w 0x2ed2161c31d0585 0x14541db44978a46 0x129e29085fa876f 0x3182256c5131271) (w 0xd0c36344b788ee 0x12f62d7881a8977 0xe7a260c44718e1 0xbec1ee407980f2))))) (q (q (q (q (w 0xf7655784c6873f 0x2232266c83f15c5 0x148463b44d58642 0xeae19d83aa89e3) (w 0x202279c0951141 0x161465740818642 0xe36214838c8643 0x1a9a284c5e7187d)) (q (w 0xc7c086450b8bd2 0x14a606a8c68821b 0xa9a0b9c22902e5 0x6c20542a78a36) (w 0x120604a84808817 0x2e6a08cc5ab0231 0x58416345318592 0x2862c180a0858f))) (q (q (w 0x2a1a000c0950001 0x15760e184fb1112 0x31ea2b7c1cd041d 0x15f4256457197b6) (w 0x12f628d84bc895b 0xeaa278c31d09e1 0x148419043438686 0xb6628882d88643)) (q (w 0x142a1d5c5110a11 0x160c15345098a2e 0x142e04a8530854f 0xb82000c0ff0001) (w 0x22298c2f705da 0x20822b9c2c10576 0x16c43d445798b5e 0x154165457d8f92)))) (q (q (q (w 0x162654a82ec80ab 0x101a2c5cc3d1161 0xca419582a90466 0x324c0b6458d98f6) (w 0x1c7c07887bc82db 0x1bda2c7cadb0bd2 0x12f22c8c6fb0bd2 0x17944034485890a)) (q (w 0x179437d4595900a 0x314c3f345978dfa 0x2b7208bc117077e 0xd860fd83610466) (w 0x2b3a2d8c30914f1 0x16de2cb8591124e 0x2f3c1f98991159d 0x20c03a80170b6e))) (q (q (w 0x16de2eb80690156 0x2644d881f315e1 0x16e61ef823d146e 0x422e0c3f31416) (w 0x2b3c03b85970c4a 0x1a42db85c10156 0x2a1c00b45c5941a 0x165c2c6807703ce)) (q (w 0x2ac50685c5124e 0x1a42db85c10bae 0x49c46e83ee8b8b 0x31ec03b8625002e) (w 0x16dc2e085c50b22 0x16de03480ab0bae 0x1706008807515e1 0x1cf439c8b210959)))))))) (q (q (q (q (q (q (q (w 0x64a2e2c7310e82 0x1bb437586fd029a 0x32442d85c500ea 0x21d441f829d0bc6) (w 0x59c0c288a704da 0x18941fa81350652 0x49c2e082a90cfa 0x940558ad1002e)) (q (w 0x264419541358b6e 0x2b3c09a414d8442 0x1a45688017029a 0xac41e74135804a) (w 0x162a2edc1350327 0xca45ba82f104fa 0x282c154867d0c4a 0x176c00b8083026a))) (q (q (w 0x13213ec0ab004a 0x1d0c223895b06fe 0xcac37f82f1171a 0x8c44f18bf516d6) (w 0x4d4505827d15e2 0x20c39988f50a46 0x2ac01285db002e 0x5c04185b90b6e)) (q (w 0x9409a8a0b0bb6 0x1efa026c0ab00d2 0x10e209ac7bd0bca 0x179438f427d8cca) (w 0xbc62ca80f5188a 0x283c2c5c2b11161 0x16de0af8925124e 0x1465be80510ee1)))) (q (q (q (w 0x23d44798b990279 0x18c445f88e10bc6 0x9e40b380c9040a 0x144453831507ea) (w 0x289c158832d042a 0x94c506804d004a 0x2ac2db8acf0a46 0x59c2fe813c80a3)) (q (w 0x1341fa829d0192 0x85415480ab0a46 0x175c56780fb1362 0xbc4203858d04da) (w 0x16dc5068405026a 0x2a1435b405180a2 0xbec34982150e9e 0x7e4194832d05d2))) (q (q (w 0x23bc60842539452 0xac4129427985f6 0x144312875b0d16 0x16dc5678a0d009a) (w 0xc3c20382cc80a3 0x6e460c8a2705d2 0x16cc0558acf0a46 0x2834028867d0eb6)) (q (w 0x287400642538b6e 0x14433e800d9436 0x2bc214eca0d0b6e 0xa7435b825301fe) (w 0x14433e875b0e9e 0x14463285b7141a 0x94e17b8a2680a3 0xa76376813f0e21))))) (q (q (q (q (w 0x5c2918c4910cd 0x31ec1b2802505a2 0xf4c17d82f913aa 0xabc50581270652) (w 0x2ac4c5825302a2 0x72c285425380a2 0x1fc43d6801b0e62 0x6f20e5c7e70dd6)) (q (w 0x94c028832907a6 0xaa60fc82b1037b 0x1fb418ac37f0dc1 0x2ecc24085770362) (w 0x6c10e80ff0816 0x1f9c37587f10f5a 0x31543fe44058a46 0x226c07f83110817))) (q (q (w 0x319c43a85e30ca6 0x117a240c5b5114e 0x30dc1ac811d13ca 0x31543da458d8932) (w 0x178c44d84810f72 0x319c2da88a710ea 0x1204614813c8903 0x163443a886711c2)) (q (w 0x4ac14f82410192 0xf4c0d381a50186 0xac4174832d140e 0x940268405144e) (w 0x16d4453805118ce 0x2ac29181f904a6 0x92439c40c38552 0x1cf456983cd0a12)))) (q (q (q (w 0xaa406186db0e82 0x229c01280510156 0x542061c2530b6a 0x49c33e812b91b6) (w 0x23d408c86fe8493 0x319c39988fb0e56 0x214c23386ba853f 0xaa6093825300a2)) (q (w 0x1f9c376840b1001 0x46409f86e48817 0x226c470840b1552 0x16d445385e310ce) (w 0x1b6462a87168903 0x120444d870f0e36 0xaa443a883f0bc6 0x319c02680ab053e))) (q (q (w 0x94c2da88a700a2 0x9406180170492 0x20cc62a88248493 0x22fc44d81cb0df2) (w 0x229c41f85e30d5e 0x32dc0a841cb8b6a 0x72c429818507ea 0x5c093824905a2)) (q (w 0x94c02680ab0186 0x30e0288c67004a 0x14c04541cb8326 0xf0c51d8099003a) (w 0x7cc4ad837f077a 0x54200ec2310656 0x30c505867d13c6 0x26c44a783f480a7)))))) (q (q (q (q (q (w 0x2ac2918025009a 0x178c45f858b0117 0x14463380250187 0x24b429185b5114e) (w 0x14c05582530396 0x92662086be83e7 0x266c04583410af5 0x1b0c1bf88d9025e)) (q (w 0x13942df87750d92 0x31bc1248467075a 0x30845cc82ef088e 0x7cc43a8c1f11e6) (w 0x14463380ab053e 0x72c49685b5114e 0x30a097c05304a6 0x148c029812f05a2))) (q (q (w 0x319c45381cb125a 0x94c02880ab0b6a 0x30e41d8053804a 0x4be1578a0b0379) (w 0x20b40dec3930019 0x7e409780c30c4a 0xcac1f88a828397 0x274445d830d0892)) (q (w 0x7ce26580510186 0x92661581671579 0x18941fa821518f6 0x72c26581f31362) (w 0x1441b282d1025e 0x7e4029802504a6 0x922097c0ab0a46 0xfd410a8c7b1196)))) (q (q (q (w 0x9402889b10c4a 0x21c4055852300a6 0x2edc00041cb84a6 0x22ac34f88bf1136) (w 0x20c40ca85e3070e 0x201c46587430fee 0x21c42918c7b0f7e 0x4242820683e7)) (q (w 0x10ea000c5230372 0x1c24079813d081e 0x61c380010f5a 0x1cf4440852b0519) (w 0xef41e080010e56 0x629181f9070e 0x1ebc5cc81b904c5 0x13414080010e66))) (q (q (w 0x2444455825300a2 0x226c45f81950d3e 0x148c43388e10bc6 0x2272124c0250156) (w 0x1bd41588a0b16d6 0x1edc38c8b990392 0x21c4124873b1056 0x14c0f984b70396)) (q (w 0x1340288253004a 0x92609782810156 0x98e38f85e90e35 0xe1c2c786d5027e) (w 0x1644646816d1912 0x2b72146c3f31916 0xa7e25b8a0b16d6 0x305c2bf8a71105d))))) (q (q (q (q (w 0x308c610829f080a 0xa3412488f5183e 0x13414081cb03e6 0x14c012825300a2) (w 0x72e09780ab0a46 0x15dc0f9c1b10629 0x305c10e813f06c6 0x30840b4829f1732)) (q (w 0x232c47a8c2311e6 0x94129805110ea 0x4bc055852300a6 0x120c64742498396) (w 0x81427285350a66 0x1abc45f84e10dc2 0x1354308837f0362 0x148c09c85771236))) (q (q (w 0x30e2146c21d079a 0x192c44e42af9732 0xac40108c8f061a 0x219c0b68bd1144e) (w 0x1fc43dc889b0b66 0xa3430888e11002 0x13409f82af0272 0x148c012825300a2)) (q (w 0x2ac0e58a1d025e 0xef2010c6250492 0x226c38b884703e6 0x16cc2f18509117e) (w 0x1c242f483cd043a 0x84388871f0e36 0x941298051009a 0x72c09780ab0a46)))) (q (q (q (w 0x142439c40218492 0x1cf45bf8ad3079a 0x7220f9c741120e 0x20dc39081c9984e) (w 0x7cc0108c7b114e 0x9412980510156 0x72c265812f00a6 0xac45c840218492)) (q (w 0x219c470813d0192 0x164462186d901e6 0x13401086db0dda 0x7e4012825300a2) (w 0x8612480ab0a46 0x236400e808b15b9 0x134433861d113e 0x287429181f9004a))) (q (q (w 0x282c02883f30156 0x229c312829e803b 0x72c1248021003a 0x5a00ec253025e) (w 0x86012801d0326 0x318c045c13f0a15 0x2bc43a7868b0022 0x30c46e81bd07de)) (q (w 0x94c028804d0156 0x9400e8017024e 0x22a061c2d10042 0x1d0c39086fd0a2a) (w 0x189448b8c7b0f7e 0x2ac16880c31362 0x14c1298051009a 0x1bf2045c021003a))))))) (q (q (q (q (q (q (w 0x30e3a187210392 0x189448b8c7b114e 0x94c02880ab1362 0xaa443a802100a6) (w 0x9400e80170116 0x229c0618836825f 0x12dc56e40c398f6 0x21d409780c311ba)) (q (w 0x49c010808b0552 0x144055801d002e 0x76029802504a6 0x76c0d18add036d) (w 0xcac19488ef0b9a 0x861878451020a 0x324185814f1721 0x238409e8a270562))) (q (q (w 0x1d0c613851510ce 0x229c40f88cb106e 0x134055802118f6 0x14c012825300a2) (w 0x2742010c01d0cfa 0x282c4f18771053e 0x14c00e867d0042 0x1ee42f487bc803b)) (q (w 0x76491801c8043 0x13639085e70e35 0x1462c181ff18a9 0x14e39c85830e61) (w 0x32045c9870d01 0x23e2055caef02e6 0x1e45858265179a 0x2ac00686bb0386)))) (q (q (q (w 0x2844270407988ce 0x70c2ae82250a8a 0x238c21b40ab89f6 0x49e28788d48187) (w 0x4be4c28b8b041d 0xb920a7c5ab0f4d 0x31620c9ca8d0c76 0x4a20dbc743184e)) (q (w 0x126087810b0092 0x42e559822b0111 0x43e54581a71541 0x1cbc3ea80ff0f55) (w 0x72e0e182648393 0x222097c12f1519 0xbb2044c0070016 0x76e0b089c505ee))) (q (q (w 0x201a0f9c0f30e0d 0xe1c106419f833e 0x2eb42d982cc841b 0x9262d98312844b) (w 0x15ea129c8e10271 0x7d4280426587fe 0x69c2a0429f980a 0xd5c5a442a98a8a)) (q (w 0xabe113815906ce 0x3b40b7814f12c9 0x12602481228563 0x12fc0b7857912c9) (w 0x21c41b2805504aa 0x137422084e28247 0xc5660787de8627 0xd5e3ce80d30e71))))) (q (q (q (q (w 0x2921c9c01d0f45 0x268c51840398072 0xfce00e8018875b 0xfd63fd85b30f65) (w 0x9a42628169051d 0xfd445b416982b6 0x275c15f890a87ff 0x21c427f89a30c42)) (q (w 0xcfc19d83650ac6 0xafe1b28b1507fe 0x242a202c42b07fd 0x4b420289d7061a) (w 0xffc19f83650ac6 0x1882096c2bf0b8e 0x4b45cf82bf86ee 0x1692096c36507fe))) (q (q (w 0x4b4453433f9346 0xdde2b385ba825b 0x261c340842913ad 0x4b4460829f00aa) (w 0xffe1b288a70ac6 0x158c46089a313ad 0x229c28083ff09fa 0x5a2202c12d06ca)) (q (w 0x242c1398269057e 0x23041ff84f7080a 0x229c14f8501180a 0x3ea096c365025a) (w 0x74468416980ce 0x93c116876c84d3 0x1434578854505ea 0x46215fc45b141e)))) (q (q (q (w 0x234415f872b126e 0x1d0c3998169186a 0x1cdc46786ff116e 0x14a215fc03f003a) (w 0x156c34f872f192e 0x9a42f383ab032a 0xfc15f873d08a6 0x2d1c21e80d516fe)) (q (w 0x1cdc45b87430e66 0xffe0d8806a857f 0xcaa15fc2bf0e7d 0x29a42f1440584be) (w 0x24d4590840f88c2 0x21c22a84dd093a 0x3541a083b1074e 0x22dc0b48739168e))) (q (q (w 0x1cdc02987310e7e 0x12742074087857e 0x167c49a8b21074a 0x2d1c06a80871346) (w 0x1cfc45b81690e72 0xafc39b80530e62 0xe9e1748404810f 0x16f436189350c01)) (q (w 0x3542ad8567074e 0x2d1c21e808700a6 0x22dc0b482bf0e86 0x1c12043c73f0e6e) (w 0x1cac17782251572 0x1dc1bf8017145a 0xeec36d873b00d2 0xf0c1ef82a717a2)))))) (q (q (q (q (q (w 0xe9a202c6ff01aa 0x16fc2aa872b049e 0xd1c27283f70e0a 0x101437f8343098e) (w 0x1b0c2f1889b1642 0x1cc45a380d50c02 0x21c4f0872f126a 0xafc39c873f02d2)) (q (w 0x233c39988b70e86 0xe920b4c43d0e6e 0x464395434386ce 0x26f41d883dc874f) (w 0x21c0b48403068e 0x9fa043c2bf0e6e 0x260423184a30c3e 0x1c8c397873109a6))) (q (q (w 0x5c00e87290e6a 0x1cec177872b15ce 0x100c1d585bd068e 0x233c37f843d0ab6) (w 0x180436182bf0e72 0x2d1c22985e310b6 0x22dc3a1873d0bce 0x21c13480d50e6e)) (q (w 0x118431a41698e7e 0x9fe256848d0e82 0x21ba1d8c28102de 0x1ca41d38b571946) (w 0x1bfc39981f90762 0x216c15f8739119e 0x179c5a384530bc6 0x1cdc45b87430e7a)))) (q (q (q (w 0x5a4043826901aa 0x328c1a343a78e7e 0x1cdc08c872b15ce 0xe2404e8b3a8763) (w 0xefc1e086db0556 0xd1c03483ed00a2 0x1cdc06a8ae70d4a 0x27639a87230e5a)) (q (w 0x77c21c8047136d 0x2eb41128c950e0a 0x5c404e872b05de 0x1ca413f816702d6) (w 0x2c841d380170762 0x1cd439687310e5e 0x233c37f8733087a 0x1ce418d8339113e))) (q (q (w 0x17fc30086c3057e 0x114c2f1885b0c3a 0x1d0c39e85e7168e 0x9a406a8737116e) (w 0xd0c0b4873f010e 0x11e0b4873f057e 0x127c5e8885f1681 0x2dfc2d7820c810f)) (q (w 0xdfc230890e813b 0x226c42d83bb090e 0x32b411681fa81ab 0x17dc0ba801716a6) (w 0x20fc2f0844d0892 0x9042ab881682d3 0xfd4049865307c6 0x21f42f482e90f66))))) (q (q (q (q (w 0x169c5e78279164e 0x1fec40980f3003a 0x11f40b087370e2a 0x10f40b1847702ba) (w 0x2bb2049c16908a2 0xc2446e822b08de 0x24e049816b979e 0x440b8c13f0d15)) (q (w 0x23742378c0915e2 0x2bc2049c4510126 0xaec192417182e2 0x8fc0b881df8612) (w 0x128401c88b683f7 0x11440ad815d0582 0x42112c44d0892 0x77e11f81fb03be))) (q (q (w 0x7ee1a880d3094d 0x1b8c37988c70dd1 0x98c043871e8457 0x1d0211fc71b0e2e) (w 0x1ce439e8c8d010e 0x1cba11fc23f027e 0x8ac11f870d027e 0x1cf2115cad1003a)) (q (w 0x8fe1e6871b027e 0x1bdc37d849f03f5 0x8fc36d86e30de6 0x8aa0fdc01d0006) (w 0xb1400d81fb182a 0x77c1868a070546 0x740488017044a 0x231a048c09308a2)))) (q (q (q (w 0x1e7a049c077043a 0x1e8438386e314e2 0x12fc3508b5e83bf 0x2b720fdc7970f3e) (w 0xa0c37140398072 0x160c2c38c170de6 0x2eb4384421d8dd6 0x12dc4e8426381e6)) (q (w 0x197a134c16302c2 0x238414688670332 0x216400b86750656 0xc46e830d00ea) (w 0x112452f800d037a 0x894604802508b6 0x11341d6887b116e 0x48c6054199803a))) (q (q (w 0x8541cd80d3128e 0xcac568849903f6 0xc3400b818b0006 0x9421e88dd124e) (w 0x48e046801d0032 0x2b742e0850b0e9d 0x114409182f30ea6 0x28a2091c08d1812)) (q (w 0x5a42a784931432 0x116c019836f0246 0x48e00e887b1812 0x2f242a785ed002d) (w 0x15cc06c849482d3 0xe6a0dec01d001e 0xc568891b079a 0x6f446e8927002e))))))))) (q (q (q (q (q (q (q (q (w 0x4741be834902d2 0x10f41d681990246 0x116c226844908a2 0x894604802508b2) (w 0x264a091c08d116e 0x219c2ba8745121a 0x184447085cb0d5e 0x21ac42c821503e2)) (q (w 0xc261832b05da 0x2374493830d002e 0x47416281bd10f6 0x1144091849d06f6) (w 0x9400e84590892 0x48e45b82251812 0x221437282410a61 0x1b8c568886b0492))) (q (q (w 0x2dac49380170dda 0xb140de887b11ba 0x7400c811d0546 0x4340b786f2823b) (w 0x5c0c582a30932 0x4406988dd138e 0xdbc10e86e90dc6 0x4741bd80370066)) (q (w 0x116422484510246 0x7400c8c09004a 0x1642019c8b7044a 0x2d3a086cb6b124e) (w 0x4400480d9018e 0x31e00e810d001e 0x17043ad89dd0d6d 0x322206cc00d0ea6)))) (q (q (q (w 0x9f44ee837f019e 0x322c0b6832b15a2 0x249c18680170006 0x31c04680d911ba) (w 0xcc2e885d504ee 0x116422d8451087a 0x22dc1128c09004a 0x2e6413187ae8067)) (q (w 0x31c0ed8278818f 0x9a401940d981de 0x3024228822501b2 0xfbc1d0816a8067) (w 0x20c0ca801704ee 0x146c00884691222 0x34c3a7838716be 0x1adc0b888710b0e))) (q (q (w 0x1d4c4ce875b04f2 0x9422d843d001a 0x89406c801d0032 0x462288c090066) (w 0x43637a813f0e31 0x34c080816d04f9 0xa740ef85af070e 0x172c2ba890d021a)) (q (w 0x2b44435887b03e2 0x244162832b05da 0x271c18680170006 0x58446e8b6b124e) (w 0xcc11280d90022 0x30240128451087a 0x15d2008c01d0032 0x21c2e58739013a))))) (q (q (q (q (w 0xf34646874103e2 0xb141958ad115a6 0x5c33a86db0e7a 0x2dac49389c7061a) (w 0x23441128af111ba 0x44399872f008e 0x740128c090032 0x14e409b401188b6)) (q (w 0x154c15682848067 0x2e2023c2b71216 0xd4450f408791c2 0x32aa048c7fd100a) (w 0x151a04ec0690106 0x12cc54582290052 0x56c5e48175002e 0x2164371402982b2))) (q (q (w 0x219c06988e10f26 0xa7c02340b98262 0x14c46888f5180a 0x289400640478e7e) (w 0x24d428284f71312 0x14e27588fb126e 0x26244d989bd06c1 0x36600888c109ee)) (q (w 0x26842378981002d 0x1d04646849f116a 0x117445d800d1352 0x241c397813307e6) (w 0x7439488c1008e 0x47639e801100a6 0x1d0425d855b07f1 0x117c20c84290942)))) (q (q (q (w 0xfc39c80111182 0x4cc08e80d90e7a 0x36401f8739120e 0xba4157898e807f) (w 0x173405a84e515e2 0x7409985c914c6 0x47639d85b10e56 0x2902091c9bd0551)) (q (w 0x5544db84450d82 0x90c0dd81b51512 0xb3444f81a90672 0x48c64688670ca6) (w 0xc342e18af10322 0x1cb409983f305d2 0x241c39587350e46 0x7439488c1008e))) (q (q (w 0x1cec1c3801100a6 0x14e3a0872f0e66 0x4c61138b4b064d 0x323412f85030515) (w 0x4c400b81b900d6 0x1cac39787330266 0x139439d88c1008e 0x2b72023c0110b9e)) (q (w 0x15a402980471176 0x1cec1c3811d0ac6 0x2eb439f85b1007e 0x1ccc37f872f0e56) (w 0x22ea01fc0111182 0x2a3c56e40478022 0x442d888c1008e 0x23040238add156e)))))) (q (q (q (q (q (w 0x13ca029c0110b62 0x322c0108c8902da 0x4f406980008043 0x17fc4c6810d0446) (w 0x238444f833911b2 0x219c30e85e30172 0x4cc1f988710042 0x20c291887b018e)) (q (w 0x310c1fc86f28003 0x8aa010c6f70df6 0xc5445c411d847e 0x8408e828d0f42) (w 0x29420c800115fe 0x6940d380170106 0xc8c11382370336 0x7409983f3042a))) (q (q (w 0x48c0018a8f018e 0x14c18685c315ba 0x23042ad85630ad2 0x8600885b1007e) (w 0xb040c6803907c1 0x128422f8add1522 0x298c2e480d909fa 0x442d888c10042)) (q (w 0x2a3c10a80008073 0xabc00b803f1522 0x2b7400e80b50072 0x16c4460802114c6) (w 0x2a3a000c1330022 0x2b7400080398472 0x16c4460802114c6 0x601080410022)))) (q (q (q (w 0x2b7400080390005 0x23042d8802114c6 0x288424740018022 0x12642328349071a) (w 0x8600888c11592 0xdfc2668b3f0779 0x842358b9709c6 0x18440d888bf1136)) (q (w 0xba41b2813d180e 0x68c0d387bb0652 0x148c04182150336 0xc0998227002e) (w 0x454782370472 0xfcc00e803f018e 0x3ac1c6879e8043 0xa9401080c901a6))) (q (q (w 0x20c19482e90f76 0x68c0d280170006 0x2a3c10a82270472 0x4cc1f980111182) (w 0x401f80c7003a 0x302445d89d08043 0x601080010022 0x117a010c0290a9d)) (q (w 0x167415e800d0c92 0xca42e785cd0346 0x44082830f0656 0xfc406080488053) (w 0xb042e68add001e 0x41418780291812 0x400888c11412 0x21d40ff81168003))))) (q (q (q (q (w 0x2c445e88c1c8053 0x3428d86b6807f 0x35c3cb40498ea6 0x1a3c18282e080a7) (w 0xb2446081810116 0x161c0ef8ade8117 0xbec1b940a591a2 0x2d60008011003a)) (q (w 0x230405a82fb05d9 0x272a05ac0010022 0x400880b505fe 0x25640f98138816b) (w 0x20c00c848901a6 0x35e5908c908193 0x4f206cc2fb0001 0x230c2f184170866))) (q (q (w 0x19a4331889b10c6 0x22c55b8a8e820b 0x2d406c85cd0ad6 0x64a008c0110002) (w 0x42045c2e10a96 0x87c26f4011808e 0xbb2023c5430a8a 0x2d617182e5049e)) (q (w 0x36634d824f00a9 0xb3208bcc3514f9 0xea08ec65305d6 0x156c1d5403b835a) (w 0x29fc5b283468247 0x29ac59c88828263 0x84402a869b01b2 0x156042856f0c8a)))) (q (q (q (w 0xa82042c0ff0875 0x276c5f980b3015e 0x6b426440d984aa 0x317426f413386f6) (w 0xb0c03e8bde826f 0x59209cc1b90c4e 0x55430f807d09e2 0x4e410b821b0be2)) (q (w 0x1cf203ec1b91796 0x6209cc7431116 0x2b0a0aac2810b0e 0x3a0b4ca6b1452) (w 0x1d820b5c3070616 0x52e0a3814b097a 0x2bb20b6c23b0655 0xcb44d88a0f0356))) (q (q (w 0x6ac354417194de 0x2bb20c0c32d1362 0x18bc10141938576 0x32cc3f08bab0a46) (w 0x2c4410a809c8333 0x68e0128511073a 0x149c3c6843f16bd 0xd4c1a881650d1a)) (q (w 0x69640a87cd0ed2 0xf041f283e700fd 0xf141e481a50da6 0x1ac64181b10346) (w 0xc3f9873f070e 0x139c40a87cd0ed2 0x26344338339113e 0x14441a780250bc6))))))) (q (q (q (q (q (q (w 0x32cc41d85a91066 0x10fc1f2887e80ff 0x2e2c5b741a5804a 0x32f209bc1cd026e) (w 0x9ac19441ad803a 0x99a0daca5104ba 0x2a3a0ddc2f90b12 0x76c4e887471646)) (q (w 0x2c4053824d015a 0x18720dac01d036a 0x32cc28b85e906ca 0x1e244318839035a) (w 0x8dc10a8198837b 0xd9417981b1065a 0x205c57c82e70e8e 0x6660da8789035a))) (q (q (w 0x6f4419835f0659 0x6f617b82f50e8e 0x7920efca9305d9 0x6f60da8817037a) (w 0x1d1c1948a05189d 0x4fc5ea41e597ea 0x7cc0f286f883e7 0x6f60de8789035a)) (q (w 0xbe454a85891491 0x7440b81bd0e3a 0xbe42c482de837b 0x20ec2f288170332) (w 0x6d40de80ef1202 0x1fca0ccc73f1072 0x2094422816f16ce 0xbec6278ba3011e)))) (q (q (q (w 0x1e8c4ca8329042a 0x1c7409f82c5003a 0x1be439f807306d6 0x6663c4819903ca) (w 0x1cfa000c34f0002 0x148c3f041b581fe 0x79606987f2837b 0x1cc0de81f38202)) (q (w 0x1e8c659873f01fe 0x1be44018365003a 0xa8c08e8294837b 0x476195832d05d2) (w 0x66400081bd0f75 0x18fc08e41bd8f12 0x20c0f9411d8c3a 0x1e8c38e80f50e7e))) (q (q (w 0x148c40187bb003a 0x1cfa07ac3651966 0x79600e87a303ca 0x1f3408e823718a1) (w 0x278c00e87a3102a 0x6b4659852303ca 0xd943dd80f5036a 0x1e240de87e11006)) (q (w 0x592000c0010332 0x17cc475868d069a 0xfb403680710bd6 0x26f45888b0f0df2) (w 0x1f343b483c307be 0x2036c817102a 0x1d1c1e74071845a 0x4034806f0002))))) (q (q (q (q (w 0x4f4069839281eb 0x219c47087f301ea 0x32cc008834f06ca 0x11bc4e840f5835a) (w 0x4fc38e8a9511b6 0x60a08ec0010df2 0xffa0b2c3e7019a 0x2fb4043809d09ca)) (q (w 0xe1c03f843b045e 0x408e80f5105a 0x24443f987e11006 0xd3c1b28867032a) (w 0x21e0d68cb30022 0x3fc38e81bb0f75 0x205c04380ef01e6 0x199c3d140879006))) (q (q (w 0x298437c8a5900ea 0x1b42a282a9045e 0x1ac25e84e509da 0x6c40e6882d00fe) (w 0x1f8441d8001102e 0x178c4c6889b0fe6 0xd3c1b2886711c2 0x21c0d68cb30022)) (q (w 0x3cc38e80f901de 0x99c40180ff0f76 0x3cc07f871d0f76 0xe4a036c80301de) (w 0x2384043806d0d8a 0xd3c1b287f310ce 0x1b60d68cb30022 0x20cc41284fb008d)))) (q (q (q (w 0xae428a851f0386 0x2b82023c0010fc2 0x1fe0b9832f0966 0x1f82043c2fd13e9) (w 0x3d603688250a3e 0x20cc03f89b10091 0x1f8415c80470a2a 0x1c407a806d0002)) (q (w 0x20cc28a80028003 0x1fa000c06d0002 0x439f40478452 0xaf457983288003) (w 0x1c607f813c80db 0x1fe28d81ff161d 0x3da07acafd0001 0x1f207bc51d0372))) (q (q (w 0x23644c68243048a 0x147430e85e301ee 0x1b8c03a879280fb 0xc042b58b1c81ef) (w 0x8b4113822104f2 0x9e208ec2fb166e 0xcac11682270f0a 0x6fc1dc417385f6)) (q (w 0x47600e811d02e6 0x30aa0b9c0671055 0x5cc4ba85e50022 0xc6458b417383f2) (w 0x20bc5d18a0f0d6e 0x5cc00888310bca 0x4441841739056 0x101a0b9c1730bce)))))) (q (q (q (q (q (w 0x101a0c1c16302ba 0x10a463d8a0f0582 0x6660d880111656 0x10a463d8239080d) (w 0x2cac0cc832d138e 0x1f920ccc0110362 0x24ec00041ad8822 0x8e44b1832c836b)) (q (w 0x283c5958406837b 0x440d881bd00ce 0x179c37b41bd941e 0x179c3d041bf8dfa) (w 0x1b320f2c01d0f4e 0x2fac4d48bc505ee 0x6640de8c7b0002 0x19c3dc41998022))) (q (q (w 0x66461581350bce 0x5ce0b981b90022 0x6663a185e70e79 0x1a020dec47d0d21) (w 0x8cc194826b11de 0x25c416141f38472 0x28a420382cf0cba 0x174c151826b07f6)) (q (w 0x5cc0fc801d0bae 0x8cc11c82150482 0x1e9c2f287a483f7 0x7cc0fd832883ff) (w 0x7cc3668c7a83e7 0x7ee09f836283e7 0x7ce195801103e5 0x85e41485e71045)))) (q (q (q (w 0x1a0210dc99518f5 0x10a44d4421d951e 0x23c2a685a0844b 0xc8c0f68abb034e) (w 0x59c10b899504da 0x34c041884b0642 0x31ec61881e50332 0x174c00880030032)) (q (w 0x9040b9801d0baa 0x85e033808f83e6 0xec1ea84a101c9 0x29c50b8bed0a8a) (w 0x7d43c18007015a 0x74203816105ee 0x85c04781f304da 0x2b600e81fe8077))) (q (q (w 0x101a01dca8f0075 0x7b411c80e580ce 0x23c0f9826d0076 0x1a2c0fd86f08077) (w 0x8f412f800f0e9e 0x175c2ea82150472 0x3c537821c801f 0xbec3c18173061e)) (q (w 0xec186808f003a 0x1192007c1f304da 0x7425782cf0536 0x101c0fa894a8077) (w 0x11fc54789951362 0x20a42f28826811f 0xbdc1cf8c3503e7 0x197451482ce83ff))))) (q (q (q (q (w 0xbdc17a81ff1746 0x13042ca41ff803a 0x6b40c0830b0e3e 0x7e40ff813502e6) (w 0x1794417808f142e 0x190c1de418180ce 0x1f941c382d700ee 0x28642ca82f10786)) (q (w 0x17542e889b1080e 0xc2c2034217826a 0x6044188217060e 0x19c2cb81f3186a) (w 0x5cc0fc808f03fe 0x7d45f6408f85d2 0x2a3c04789b101ca 0xe7c3b6408f8656))) (q (q (w 0x8cc11c800f03f2 0x2007c067011e 0x34c09e40e58ab2 0x2b42eb80fb01fe) (w 0x18c447080190b2a 0x175c2ea80770406 0x165c0b98215003a 0x3c09a808f047a)) (q (w 0x4403381ad00ce 0x20c42f3882a801f 0x15c45028bc480ef 0x662047c2f705ea) (w 0x2e82039c1bf00e6 0x4410d41819406 0x20c01341f5801e 0x15c419482e9054a)))) (q (q (q (w 0x3c40fd81bf0462 0x1dc0b985d70baa 0x7d410a800f0022 0x23c2b88328804f) (w 0x34c1f940778462 0x6fc039813f0102 0x9c3df807380ee 0x440f281730baa)) (q (w 0x1de0fa8215001e 0x179c01380730f71 0x7940b985d500ee 0x7d410a800f0022) (w 0xb144d48a06804f 0x2a645e240738852 0x31ec60d82310ae2 0x7d4013804d00e6))) (q (q (w 0x3c0088c7b03f2 0x5740b08bc4804f 0x9c0cc404d82c6 0xc9a007c00f0022) (w 0x344a0855304d6 0x235427d817d0a76 0x7e400e84671232 0x8545624027801e)) (q (w 0x216c1028bd11302 0x19ec33b88d91136 0x1ce0b785d70baa 0x174c46c863f032d) (w 0x203bc5d70baa 0x4463d4081949e 0x2df402c8000811f 0x117450c8545001a)))))))) (q (q (q (q (q (w 0x23c512800f03f2 0x9e013800080b3 0x289402c845f07aa 0x2a4c2034059811e) (w 0x162078ca0f073e 0x60a02cc00f0102 0xe4013408182c2 0x23c007805909f2)) (q (w 0x44c1845e801f 0xf8c20c83c308c2 0x100420a8bd109a6 0x3fc03986690d32) (w 0x5bc09a808300ee 0x6b407d835101a6 0x2b40f980f10b2a 0x3c01c80110032))) (q (q (w 0x742eb85d3011e 0x26a413d8bc4801f 0x10a400880670082 0x3c16289c70d9a) (w 0x9e0418070801f 0x267202cc07518a9 0x5c450b406788de 0x8b454740738656)) (q (w 0x3c00b801118f6 0x26ac20340778bae 0x5c0088c7b045a 0x23e03b85d7001e) (w 0x1e0c056c9410001 0x2fb410f89bd0112 0x2a04478814d1432 0x26c4203808f03ce)))) (q (q (q (w 0x20400e816d0656 0x5c0088c7b045a 0x1de03b85d7001e 0x141c0c74081932a) (w 0xcb41958ba30ec6 0x5c00e822d14de 0x23e03b85d7001e 0x2078c42900ed)) (q (w 0x2f1407880fb97d6 0x89c04780110442 0x175c00780170102 0x168c530408180ee) (w 0x3c00b832d044e 0x15c402680770bae 0x1b34008808103ce 0x79c3b1404d80ee))) (q (q (w 0x20403b832d0656 0x3c00b822d14de 0x3e078804d0bae 0x2026c3cd0125) (w 0x2b34106407794ba 0x206007882f100a 0xb92047c25310cd 0x2cc204409383be)) (q (w 0x2ce05e88e713ee 0x2f609d8c7302d1 0x117c21e81230749 0x11840d881a30786) (w 0x226c2738c8300d6 0x14542d585e3131a 0x20c047406b801e 0x83a047c00f0a46))))) (q (q (q (q (w 0x261442e88d50a76 0x55c19e8341039e 0x1e413882510e4a 0x12440bd8467143a) (w 0x70c09740798196 0x287451c81268197 0x12cc56e40f188ce 0x48e23382b50c8e)) (q (w 0xf8c46f8a2b17a5 0x34c47680330c1a 0xce00780f30b56 0x2d2093c0110595) (w 0x11cc25240b585f2 0x1fa2097c00f08ea 0x18408d81f71942 0x4446780370136))) (q (q (w 0x46e214845f1786 0x46c658802b15b9 0xae2148beb1786 0x83c4c881e90251) (w 0x14fc518411b95da 0x4d622e818d132a 0x28c202bc0571421 0x9ec56e413b88ba)) (q (w 0x2f9436689c714b6 0x4d422e8bc30022 0x2654162813b034e 0x2f942b28b3c826b) (w 0x117400081351786 0xbdc0454135858a 0xfac63f408b838e 0x218429b413b803a)))) (q (q (q (w 0x1920abc00f0a2a 0x9d41398129075e 0xdd400f80e682bb 0x7e0ad8549017e) (w 0x32b400081e30e49 0x11dc23e8724817f 0x2bc22e80e682b7 0x4ec12885550152)) (q (w 0xaec00881351242 0x208c42a8090815f 0x62c5688499027a 0x2ddc074814d002e) (w 0x105c1a483510582 0x56c05f800307e6 0x224003872508c2 0x230c05789210276))) (q (q (w 0x219c47088b51342 0x4d400e887b114e 0x39e0078011004a 0x2ec402c846706ad) (w 0x25643d086e301ee 0x3dc03840e981a6 0x90432687970f1e 0x3a407383e30aaa)) (q (w 0x9443388e1113e 0x21ec45383f30786 0x1c9405f8003003a 0xa8c00881351242) (w 0x71801e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,242),(1,1966158),(4,1026919682631073927),(6,129204697268392),(7,129),(8,253),(10,8966176092744169513135),(11,11677450286),(12,1491030),(13,704545),(14,183),(15,7969934793331864477840),(16,1053967668472569918),(18,63),(19,708129208448498569317777137686),(20,41210814522670754749900811042587918350),(21,616567590478567540050596438161),(25,22199176768965593507025888313975705138491788877853),(26,86445058993837034822688790),(28,1974441),(29,76171514199766513923563694),(30,8670987639222433071242),(31,6774926479727568355092853694906382),(32,2040052),(35,1085496718316134569),(36,98967590600815),(37,990895284665163915),(38,34155954825249060334985233),(40,21270122666337997609209114745267953678),(41,837769589873172507),(42,68915671593047181747142779),(43,14027415707),(44,100949475365900790123454481),(45,316949526353235657380768178207),(46,4746400796781139271759669730918414),(49,133606770761839),(50,66498447197157976588845200),(51,819754099973390390),(53,40379681681961885702734508199296614431),(54,16712007861),(55,1058442131310518414),(56,601702939872711183003007434783),(57,9298244509315221553327),(59,102815746965651),(60,5030639291597696085481913452978310),(62,95792390646165790491515755970568301646861304848465951),(63,2596450522304259138787209906798654),(64,5030616973916128338587786582409230),(66,104576584812092059776671775),(67,8670811987291355193498),(68,9866182799),(69,1103515515140661421),(71,302093035812176231299717259290),(72,7261716725884187647841142951305295),(73,125356943564954),(74,516155),(78,6494019569317285453839),(80,465561775305978883238361762364496114368546),(82,4868357715826667284916391050338366),(85,132506923163821),(86,15168348338),(87,1094491271710851253),(89,66498890031613984250347667),(90,1094500066327240858),(91,2535600817311215543840439949131810),(92,247749491818817852191418783964767199682586),(93,129758144512209),(94,616567590700032066022876512424),(95,16174973137),(97,2474681780118820243193819350384654),(99,102265050619931),(100,708156714351769952325705400351),(101,9298240006267967234221),(103,129206173704365),(106,4739251399195220510557010278774747728473350214),(107,108207346902780901426126878),(108,133605830910135),(113,136905372663977),(114,15168323762),(118,138553901146214),(120,623996742166846378499521429676),(122,129208120033446),(123,819734300642762767),(125,16711876789),(128,2596450522304369657095123986726926),(129,27203930368164196423786506),(130,455999641715586807240700773545487391440910),(131,125359091220684),(132,10470252679),(133,8412526042863006466182),(134,8633778867209890963487),(135,1040455770481967273),(139,76171219020334487643259057),(140,601677549331139985397229510685),(141,4624934137658022348775491835691150),(142,16980074671),(145,73451135930706271407997115),(147,1917051),(149,98967791927453),(150,16711630971),(151,37783433399996382788157502),(152,8966176092744169758924),(153,136355549880457),(154,2040017),(155,9298240006267967332527),(156,623994319702922080035197665310),(157,1099011913969778834),(165,1630431714076123171),(166,11745468558),(167,1135007169910628406),(168,12081004712),(169,133604757184693),(170,974903),(171,302093037066743997641412558896),(173,16309330132),(174,66498631651092863611281552),(178,3858494473146121242767440661569222142010277907),(181,1026924630164873363),(184,1085495615851724975),(186,15705358447),(187,86441110967258649601458198),(188,76171219020335034714685615),(192,11437828050262314762271),(197,819750800968704134),(198,131955691233424),(201,8412548560311387783336),(202,15348267597156779409470),(207,1135035757279961163),(210,316950433342833844125086425167),(212,3514711),(215,12550742173),(217,1085494517279613073),(218,15168413909),(219,12766281934768450797660),(221,125356876210330),(222,134702188298408),(224,69823878608786598065922194),(226,8412557569709195894923),(228,12482887707),(229,8966176092740612628618),(232,9298240006267967332491),(233,837765199746654346),(234,1053937981860438154),(235,1053944578930204810),(236,1053944579064422538),(237,102816418209946),(254,34088149114895),(265,1085496718114906287),(268,7261394826112782513242778978623526),(271,72846377854976078946623658),(273,10552357314776229167118),(274,2039977),(282,1085496716772614289),(291,138553901154415),(292,2596440616365502790089456438468622),(293,8965928365623847772328),(301,837769598330101906),(303,132503232192542),(304,12214329398),(306,1135043461982658740),(311,132505177284623),(324,86441553765684210439553055),(327,9335174031210683621558),(329,11437373169657520209951),(331,12550791341),(339,316944992623171196288982704190),(340,132506990543017),(344,9298194941127722131495),(345,14228807835),(346,133605830910133),(355,7674678797362871378065),(357,16913350779),(360,16644980855),(361,6973711533059362496566),(362,2596450522304369891319141471076394),(363,11585104750433446215706),(364,37783285817038243526852668),(377,1026923530921771164),(385,3813588058843119104646487105776688494496792582),(392,1080966172666748955),(393,1058470170803470504),(395,27202970889757340920266758),(397,129359674934287782390849598),(412,3514715),(415,1121523865866567864),(426,12323339332440845574158),(427,1035927976699158551),(429,12549873719),(434,1982587),(435,15705358563),(437,16711639197),(440,127558852821201),(443,1121529913650462901),(444,8597218666330316988586),(450,1103500670256988296),(455,2494991426519140920323991723696159),(456,3724374190010358685525486784792619268230922306),(460,9298240006267967512748),(462,37783285803524144297918512),(465,129661279064764051601571852),(466,134156727894237),(468,129207784546474),(469,309521886412797395996427124798),(474,1121529914053157037),(475,12322933991431280402446),(487,12349464721),(488,1884279),(489,1080965077316984976),(494,9150670557827942711496),(500,1540295949585768470),(505,86),(509,1085467577835462710),(510,125359158403281),(517,100954161410884001845600270),(527,2040040),(529,614091710584585833374241325254),(535,1085495067505189009),(538,819754100107386934),(561,23757406307),(562,16242262243),(566,136355079839911),(567,1433769),(568,13872528070710259392600),(573,136905372541104),(583,12322785372643577421855),(587,12322780866295170981919),(589,127008760971398),(592,15302598860),(604,1085496718450770129),(612,1117024664621220008),(619,15052993570294320398402),(628,153825742750172195952898288657786420150278),(629,16308363294),(634,9187573052623585460403),(660,8633652752125734305822),(679,16108044399),(681,133605830926517),(688,102816686645402),(694,100059182391311),(695,1058448728581857422),(701,1135043461982617780),(702,128655343706179),(738,13208985781440457523230),(753,15643415502336132235326),(757,14351864145614343323654),(758,132506722107567),(759,14647012050793696149510),(762,15089733908562725388294),(763,15435948079),(767,3547451),(768,15237587132714522099774),(771,1876079),(780,3350817),(782,15938563407515485061182),(783,3187043),(788,37783101309046414865981457),(789,126456051982423),(794,9187577560622870315190),(796,1085495068847669424),(799,3547447),(807,1121523315976634537),(819,10551929453568162258958),(822,2028466291749516060052333485178886),(828,1094503917638443208),(831,1121529914053157077),(833,14020088508102268911676),(835,16980582641),(842,129205167038618),(847,3416427),(850,1058448728514674830),(866,10551929453568162258970),(869,9298276039463033012434),(870,2039996),(871,792729753094414482),(873,1427413770109361527243751217473391537794039839),(875,9335137998015148032176),(880,1094503917571096746),(897,1135039612953878729),(914,134156727894228),(933,102266796662930),(937,98967590600782),(938,38690127697123120131727374),(941,98967590600794),(947,9298244509318174605513),(949,1121531013027561648),(959,86441553801713007995387935),(960,8966135548799832473746),(1055,16108011631),(1057,108203325463028289376108614),(1060,3383655),(1061,2393596696664114799487050347364366),(1064,1094503917638443206),(1069,3481959),(1070,74962256293719262832951494),(1073,3547423),(1075,15790989454925808648254),(1082,16644882551),(1084,16174743697),(1085,16644489335),(1087,316948317316753594907674402878),(1089,1094477525801844870),(1091,2028466290842674116885172300431366),(1093,37783285803524145908678718),(1096,12765709898993713274909),(1097,1139543212648366288),(1098,112163810771143),(1099,16174743727),(1101,3481935),(1103,3514703),(1105,3449143),(1107,16912957563),(1110,1080949679992332315),(1112,1135009373028253852),(1113,27203930336646697224339496),(1114,15495841549746455822398),(1118,126456320352314),(1119,3481903),(1121,3449175),(1122,94905178255162930744344607),(1125,138555109113975),(1127,125359158263965),(1129,819735405792378934),(1130,129758144512204),(1132,3547439),(1133,11745468573),(1135,3416445),(1136,3514655),(1139,102816485294234),(1140,466993),(1141,14315123807345938333762),(1146,16643973150),(1147,14564114551),(1149,16107036702),(1154,1062978718233223343),(1158,1094504467595583658),(1160,3416411),(1161,2474746153303426691882579531448342),(1164,8560329705972183711912),(1165,2231263150686837168278198202613777),(1168,138555110105300),(1170,16174653597),(1172,16644874359),(1174,12483674158),(1179,15704383518),(1184,133605831123122),(1186,70126220951324129169359015),(1188,316946806196426601916638249030),(1192,2596450522304369688620871469678606),(1195,9150639029324163661929),(1196,100061598179351),(1198,1135039063399211180),(1204,9298010295746184970396),(1205,2596450523211359417449391061450808),(1206,9298244509318241452204),(1214,127008761127081),(1216,108202698242195238399959087),(1222,3481963),(1224,103915594293390),(1226,2039984),(1227,138554572234864),(1229,76171292834334579537576138),(1230,819754099772031030),(1231,119309226336310),(1232,3449191),(1235,9187577558973267247304),(1239,138554573168849),(1240,1482928),(1244,67962582269071984779177599206112215050),(1246,132506453704913),(1251,1507501),(1254,15436529783),(1255,14564253830),(1263,16617195862012337906097615151594356742),(1267,127558852821192),(1268,2028466291749552967052931537059858),(1269,133605831155925),(1270,13356005721448725102666),(1282,12349415569),(1287,16174768301),(1288,14027415690),(1289,133605830647955),(1292,16174940333),(1294,1925349),(1300,124806650757288),(1302,72846451542859436610936974),(1311,623996742166823858302160109778),(1313,1094504467595583690),(1314,127008761258150),(1315,819750801304248454),(1317,1135043461982617789),(1318,136126905264829674339568550660943521112070),(1323,16617195854583186365523331486006337542),(1328,1026919682966642856),(1333,1026919682631073959),(1338,136904701575337),(1339,896344759624742092240539213854),(1344,16175136941),(1350,129207784259722),(1351,1441961),(1352,1384593),(1353,1540277),(1354,1482909),(1355,1135033558256771143),(1357,851280396406726710),(1358,1026941675816779921),(1361,851283146125410358),(1363,9150666051479267508390),(1365,108505815185859775874834502),(1366,9298276032309361516649),(1369,1026919682966675598),(1370,8523413684433464967302),(1376,127008760782983),(1380,15503999145),(1381,1121528814205796553),(1384,9664061455),(1387,12617969311018801094687),(1398,8412526042313250930856),(1400,98967590600734),(1403,1053969871388852390),(1404,102816283992218),(1407,1094503917638443174),(1409,101716571013289),(1412,1139539913509134509),(1416,100949364703452945466384398),(1424,126449676247070),(1426,68915597824085837187743886),(1429,12550840490),(1430,1058470170803527855),(1432,138553297805468),(1434,1080992561818869790),(1438,125358554357905),(1442,16912441374),(1454,128648162664478),(1456,1117024664621359272),(1460,9187573052624927580329),(1464,116562394153159),(1467,76171477315282263801692328),(1468,56221839824645732097507474),(1469,896317493198766215),(1470,1532085),(1471,133606165790750),(1476,15503015966),(1488,11437373169657520111647),(1491,139100771729578),(1496,827014675118191768261771051022),(1500,309520677302469789538792636433),(1501,1139544311555645621),(1502,12550799517),(1508,15704383535),(1511,12617900177),(1512,12322888959833724805134),(1513,1099011915513651410),(1515,138548129783824),(1524,72846451650961772264423600),(1529,133605830836370),(1530,12550774929),(1542,13208413754460270772294),(1545,1094503917571096749),(1551,16643973210),(1553,136355548946544),(1555,1135009369000501275),(1559,10552375305533225426966),(1562,1135039612953878697),(1573,10552672603039532548143),(1579,188024407744534),(1583,1040456870329155752),(1593,9187573055923462799541),(1594,15704383578),(1598,896306371543924372040243961903),(1600,15235145885),(1601,109412398870107956041179215),(1612,11745239101),(1614,73450656103665879947215002),(1619,138554169589871),(1629,564567457559596648879363293320),(1632,15827788350986566361114)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2088318 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf406b8c8316fd 0x39e3a087430e66 0x123c270834915ed 0x5c0e983d3034e) (w 0x22c408581ed02d6 0x39c038832d0652 0x178c4d0889f131a 0x2bc03188b510ce)) (q (w 0x1184003800b1422 0x940ad87250276 0x21ec45383f30786 0x2fc4d78003003a) (w 0x3c00881351242 0x256407b8bb080e3 0x1c400040af81a6 0x8440ce8b7680e3))) (q (q (w 0x2494116832d1362 0x1bfc034826f002e 0x227c0008119007e 0xfcc1e1802510ce) (w 0x1c40c68345114e 0x1ccc39780110e86 0x3c09a88f50e56 0x3a62758000817f)) (q (w 0x1d2c5f940bf817e 0x79c0448175043e 0x25a44c880ab1502 0x44116832d0656) (w 0x7a085c071031a 0x940108b7702ba 0x4d422e845b0022 0xcb209dc071068a)))) (q (q (q (w 0x9429180170452 0x58400f8b7682c3 0x634492834508ba 0x5c085813500e2) (w 0x400880250a46 0x22412d8940803f 0x2c0c2a1821109b2 0x2ddc11481ab033a)) (q (w 0x4d422d801102ba 0x226038818d068a 0x57623384b90cf1 0x249409d8089003d) (w 0x148c00b80010216 0x7e038818d004a 0x17dc00b8089112d 0x63419e802502ba))) (q (q (w 0xc1c032408980e2 0x2240108b77018a 0x4d422d8011004a 0x24940388341068a) (w 0x17da010c071031a 0x111c1778bc90066 0x42c3868017027e 0xfcc3c986e90042)) (q (w 0x7e01280bf003e 0x2010c0c100c9 0x574000401f803e 0x31d428f87fd0067) (w 0x63419e801f0faa 0xcc653401f80e2 0xcf4008801f048e 0x1eea00fc071031a))))) (q (q (q (q (w 0x22f428d87b702ba 0x1c40c6833d0f56 0x19400e801e80cb 0x2e43338052803f) (w 0x14e007886711c2 0x34c3a48799110d 0x19607f813d02ca 0x2a54492803918bd)) (q (w 0x402044c7fd0e22 0x1ec43a680d314ae 0x4fc04480650f1e 0x2f441a5835300a6) (w 0xfcc03a83bf077a 0x227c47088b51186 0x9445388670672 0x46a032c00f0022))) (q (q (w 0x5c0608a95045a 0x1a413780390e1a 0x34c3bf8101027e 0x1f543c987ab0392) (w 0xfcc22d83c300ca 0x1c40c683ed068a 0x21ec43388e1017e 0x7c4538135003a)) (q (w 0x1960078011004a 0x53419689b11649 0x9c0348017045a 0x1b8c07f80d30202) (w 0x19437486ed0dca 0x7443d886711c2 0xd140c680bf003e 0x941f988a700e2)))) (q (q (q (w 0x7e00781350022 0x84c116817112d9 0x1ac0004065941e 0x1174044c02500e3) (w 0x2aca05fc13510f6 0x1bd40e6856f1656 0x5c03286f7017e 0x7c012806915a2)) (q (w 0x4437e86f10dd2 0x104a062c6db0dda 0x42e07c88870836 0x4041a583530862) (w 0x227c06283bf077a 0x9445a88671186 0x4d437d887b0786 0x445eb86e90dde))) (q (q (w 0x1b8c06986ed0dba 0x31600786db0032 0x1bdc08dc065002d 0x1bc406285150a46) (w 0x7c00880250dd2 0x14f402b8904818b 0x116c05988e70d9e 0x19202bc1cd08ba)) (q (w 0x4ee30380b38022 0x208c00ac0150001 0x4ee303801f0276 0x7c09d80650a9d) (w 0x5c28f85150c0e 0x4ee00880250a46 0x2874059c0b3003d 0x178c069814e82c3)))))) (q (q (q (q (q (w 0xd445e8889b020a 0x277c1de414f801e 0x219c1f6889f077e 0x1e643d385ab137a) (w 0x33406980d10e92 0x1e72066c00f0786 0xf641e1814f0066 0x212a0b1c01910f6)) (q (w 0x5260a38149028a 0x20720b4c3ed1379 0x10b40b48887025e 0xd4c1a5810101f2) (w 0x574076412f801e 0x4ba0aec3d906ca 0xef406681630292 0x53c0ae8867113e))) (q (q (w 0x3c1e1887b0032 0x4f41de8431082e 0x219c46188e1113e 0x5c066815d116a) (w 0x1d409d814f02c2 0x6409a887b018a 0x287400880250786 0x4141df40cd801e)) (q (w 0x304c0784105801e 0x441b280ed025f 0x4be008812e8293 0x209c3ae841b110d) (w 0x104c000812f1012 0x238409e843101f2 0x52445a88671186 0xd24066814f06fe)))) (q (q (q (w 0x4ec08283530696 0x4d443d80c500ea 0x6400880250786 0x7445084161801e) (w 0xd94076814908ce 0x5841de889b0bc6 0x53c00f81050692 0x21ec06280750276)) (q (w 0x941e18019026a 0x41600780cd0022 0xd241bf812f0001 0x219c44f83bf077a) (w 0x34c1ab87a70b56 0x4ec0a780cd020a 0x4d443d80c500ea 0x4401283c30032))) (q (q (w 0x19b408540cd801e 0xe241c0813d101a 0x2c440a5834b06a6 0x26341df83bd015e) (w 0x178c46188e1113e 0xb2c04088b510ce 0x44012813b019a 0x4d443d80190786)) (q (w 0x20600780c500ea 0x4fc07781bb0e21 0xb2c63a805d0202 0x3c3fd8011004a) (w 0x2df40d7875a80bb 0x3bc09f87110d2a 0x174012810112a2 0x15c3ad40cd801e))))) (q (q (q (q (w 0x1ff44de80ab008e 0x148c28f8801002e 0x15e3fd80250a2a 0x105c022813f0205) (w 0x218c46182230cce 0x2f441f686690cc6 0x940ae89bd06a2 0x1fec03a80190786)) (q (w 0x1ff2081c9590f2e 0x24145218017009a 0xdfc0818801135e 0x641648011004a) (w 0x17402b80cd06ca 0x1d4040879712b2 0x7c09a887b018a 0x4fc05a87108207))) (q (q (w 0x218c111866701de 0xd9408183bd0cd2 0x256402e8057019a 0x1d404087fb0f2e) (w 0x6400f83c3004a 0x15e062813510f6 0x219c590889f0775 0x400784eb16fe)) (q (w 0x445a283c3004a 0x1184073405d8996 0x2b4400b8a2d165a 0x227c4c68bd100d2) (w 0x219c2f187391342 0x42758b7f116a 0x94265805d06fe 0x21ec00c801f0786)))) (q (q (q (w 0x15c0088b45026a 0x11841b8405d801e 0x1cf409c8c83093a 0x443a183c3004a) (w 0x2b4400b80650e66 0x227c4c68739077a 0x2d7443385e3054e 0x2d1402e89370e76)) (q (w 0x9402b87370e66 0x6400f83c30022 0x15e007813510f6 0xcb419482f5022d) (w 0x17600180110546 0xb41f183850aa9 0xd241ac84170046 0x2e8412081670932))) (q (q (w 0x22d445188c30526 0x1f942d5845d004a 0x26f41ec87d50022 0x1cbc06987d90006) (w 0x2f2408d4023801e 0x6400880250046 0xc3c9813510f6 0x15c02e84650fb2)) (q (w 0x2cc0014023803e 0x26c43a9405d8fb2 0x8c259853f141e 0x8e02b8003003e) (w 0xc15a8a0f0ea5 0x8c1b884b30002 0x8e02b8003003e 0x5bc3aa88e91741))))))) (q (q (q (q (q (q (w 0x228c032801704de 0x8c0ba87db116a 0x21ec00c801f004a 0xc39787d9026a) (w 0x443f285ab0f26 0x8e00780570faa 0x17da02ec05700b9 0x4d443d89510066)) (q (w 0xf643ea87e50b56 0x1cbc00c879301a6 0x17400b826f0046 0x15c0018011004a) (w 0xbe40104023801e 0x8c09f8a0f0e1a 0x1cbc00183d5137a 0x116c06280570fb2))) (q (q (w 0x8600e801f803e 0xf7c27280bb1669 0x8e00887430042 0x7f424e83710b89) (w 0x118401185350a5e 0x263400080e7007e 0x178c35589a1113e 0x1cf430088b510ce)) (q (w 0x2d1439888f511f6 0xf0c00880250e66 0x841ef8003026a 0x1ac4114023801e) (w 0x4401282a71052 0xf7c001845d0786 0xce00780230042 0x2ea01fc9571055)))) (q (q (q (w 0xcc01f8057935e 0x4d4008849d06e2 0x15a01fc02107be 0x15e01083df0022) (w 0xd444d081fd0915 0x20ac41088b502ae 0xcc02b82cb0052 0x4d41e18011004a)) (q (w 0xfc01083df0006 0xb40754029801e 0x4cc42e897d06b2 0xa41b884790992) (w 0xf7c1ed813508ba 0xe643ff40298042 0x1274264888b02b2 0xf6c09a83c3004a))) (q (q (w 0xf7c4008011100e 0xdfc18940338042 0x13940af81591292 0x222c3ff80bb0732) (w 0xdc43fe8351093e 0x201440388010066 0xf0c00880250052 0x841ef8003026a)) (q (w 0x25f45bd4029801e 0x2174264846d06b2 0x21d443d892906e2 0x841ed83df026a) (w 0x5c06583988067 0x4401285230a9e 0xfe01083df0006 0xfc01980290001))))) (q (q (q (q (w 0x2443f3402987e6 0x20f454b8c0c8067 0x176401985ab0fee 0x15400b403f81da) (w 0x14dc2478069042a 0x1fdc5568a9717a2 0xe4202ac00f0bb2 0x28424f8aab083a)) (q (w 0x1fe43e2875906a2 0x1542d587e7100a 0x212444f81a90d56 0x119c076803f0d2e) (w 0xb2c45389970996 0x11dc23085d906ca 0x119c000403f801e 0x22d44d0803300ab))) (q (q (w 0xfc2308c1f1002 0xa423b8b3d07da 0x841ef80030046 0x4401283c3026a) (w 0x3e40b24033801e 0x3cc0f0805e80af 0x10e42df83a30a6a 0x135c301844309de)) (q (w 0xef403d85f50bde 0x1d744048057110e 0xce400084671046 0x1b0c46188e1113e) (w 0x180445a88670d56 0xd2c1a883310afe 0x209a02ec00f06a6 0x1761a8805d00aa)))) (q (q (q (w 0x1ef407f8c9905ad 0x11dc59e83ed007e 0xf7c00180230052 0x941e181350042) (w 0x30343da405f8022 0x326401040658f72 0x42338065118a 0x18744d085ff00be)) (q (w 0x6c44828461116a 0x5c037895d09c2 0xdfc1df8069091e 0xfc019805d0776) (w 0xa423b8b3d07da 0x2341ef80030046 0x941e181350042 0xb42019c00f0022))) (q (q (w 0xef202ec87508ce 0x17e041848f13d2 0x210a032c0550051 0x1945568829152e) (w 0x1184019883d106e 0x219c44f88b51342 0x2cf41f6803f00ba 0xc011802908ee)) (q (w 0xf0c09a802107be 0xfcc0078011004a 0x17615183ce8067 0x16c009841d110d) (w 0x3c1a483590776 0x64420e80b68027 0x1324297859312d6 0x59c0098499093a)))))) (q (q (q (q (q (w 0x17c00b805d1742 0x238444f833900ae 0x1aac35c88a31186 0x20bc3b0880d0f92) (w 0x1e7c30088b510ce 0xfc1ed887b017e 0x8c23b8b3d07da 0x4d401083df0006)) (q (w 0xd9c00880250786 0x3c1f980290066 0x4540a14013803a 0x18644dc82d90756) (w 0x22cc26b809d0abe 0x7741c583830362 0x12a426784d1042a 0xe74470898d0956))) (q (q (w 0x219c2f1888b09ce 0x1fe43e287590ffe 0x2340098c1f100a 0x2cf41f6803f08c2) (w 0xc011802908ee 0xf0c09a802107be 0xfcc0198011004a 0x13b45264013801e)) (q (w 0xd4c26783bd00ae 0x227c19c898d0696 0x1fc1c388c311c2 0x20ac45a88670bc6) (w 0x20043e587651022 0x11841f980131846 0x11dc59e83ed007e 0xf7c00180230052)))) (q (q (q (w 0x941e181350042 0x4e00780330022 0x15c267807b09d1 0x26341a583531622) (w 0x230c470889f0672 0x22d443385e300fe 0x201c41b8831033e 0x1fdc40e876f0fa2)) (q (w 0x118401980131196 0x11dc59e83ed007e 0xf7c00180230052 0x941e181350042) (w 0x2009c00f0022 0xf7c014801300c6 0x243400040138042 0x8e23383768043))) (q (q (w 0x2014c2510001 0x154400040338ace 0x15e2aa8000807f 0x16f202ec8830001) (w 0x964000405f801e 0x19612b800080c7 0x2035c00f12a1 0x3c02d406f8d96)) (q (w 0x1ee51f800080b7 0x203fc67f0001 0x3c369408190a2 0x2460078600811b) (w 0x22d204ec00f0c39 0x3c0ca40a1801e 0x2d600788668167 0x21fa05bc00f0bc5))))) (q (q (q (q (w 0x1c9400040bb801e 0x3162118000817f 0x2065c9eb0001 0x266c00040cd8c6a) (w 0x3ae33c800081cf 0x207cc7810001 0x2fcc00041039776 0x42e1478000820b)) (q (w 0x208ac6e10001 0x3c238411796d2 0x4be2a980008237 0x2099cbd30001) (w 0x327400041359426 0x4ee63980008273 0x46209ec00f0a51 0x208cc001001e))) (q (q (w 0xad4000414389ea 0x52e57f80008293 0x20abc00f05a9 0x3c080415382a6) (w 0x5761d280008203 0x20b0c3b50001 0x3c02841638496 0x5960e5800080a3)) (q (w 0x205cc00f0171 0x3c124416986ee 0x4c6098800082d7 0x69206cc0d90001) (w 0x3c03e416d801e 0x1f605e8000801f 0x203cc0790001 0x48c00040bd81e2)))) (q (q (q (w 0xae015800081e3 0x2045c08b0001 0x8c000412382b6 0x7e00f845e8003) (w 0x2d2011c22d00e5 0x146c01284471982 0x178428e801680e7 0x5c65fa82f282b7)) (q (w 0x23dc3cb81190f1e 0xf5c22f8a91133e 0x1e6c394813f0dc6 0x5ce38380110f4e) (w 0x1e6c0b98013020d 0x106020887a820f 0xd443d2849f01a9 0x1e7c099879d134e))) (q (q (w 0x16ac0798073016e 0x1e843cb80410a2a 0xf7c1fb84030f26 0xf0c1fe83db167a) (w 0x443d382610f36 0x10609f86e30032 0x317a039ca9102e1 0x27344ca80fb0462)) (q (w 0x356548811910f6 0x21e411e82350325 0x148c3cf87a1002e 0x1e3c06a851b0a2a) (w 0x984548879300e6 0x1043cb80110f4e 0x4fc371879b020e 0x1e3a020c7290e0e)))))))) (q (q (q (q (q (q (q (w 0x1e9c06ac7070232 0x4cc5028aa28267 0x1044cf88f70652 0x1ca409f86e30f2e) (w 0x32ea099c0110e0e 0x36c06f80e1086a 0x12841d981330576 0x1ca409f86e30082)) (q (w 0x106383879b020e 0x2a7202bc0b100ad 0xdc46780c101ba 0x2a5446d80668163) (w 0x52c3ce40678082 0x148c31480510f3e 0xf4c3c781a70f42 0x6bc54780390ee6))) (q (q (w 0x1b8c07b846f0582 0x1e4c02082611522 0x1e5c2d580190e52 0x33a060c0110f4e) (w 0xf343cf889f06aa 0x8543d08bb9016a 0xcac492852310f6 0x2a6c4ce87730d9a)) (q (w 0x1b8c07b8a9500ce 0x1ca43c9804104c2 0x443d387970b56 0x2a5421a40678182) (w 0x23dc07d887a819f 0x37621480fa81b7 0x33e03380cf0081 0xacc02b40df9362)))) (q (q (q (w 0x10842148a4b11a6 0x48422f8129009e 0xdc01880b1119e 0x2674030809b0132) (w 0x30403380cf01be 0x104008879b0026 0x11bc54d8bce8063 0x2a4454d8092806f)) (q (w 0x23c3c780ef0f36 0x238401b87730512 0x1ca41308031016a 0x1e9c3cb85ab0f26) (w 0x233a020c87b0022 0x1e843ce80170366 0x145428f852308be 0x4c130879b133e))) (q (q (w 0xb1c4ce404f8f26 0x167c2d2803314ea 0x10a422f88cf096a 0x13c020879b0026) (w 0x1e7c1bf802a80af 0xd44038889f092e 0x15c3ce89cd0636 0x117c467847b0f42)) (q (w 0x4c130879b0852 0x16ac00c87930e52 0x10400887a70f2e 0xae01b8773009e) (w 0xc40b5836b0f1d 0xcc21a40578e52 0x117c46784b50b3e 0x15c4e680130f36))))) (q (q (q (q (w 0xdc3b9856d0056 0x9843cb804f0082 0x1dcc2b6805711ee 0x1e5c1308041006e) (w 0x14543c9402b809e 0x10a400f40338f42 0x103448d40378056 0x5ac07f80190186)) (q (w 0xf3401b843d0f2e 0x1e84019879301ee 0x1e3c13087290062 0xce01586e3025a) (w 0x12bc31c806d07f5 0x6402983d100fe 0x4b413080310f36 0x1ca401580f70066))) (q (q (w 0x4ec08b899c806f 0x1e743cf877302c2 0x267c28f851b0a46 0xce0198793006e) (w 0x12201bc51500a5 0x14c50c8a950072 0x21ec01b87a10026 0x16b401580f70032)) (q (w 0x1e3c13087290062 0x1e9a019c7930066 0x312019c0330022 0xedc057879d0692) (w 0x1e6c29283cd00a2 0x3dc3c980190dc6 0xb940f781d4806f 0xb4c02581250272)))) (q (q (q (w 0x15142a082a901e2 0x4c019879b07ba 0x5b41e588ea8083 0x10427c879f1762) (w 0x3f42f580370f42 0x27c068889b01de 0x16ac03580b70172 0x1e4c07b80110f4e)) (q (w 0x109c2508019072e 0x7c4cf842911ee 0xc43c887490f32 0xac37182610e52) (w 0x1ba01bc79b0f2e 0x1d9c05d836707c6 0x106c26b40418f3e 0x230c07e85f50606))) (q (q (w 0x2e41e3809f01a2 0x53c1a8806b0142 0x25140a540498a3e 0x12c400a80550a8e) (w 0x21ec02080490f3a 0x1e443a487990f4a 0xd7421e86e30062 0x26f43cb87a70b56)) (q (w 0x6407b87930f36 0x2b2c0f8899c8083 0x10407d80e308f6 0xac1308729137a) (w 0x109c22584510066 0x1063cd8037119e 0x39a024c36b0065 0x1e745d883bd06fe)))))) (q (q (q (q (q (w 0x6405b814f1136 0x1e4c07b8515079a 0x1043d0804910f6 0x114422787a70b56) (w 0x1b8c1308729006e 0x2462015c7970056 0x15409b4037826e 0x1262378af08083)) (q (w 0x12e194827b1161 0x144434188df0165 0x1461a28122809f 0x1441a340538376) (w 0x18602881c080af 0x1ea033c0510941 0x144004406b80a2 0x1b602880c48013))) (q (q (w 0x2bb2038c0510c71 0x14409c407b80a2 0x23e02881c480ff 0x5204cc051119d) (w 0x144179401580a2 0x27e02882128137 0x29aa057c05114c1 0x14404940b180a2)) (q (w 0x2e6028833e8127 0x3c205dc0510261 0x14462f40c180a2 0x31602886d68187) (w 0x1ca03ec05100f9 0xbec011405180a2 0x122011c22d0656 0x315a024c8db152a)))) (q (q (q (w 0x1f02039c7c301a6 0x1cb41998331092e 0xc742d480b5113e 0x33e0fc815b0b02) (w 0x1f4406780230eed 0x5e2011c4cb0022 0x283c51440cf845a 0x30d406789190076)) (q (w 0x8c3e78687095e 0x55a011c4cb0502 0xccc496815b0372 0x254265857d066e) (w 0xf043e0403b8f52 0x227c0d8820f00d2 0xccc19880b502ae 0x146c3e040cf866e))) (q (q (w 0x254265857d019e 0x1ea40aa803b045a 0x161c3e140238046 0x3404387a88077) (w 0x11c05580ef01fe 0x24443bb870b0876 0x244c3398523088e 0x16ac06983e9011a)) (q (w 0x1f043e887c30f8a 0xccc198803b0022 0xc7c01187c9066a 0xcd419980848047) (w 0x8e011872c808f 0x1b9a023c5b3008d 0x1d41e1849d085e 0x216c1e083bb090e))))) (q (q (q (q (w 0x34c62b86771136 0x161419b83330662 0x8c3e3851f0f86 0x1ea42d687d0810b) (w 0xf0c24e86a51126 0x1234243816700d2 0x216c05a83c10776 0xcc433b81a91136)) (q (w 0x21e28f83370666 0x2163e080850e59 0x1ea4055c5b30f89 0x16ac5d387d0819f) (w 0x216c05b80cf0f8a 0x1a6431f82910482 0xcc419b8521091a 0x1614042877702de))) (q (q (w 0x312068c0230f8e 0x6c4100821505f6 0x1f142d587d101a2 0x216c46c80b7019e) (w 0x14840b7848d0d32 0xcdc19880850eee 0x31601187c70b0a 0x8c140822d06f1)) (q (w 0xa1c62b40d1839a 0xeec33189a1091a 0x21c06885ed0786 0x161419b83330662) (w 0x8c3e3851f018a 0xccc24b872c810f 0x5bc2468697113e 0xcc419b87770a42)))) (q (q (q (w 0x1f0401187c70b0a 0x34404387c081a3 0x3141518896810f 0x216c05580b6818b) (w 0x1ddc290816f091a 0xcc404387a9018a 0x8c3e38585066e 0x1ea404f8776810f)) (q (w 0x21e0438095063a 0x216c05b85af0f89 0x1ddc18e816f091a 0x21c3e48519010a) (w 0xcc401187c70b0a 0x2343964023866e 0xcd419983310b56 0x443e887c30f8a))) (q (q (w 0x145c3e087c30b0e 0x1ddc18e80230f96 0x1ce039872c810b 0x25405080879186) (w 0x8c3e587c70a26 0x1ca046c7a90156 0x21c33140738352 0xccc35280690782)) (q (w 0x59c04687c1010a 0x144c0398697091a 0xcc419b80230f96 0xccc4f687c90f8e) (w 0x1a8c01187cb066e 0x4743e8407380e6 0x1ce042808d00e6 0x2c2408780b1154d))))))) (q (q (q (q (q (q (w 0x1040e6810b0206 0xa04067804180aa 0x1cc09380850046 0x2541ad87a8810f) (w 0x1f2c28a87c0811b 0x23404380b50046 0x1f14023872c812b 0x1043d480950672)) (q (w 0xa04011808500e6 0x27b400887d08083 0x1f2428880b7131a 0xcdc19980870082) (w 0xec04680230f96 0xee06580be8047 0x8e011801d0f21 0x9c40de808b04b5))) (q (q (w 0xe54060803c8083 0x2fc19e834100da 0x68402a81050082 0x3d40c381890102) (w 0x412023c005000e 0x15402380cd0082 0x62400380810342 0x50c03c404181ea)) (q (w 0x11e02a80f9020a 0x40568be90179 0x2a3400682090052 0x54023800b02ca) (w 0x15455a80130022 0x10407a80810342 0x13fc0354001803a 0x5fc14c81bd0172)))) (q (q (q (w 0xea402b8a450042 0x1f401b400d80aa 0x3e4008806b0c9e 0x2c08283eb001a) (w 0xda41b68395017e 0xea405d811500ae 0x452006c00100aa 0xcf400083a9112a)) (q (w 0x3aa006c055001a 0x2dc401f806b0b32 0x56008800100aa 0xbc016859b16f1) (w 0x3ac04580e5000e 0x54405f8b7106b2 0x402a81690c9e 0x2dc40354015802a))) (q (q (w 0x235419d8015802a 0x86008800100aa 0x154010834111a9 0x304108803c8043) (w 0x14560802f0a76 0xcf4000835901d6 0x136c008834101ce 0xa602a800d0042)) (q (w 0xa400880150001 0x36400581d2802b 0x8240de8919020a 0x39c03880bf0336) (w 0x15419d8a4506da 0x7ac26d80110002 0x54014800d0042 0x75406c8a468003))))) (q (q (q (q (w 0x273c327400d83b2 0x7400acab50316 0xfac138806f00c2 0x2fc002800b020a) (w 0x3640c281d8800b 0x24642cd85608017 0x2c05f81d502b2 0x5ec03f40218002)) (q (w 0x3e416e82db0042 0x2c08283eb00de 0x58a010c001000a 0x4d40a4806315f2) (w 0xb63b589e68053 0x7e00f811f08ad 0x29c00f40378152 0xdbc04b803701ca))) (q (q (w 0xcec21284b50926 0x7a44c8857b005a 0x82c01481d702be 0x4d4006817b0412) (w 0x4c0058021000e 0x1605f8001000a 0x4f404e863f0301 0x2e21e80330b0e)) (q (w 0x12c490859b13cd 0x6da006c15d1662 0xce446f82e900be 0x161c05a80b30016) (w 0xb2c012843d0066 0x7404c87030a9e 0x59c0028077001a 0xfac15980070936)))) (q (q (q (w 0x156c1f981b507c6 0x32005c00102ba 0x18c24d801511b6 0x9c4061800700ca) (w 0x1bc327815d01ca 0x1e22c81b50016 0x140578a450059 0x1606182f705ca)) (q (w 0x291424d80990211 0x279c2cd8328801b 0xbc02e401582ba 0x2cc425a808f0926) (w 0x30c17b800d002a 0x1164327815d04e2 0x39413880f9000a 0x1bc22c864f02ba))) (q (q (w 0x7400381b50016 0x1e00082ca800b 0x2e41f80010a9d 0x81a006c0250409) (w 0x940484015804a 0x86012809c803f 0x2ca014c0250141 0x9405a402d804a)) (q (w 0x5e0128016805f 0x55a019c0250069 0x940644035804a 0x9e0128026806f) (w 0x3e0118025001d 0x13a011c02502ed 0x94052403d804a 0xfe4d8807a804b)))))) (q (q (q (q (q (w 0xd602180450069 0x3ec0128bf502a1 0x1e4c015807d0002 0xfcc00985870c56) (w 0x1bda012c01d044a 0xaa020c6fd1906 0xde01b80830cce 0x201c3d3877f0f7d)) (q (w 0xde01b80188087 0x560a381450029 0x11bc00480b10935 0x2654a88db1902) (w 0x4c1168a19007d 0x2864061403f88de 0x1eba022c0130072 0x4aa007c7ff001e))) (q (q (w 0x12e0d78047952a 0x36c01582c51161 0xfcc008858710f6 0x3544ac404f803a) (w 0x10c06380330d8a 0x13c453802f11c2 0xce008801d07e6 0x5c021c46f008d)) (q (w 0xcc01580d3185e 0x229c1f9802f11c2 0xae027801d0022 0x5c5e480010bed) (w 0x1cf2005c00b007e 0x1ccc0228b8918fa 0xce00887430e5e 0x11e009825f0a8d)))) (q (q (q (w 0x11c02ac41f0b89 0x1ce44c0816f093a 0x2a5402480170066 0x1cbc3a181190dfe) (w 0x2684399872b0e52 0xb4014802b0d3e 0x229c00e804f0016 0x26a015c01107e6)) (q (w 0x11bc0048047852e 0x21ec47b8024809f 0x238401b40258056 0x13c0178003002e) (w 0x2df40088007008a 0x11600e80250056 0x11e237804b008d 0x4c01c8a1902a1))) (q (q (w 0xd4410c8bd08073 0xac40768997001a 0x268445f889b005e 0x20c307861111c2) (w 0x5c01c8003006e 0x2df40128045008e 0xac008801d0032 0x10a45b040198016)) (q (w 0x14564845f1232 0x4c0008a7708c2 0xe4023872f0e66 0xb434f802b16fa) (w 0x445a2801d004a 0x15201bc01901d2 0x1ce44c0816f093a 0xa401c89a1006e))))) (q (q (q (q (w 0x943948b7d002e 0x2d14397801d008e 0xac00c80e90e62 0x2243db40198022) (w 0x9601180270622 0x44225857b02b9 0x117c132803a8057 0x9c3da402b8056)) (q (w 0x46c40c40378ffa 0x11607e866c8077 0x1143ff8035062d 0x28c03784610076) (w 0xe5c1a5835307c6 0x19c210805b15ae 0xbc0d480010832 0x44003801f0d72))) (q (q (w 0x7e00c801b0b0e 0x4400981490055 0x21e456881008057 0x5c54a82bb018e) (w 0x161c005803f0072 0x6c0698011114e 0xd600c801d0062 0x118408680410dd9)) (q (w 0x2a4c15d812f079e 0x5c0a6846f02a2 0x404011806900ea 0x1a7c01788e1018e) (w 0x2c00888a7005a 0xc400d80d30b0e 0xd40018019003a 0x543fc800e8077)))) (q (q (q (w 0x309c01088d90106 0x2400b80230622 0xbc47080010076 0x161c0058011114e) (w 0x74018801b01a6 0x3e01a80030032 0x3c0128027003d 0x20c0118015184e)) (q (w 0xec0888009002e 0x236401788e10002 0x2c00888a70042 0xc400d80d30b0e) (w 0xd40018019003a 0x1bf444886d88013 0x54c1e783e30dda 0x11bc0a88a930576))) (q (q (w 0x1a403a8017029a 0x238406381010046 0x44453802f0672 0x6c06985870016) (w 0xc00c801d0062 0x14b4188400f806a 0x20c011800d17a2 0x5c01b816f1302)) (q (w 0xc004800f0086 0x227c47080d3006a 0x268401088d9005e 0x2c00888a70052) (w 0x6c00e80310b0e 0x118c06b40098032 0x187c39e803318fa 0x12430b8039002e))))))))) (q (q (q (q (w 0x46437f8141152a 0x1cbc3a187410e56 0x1a7c4d080090e66 0x44453802d0052) (w 0x7401885870016 0x1c42004c0190036 0xf423081131906 0x26c0868c4b1592)) (q (w 0x76c02888ad05d2 0x1a7c07780530126 0xbc016810111c2 0x2c0088001000e) (w 0xc400d80d30b0e 0x11c00b8083003a 0x645be80390006 0x1c5c02c86d8800f))) (q (q (w 0x227c456840b01e6 0x161c005802f0202 0xc400d80d30006 0x2f5a006c019003a) (w 0x340768997009a 0xc400d801100a2 0x11c00b8083003a 0x645be80390006)) (q (w 0xe3c076400d800e 0x85407784610202 0x345de80530056 0x440698083000e) (w 0x7401885870016 0xc02380170036 0x640048b7d0072 0x24645b0845e800f)))) (q (q (w 0x29dc23080051592 0xc02380130002 0x1ccc0048b7d0072 0x1c5a2802d0d3e) (w 0xc42c3800b0022 0x600c801b003a 0x439c816f0b89 0x1c5a280291342)) (q (w 0x11c5be80170072 0x161c00580110012 0x6400d801d0062 0x3744e381508003) (w 0x8225058a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h57 h76 h95 h96 h97 h111 h112 h125 h128
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u112 (R u96 (R u76 Z822 76) 96) 112)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u112 (R u111 Z2411 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2414 111) 112) 127)
  have u103 := (R u127 (R u112 (R u111 Z2416 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2418 111) 112) 127)
  have good : Claims4 f s2088318 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4129 u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1151,(R u98 Z2158 98),Z3341⟩,⟨Z319,Z1341,Z2602,Z3737⟩,⟨Z638,Z1534,Z2789,Z3941⟩,⟨Z953,Z1854,(R u63 Z3025 63),Z4027⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4153,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1210 96),(R u112 (R u76 Z2262 76) 112),Z3496⟩,⟨(R u1 Z421 1),(R (R Z1393 u95 95) u123 123),Z2653,Z3806⟩,⟨(R Z719 u80 80),(R u63 Z1573 63),(R u63 Z2824 63),Z3960⟩,⟨(R u82 Z1000 82),(R u34 Z1922 34),(R (R Z3119 u123 123) u128 128),Z4046⟩⟩,⟨⟨(R u1 Z207 1),Z1235,Z2336,Z3589⟩,⟨(R u76 Z498 76),(R u96 (R u76 Z1437 76) 96),Z2694,Z3868⟩,⟨(R (R (R Z800 u12 12) u32 32) u48 48),(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),(R Z3979 u79 79)⟩,⟨Z1052,(R Z1984 u47 47),Z3220,(R Z4079 u103 103)⟩⟩,⟨⟨Z287,Z1288,Z2488,Z3682⟩,⟨(R u76 Z611 76),(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),Z3900⟩,⟨(R u82 Z912 82),(R u34 Z1802 34),(R Z2990 u57 57),Z4007⟩,⟨(R u18 Z1087 18),(R Z2060 u103 103),(R u63 Z3245 63),(R (R Z4111 u57 57) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4141,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1156,Z2166,Z3449⟩,⟨(R (R Z348 u79 79) u103 103),Z1355,Z2616,Z3763⟩,⟨(R (R Z666 u79 79) u109 109),(R u96 Z1539 96),Z2800,Z3945⟩,⟨Z963,Z1867,Z3071,(R Z4031 u57 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,(R u112 (R u76 Z2268 76) 112),Z3536⟩,⟨(R u65 Z441 65),(R u96 Z1421 96),Z2664,Z3823⟩,⟨(R Z723 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2872,(R Z3964 u79 79)⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R u63 Z3126 63),Z4051⟩⟩,⟨⟨(R u65 Z225 65),Z1262,(R u112 Z2367 112),Z3596⟩,⟨Z512,Z1447,Z2699,Z3879⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2946,Z3983⟩,⟨Z1059,Z2017,(R (R Z3224 u125 125) u128 128),Z4093⟩⟩,⟨⟨Z300,(R u18 Z1305 18),(R Z2537 u97 97),Z3688⟩,⟨(R u76 Z615 76),Z1500,Z2756,(R Z3906 u103 103)⟩,⟨Z922,(R u98 Z1826 98),Z2997,(R Z4011 u57 57)⟩,⟨(R u82 Z1108 82),(R Z2089 u57 57),(R u63 Z3269 63),(R Z4116 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4145,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R (R Z1180 u95 95) u119 119),(R Z2191 u47 47),Z3464⟩,⟨Z392,Z1363,Z2630,Z3784⟩,⟨Z671,Z1545,(R u63 Z2808 63),(R Z3951 u109 109)⟩,⟨Z970,Z1877,Z3092,Z4036⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4161,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u96 Z1222 96),Z2294,Z3542⟩,⟨(R u65 Z449 65),(R u96 (R u76 Z1426 76) 96),Z2679,Z3830⟩,⟨Z738,(R u34 (R u1 Z1663 1) 34),Z2881,(R (R Z3970 u79 79) u107 107)⟩,⟨Z1023,(R u98 Z1948 98),(R u63 Z3139 63),Z4057⟩⟩,⟨⟨(R u65 Z232 65),Z1271,(R u112 Z2371 112),Z3635⟩,⟨Z530,Z1464,Z2722,Z3883⟩,⟨(R u82 (R u65 Z864 65) 82),Z1763,(R (R Z2959 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨Z1069,Z2030,(R u63 Z3232 63),Z4101⟩⟩,⟨⟨Z307,(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨Z621,Z1519,Z2768,Z3911⟩,⟨Z937,(R u98 Z1836 98),Z3004,Z4016⟩,⟨(R u82 Z1115 82),(R u34 Z2128 34),Z3323,(R Z4120 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4149,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1188,Z2223,Z3475⟩,⟨(R Z403 u80 80),Z1369,(R (R Z2645 u119 119) u123 123),Z3792⟩,⟨Z695,(R u63 Z1568 63),(R u63 Z2817 63),Z3956⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),Z3111,Z4042⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4165 u57 57),(R u76 Z187 76),(R u76 Z187 76)⟩,(R u96 Z1226 96),(R Z2300 u47 47),Z3575⟩,⟨(R (R Z483 u2 2) u12 12),(R u76 Z1430 76),Z2690,Z3858⟩,⟨(R Z748 u47 47),(R u34 (R Z1729 u2 2) 34),Z2897,(R Z3975 u79 79)⟩,⟨Z1038,Z1971,Z3198,Z4061⟩⟩,⟨⟨(R u65 Z239 65),Z1280,(R u112 (R u111 Z2462 111) 112),Z3661⟩,⟨(R (R Z564 u79 79) u107 107),Z1473,Z2733,Z3896⟩,⟨(R u82 Z906 82),(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z2964 u123 123) u125 125),(R Z3997 u109 109)⟩,⟨Z1075,(R u112 Z2054 112),(R u63 Z3238 63),(R Z4107 u103 103)⟩⟩,⟨⟨Z314,(R u82 Z1331 82),(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨Z631,(R u96 Z1529 96),Z2782,(R Z3915 u57 57)⟩,⟨Z949,(R u98 Z1840 98),Z3016,(R Z4022 u103 103)⟩,⟨Z1129,(R u98 Z2151 98),Z3333,(R Z4125 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z4130 u57 57) u109 109),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1153,(R u98 Z2160 98),Z3375⟩,⟨Z320,Z1343,Z2604,Z3738⟩,⟨Z643,Z1535,Z2793,Z3942⟩,⟨Z960,Z1855,(R u63 Z3035 63),Z4028⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4154,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1211,(R u76 Z2265 76),Z3500⟩,⟨(R u1 Z424 1),Z1394,Z2654,Z3808⟩,⟨(R Z720 u80 80),(R u96 Z1643 96),(R u63 Z2826 63),(R Z3961 u79 79)⟩,⟨(R u82 Z1007 82),Z1929,(R (R Z3120 u123 123) u128 128),(R Z4047 u57 57)⟩⟩,⟨⟨(R u1 Z211 1),Z1236,Z2337,Z3591⟩,⟨(R u76 Z501 76),(R u96 Z1438 96),Z2695,Z3873⟩,⟨(R (R (R Z803 u12 12) u32 32) u48 48),(R u98 Z1740 98),(R (R Z2907 u119 119) u128 128),(R Z3980 u79 79)⟩,⟨Z1053,Z2011,Z3221,(R Z4081 u107 107)⟩⟩,⟨⟨Z293,(R u18 Z1290 18),(R Z2512 u57 57),Z3683⟩,⟨(R (R u76 Z612 76) u80 80),(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z3901⟩,⟨(R u82 Z914 82),(R u34 Z1810 34),Z2992,Z4008⟩,⟨(R u18 Z1094 18),Z2064,(R u63 (R Z3247 u47 47) 63),(R Z4112 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1167,Z2174,Z3456⟩,⟨(R (R Z352 u79 79) u103 103),Z1356,Z2619,Z3765⟩,⟨(R (R Z667 u79 79) u109 109),(R u96 Z1540 96),Z2802,Z3947⟩,⟨Z964,Z1868,Z3085,Z4032⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1216 96),(R u76 Z2269 76),Z3538⟩,⟨(R u65 Z443 65),(R u76 Z1423 76),Z2665,Z3826⟩,⟨Z729,(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2875,(R Z3965 u79 79)⟩,⟨(R u82 Z1011 82),(R u98 Z1942 98),(R u63 Z3127 63),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z1265,(R u112 Z2368 112),Z3613⟩,⟨Z524,Z1452,Z2700,Z3880⟩,⟨(R u18 (R u1 Z840 1) 18),Z1751,Z2947,Z3984⟩,⟨Z1063,Z2018,(R (R Z3225 u125 125) u128 128),Z4095⟩⟩,⟨⟨Z302,(R u82 Z1316 82),(R Z2538 u97 97),Z3689⟩,⟨(R (R u76 Z616 76) u80 80),Z1507,Z2757,(R Z3907 u107 107)⟩,⟨Z926,(R u98 Z1827 98),Z2998,(R Z4012 u57 57)⟩,⟨(R u82 Z1109 82),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3317,(R Z4117 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4146,Z88,Z88⟩,(R (R Z1181 u95 95) u119 119),(R Z2193 u47 47),Z3465⟩,⟨Z398,Z1364,(R (R Z2641 u119 119) u123 123),Z3787⟩,⟨Z675,Z1546,(R u63 Z2811 63),Z3953⟩,⟨(R u18 Z971 18),Z1888,Z3093,(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4162 u57 57),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u96 Z1223 96),Z2295,Z3543⟩,⟨(R u65 Z450 65),(R u96 Z1427 96),Z2680,Z3832⟩,⟨Z741,(R u34 (R u1 Z1666 1) 34),Z2882,(R (R Z3971 u79 79) u109 109)⟩,⟨Z1025,(R u98 Z1949 98),(R u63 Z3140 63),Z4058⟩⟩,⟨⟨(R u65 Z233 65),Z1273,Z2374,Z3639⟩,⟨Z531,Z1469,Z2724,Z3884⟩,⟨(R u82 (R u65 Z866 65) 82),Z1764,(R (R Z2960 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨Z1070,(R Z2033 u48 48),(R u63 Z3233 63),(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨Z308,(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨Z622,Z1520,Z2778,Z3912⟩,⟨Z938,(R u98 Z1837 98),Z3007,Z4017⟩,⟨(R u82 Z1119 82),(R u34 Z2134 34),Z3325,(R (R Z4121 u57 57) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4150,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,Z2226,Z3488⟩,⟨(R Z405 u80 80),(R (R Z1389 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z3800⟩,⟨Z715,(R u63 Z1569 63),(R u63 Z2820 63),Z3957⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),Z3112,Z4043⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4166 u57 57),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1227,(R Z2302 u47 47),Z3577⟩,⟨(R u76 Z486 76),(R u96 (R u76 Z1432 76) 96),Z2691,Z3860⟩,⟨(R Z749 u47 47),(R u98 Z1735 98),Z2898,(R Z3976 u79 79)⟩,⟨Z1043,(R Z1979 u47 47),Z3199,(R Z4062 u57 57)⟩⟩,⟨⟨Z244,Z1282,(R u112 (R u111 Z2463 111) 112),Z3670⟩,⟨(R u76 Z601 76),Z1478,Z2736,(R Z3897 u79 79)⟩,⟨(R u82 Z907 82),(R (R (R Z1798 u97 97) u103 103) u107 107),Z2965,(R Z3998 u109 109)⟩,⟨Z1076,(R u112 Z2055 112),(R u63 Z3240 63),(R Z4108 u103 103)⟩⟩,⟨⟨Z315,(R u82 Z1332 82),(R u98 (R u82 Z2586 82) 98),Z3724⟩,⟨Z632,(R u96 Z1530 96),Z2783,Z3916⟩,⟨Z950,(R u98 Z1841 98),Z3017,(R Z4023 u107 107)⟩,⟨Z1130,(R u98 Z2152 98),Z3335,(R Z4126 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4131 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1154,(R u98 Z2161 98),Z3412⟩,⟨Z329,Z1344,Z2610,Z3739⟩,⟨Z650,Z1536,Z2794,Z3943⟩,⟨Z961,Z1860,(R u63 Z3036 63),Z4029⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4155 u57 57),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1212,(R u112 Z2266 112),Z3505⟩,⟨(R u65 Z434 65),Z1398,Z2655,Z3813⟩,⟨(R Z721 u80 80),(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2859,(R Z3962 u79 79)⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),Z4048⟩⟩,⟨⟨(R u1 Z212 1),Z1247,Z2338,Z3594⟩,⟨Z504,(R u96 (R u76 Z1439 76) 96),Z2696,Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),(R (R Z2909 u119 119) u128 128),Z3981⟩,⟨Z1057,Z2014,Z3222,(R Z4083 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1293 18),(R Z2513 u57 57),Z3684⟩,⟨(R (R u76 Z613 76) u80 80),(R (R Z1497 u95 95) u125 125),Z2753,Z3902⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1811 34),Z2994,Z4009⟩,⟨(R u82 Z1103 82),Z2065,(R u63 Z3265 63),(R Z4113 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4143,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1177 u95 95) u119 119),Z2184,Z3462⟩,⟨Z353,Z1357,Z2620,Z3773⟩,⟨(R (R Z668 u79 79) u109 109),(R u96 Z1541 96),Z2804,(R Z3949 u103 103)⟩,⟨Z966,Z1872,Z3086,Z4033⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4159 u57 57),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1217 96),Z2285,Z3539⟩,⟨(R u65 Z446 65),Z1424,Z2673,Z3828⟩,⟨Z735,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2878,(R Z3967 u79 79)⟩,⟨(R u82 Z1012 82),(R u98 Z1943 98),(R u63 Z3128 63),(R Z4054 u107 107)⟩⟩,⟨⟨(R u65 Z227 65),Z1267,(R u112 Z2369 112),Z3620⟩,⟨Z525,Z1453,Z2709,Z3881⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z2948,Z3985⟩,⟨Z1064,Z2021,(R (R Z3226 u125 125) u128 128),(R Z4097 u57 57)⟩⟩,⟨⟨Z304,(R u82 Z1319 82),(R Z2539 u97 97),Z3691⟩,⟨(R (R u76 Z617 76) u80 80),Z1509,Z2761,(R Z3908 u109 109)⟩,⟨Z934,(R u98 Z1828 98),Z3001,Z4014⟩,⟨(R u82 Z1113 82),Z2117,Z3318,(R Z4118 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4147 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1182,(R Z2195 u47 47),Z3467⟩,⟨(R Z401 u80 80),Z1366,(R (R Z2642 u119 119) u123 123),Z3789⟩,⟨Z687,Z1551,(R u63 Z2814 63),Z3954⟩,⟨(R u18 Z974 18),(R (R (R Z1900 u97 97) u103 103) u109 109),Z3094,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4163,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1224,(R Z2297 u47 47),Z3553⟩,⟨(R u65 Z452 65),(R u76 Z1428 76),Z2681,Z3847⟩,⟨(R Z746 u47 47),(R u34 (R u1 Z1668 1) 34),Z2883,(R Z3973 u79 79)⟩,⟨Z1032,(R u98 Z1950 98),Z3177,Z4059⟩⟩,⟨⟨(R u65 Z237 65),Z1274,Z2375,Z3641⟩,⟨(R u76 Z541 76),Z1470,Z2726,Z3885⟩,⟨(R u18 (R Z900 u2 2) 18),Z1769,(R (R Z2961 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨Z1072,(R u112 Z2051 112),(R u63 Z3234 63),(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨Z309,(R u82 Z1328 82),(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨Z628,(R u96 Z1527 96),Z2779,Z3913⟩,⟨Z941,(R u98 Z1838 98),Z3013,Z4018⟩,⟨(R u82 Z1120 82),(R u98 Z2145 98),Z3327,(R Z4122 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4151,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1192,Z2231,Z3489⟩,⟨Z406,(R (R Z1390 u95 95) u123 123),Z2647,Z3801⟩,⟨Z716,(R u63 Z1571 63),(R u63 Z2821 63),(R Z3958 u57 57)⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),Z3113,Z4044⟩⟩,⟨⟨⟨Z194,Z4167,Z194,Z194⟩,(R u96 Z1228 96),Z2329,Z3578⟩,⟨Z495,(R u96 Z1433 96),Z2692,Z3861⟩,⟨(R Z750 u47 47),(R u98 Z1736 98),Z2901,(R Z3977 u79 79)⟩,⟨Z1048,(R Z1982 u47 47),Z3200,Z4063⟩⟩,⟨⟨Z262,Z1285,(R u112 (R u111 Z2466 111) 112),Z3677⟩,⟨(R u76 Z606 76),Z1490,(R (R Z2747 u119 119) u125 125),Z3898⟩,⟨(R u82 Z909 82),Z1799,Z2977,Z4005⟩,⟨(R u18 Z1077 18),Z2056,(R u63 Z3241 63),(R Z4109 u103 103)⟩⟩,⟨⟨Z317,(R u82 Z1334 82),(R u98 (R u82 Z2587 82) 98),Z3733⟩,⟨Z633,Z1532,Z2787,Z3917⟩,⟨Z951,Z1850,(R u63 Z3023 63),(R Z4024 u109 109)⟩,⟨Z1135,(R u98 Z2154 98),Z3337,(R Z4127 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4132 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1155,(R u98 Z2163 98),Z3445⟩,⟨Z332,Z1349,Z2615,Z3756⟩,⟨Z652,(R u96 Z1538 96),Z2799,Z3944⟩,⟨Z962,Z1866,(R u63 Z3037 63),Z4030⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1213 96),(R u112 (R u76 Z2267 76) 112),Z3517⟩,⟨(R u65 Z440 65),Z1403,Z2656,Z3817⟩,⟨Z722,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2871,(R Z3963 u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R Z3123 u128 128),Z4049⟩⟩,⟨⟨(R u1 Z213 1),(R Z1259 u57 57),Z2339,Z3595⟩,⟨(R Z510 u66 66),(R u76 Z1440 76),Z2697,Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2910 u119 119) u128 128),Z3982⟩,⟨Z1058,Z2015,Z3223,Z4091⟩⟩,⟨⟨(R Z298 u66 66),(R u18 Z1303 18),Z2525,Z3686⟩,⟨(R (R u76 Z614 76) u80 80),(R (R Z1499 u95 95) u125 125),Z2755,Z3904⟩,⟨Z917,(R u34 Z1813 34),Z2995,Z4010⟩,⟨(R u82 Z1107 82),Z2077,(R u63 Z3266 63),(R (R Z4114 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4144,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1179 u95 95) u119 119),Z2185,Z3463⟩,⟨Z386,Z1361,Z2624,Z3774⟩,⟨(R (R Z670 u79 79) u109 109),(R u96 Z1542 96),Z2805,(R Z3950 u107 107)⟩,⟨Z967,Z1875,Z3088,Z4034⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,Z2293,Z3540⟩,⟨(R u65 Z447 65),(R u96 Z1425 96),Z2678,Z3829⟩,⟨Z736,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2880,(R (R Z3969 u79 79) u103 103)⟩,⟨Z1021,(R u98 Z1944 98),(R u63 Z3138 63),(R Z4055 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1268,(R u112 Z2370 112),Z3632⟩,⟨Z529,Z1455,Z2721,Z3882⟩,⟨(R u82 (R u65 Z862 65) 82),Z1754,Z2958,Z3986⟩,⟨Z1065,Z2027,(R (R Z3227 u125 125) u128 128),Z4099⟩⟩,⟨⟨Z305,(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨Z618,Z1510,Z2767,Z3910⟩,⟨Z935,(R u98 Z1829 98),Z3003,Z4015⟩,⟨(R u82 Z1114 82),(R u34 Z2122 34),Z3321,(R Z4119 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4148 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1186,(R Z2196 u47 47),Z3469⟩,⟨Z402,Z1367,(R Z2643 u119 119),Z3791⟩,⟨Z693,(R u63 Z1566 63),(R u63 Z2815 63),Z3955⟩,⟨(R u18 Z983 18),Z1905,Z3096,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4164,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u96 Z1225 96),(R Z2299 u47 47),Z3574⟩,⟨Z455,Z1429,Z2682,Z3854⟩,⟨(R Z747 u47 47),(R u34 (R u1 Z1669 1) 34),Z2884,(R Z3974 u79 79)⟩,⟨Z1037,Z1959,Z3196,Z4060⟩⟩,⟨⟨(R u65 Z238 65),Z1277,(R Z2380 u109 109),Z3642⟩,⟨(R u76 Z546 76),Z1471,Z2732,Z3886⟩,⟨(R u82 Z903 82),Z1782,(R Z2963 u125 125),(R Z3996 u107 107)⟩,⟨Z1074,(R u112 Z2052 112),(R u63 Z3236 63),(R Z4106 u103 103)⟩⟩,⟨⟨Z310,(R u82 Z1329 82),(R u98 (R u82 Z2577 82) 98),Z3721⟩,⟨Z630,(R u96 Z1528 96),Z2781,Z3914⟩,⟨Z948,(R u98 Z1839 98),Z3015,Z4020⟩,⟨(R u82 Z1121 82),(R u98 Z2148 98),Z3328,(R Z4123 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1198,(R u112 Z2261 112),Z3495⟩,⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),Z2652,Z3803⟩,⟨(R Z718 u80 80),(R u63 Z1572 63),(R u63 Z2823 63),Z3959⟩,⟨(R u82 Z999 82),(R u34 Z1917 34),(R (R Z3118 u123 123) u128 128),Z4045⟩⟩,⟨⟨(R u1 Z206 1),Z1231,Z2335,Z3579⟩,⟨(R u76 Z497 76),(R u76 Z1436 76),Z2693,Z3866⟩,⟨Z779,(R u98 Z1737 98),Z2904,(R (R Z3978 u57 57) u79 79)⟩,⟨Z1051,(R Z1983 u47 47),Z3201,Z4064⟩⟩,⟨⟨(R Z268 u2 2),Z1286,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3680⟩,⟨(R u76 Z607 76),(R Z1494 u95 95),(R (R Z2748 u119 119) u125 125),Z3899⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),Z2978,Z4006⟩,⟨(R u18 Z1083 18),(R u112 Z2057 112),(R u63 Z3243 63),(R Z4110 u103 103)⟩⟩,⟨⟨Z318,Z1337,Z2594,Z3735⟩,⟨Z634,Z1533,Z2788,(R Z3940 u79 79)⟩,⟨Z952,Z1852,(R u63 Z3024 63),Z4026⟩,⟨Z1141,(R u98 Z2157 98),Z3339,(R Z4128 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
