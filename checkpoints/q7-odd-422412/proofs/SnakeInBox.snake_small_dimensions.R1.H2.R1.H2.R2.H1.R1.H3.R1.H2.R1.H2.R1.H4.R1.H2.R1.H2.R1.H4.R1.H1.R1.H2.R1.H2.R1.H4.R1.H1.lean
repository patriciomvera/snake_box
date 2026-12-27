import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s878853 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4094124061) (lf 8121032777) (lf 1835203)) (node (lf 1253401) (lf 1486229663507824650) (lf 9224480056519836844210) (lf 1253401)) (node (lf 127005338427527) (lf 14564368595) (lf 139104664527069) (lf 127005338427527)) (node (lf 63225878470707) (lf 139103322218709) (lf 14631010332) (lf 63225878470707))) (node (node (lf 10134610055) (lf 12819325103) (lf 130307900334283) (lf 1786070)) (node (lf 120409073885339) (lf 6241755211) (lf 139104664576213) (lf 120409073885339)) (node (lf 58827831877675) (lf 135804116164759) (lf 2023615) (lf 58827831877675)) (node (lf 12685058227) (lf 123709622460577) (lf 1835171) (lf 12685058227))) (node (node (lf 13624270987) (lf 1876169) (lf 139104127639757) (lf 1835109)) (node (lf 10805805208) (lf 131405666967695) (lf 16577781975) (lf 10805805208)) (node (lf 8633913990596238000266) (lf 136903762043033) (lf 3326251) (lf 8633913990596238000266)) (node (lf 9076653869361651925158) (lf 8929278099347788546210) (lf 15369355310) (lf 9076653869361651925158))) (node (node (lf 12013723795) (lf 8486430125394151096454) (lf 7248609360) (lf 133056611369066)) (node (lf 1482925) (lf 120410953392339) (lf 16980599019) (lf 1482925)) (node (lf 96218744414351) (lf 138003407855771) (lf 3162467) (lf 96218744414351)) (node (lf 105016045559987) (lf 128108608413863) (lf 138550679928886) (lf 105016045559987)))) (node (node (node (lf 1597575) (lf 8389107765) (lf 128108608430249) (lf 16241942642)) (node (lf 119307817394327) (lf 129207314784459) (lf 9224480055968940048562) (lf 119307817394327)) (node (lf 8486285992611741450374) (lf 16443449557) (lf 9445872513900345131196) (lf 8486285992611741450374)) (node (lf 133602945179827) (lf 139103322218653) (lf 133051376877596) (lf 133602945179827))) (node (node (lf 13355901063) (lf 614467) (lf 8781713157805590528170) (lf 15436791910)) (node (lf 981886983751221386) (lf 14027432139) (lf 136905641074869) (lf 981886983751221386)) (node (lf 90068884478223274941366282) (lf 1108004270018969750) (lf 17249050849) (lf 90068884478223274941366282)) (node (lf 16443220149) (lf 1013430876934635680) (lf 16241680498) (lf 16443220149))) (node (node (lf 7453250302387237781643) (lf 1026937276964864194) (lf 1135037413930598604) (lf 16242180210)) (node (lf 811043) (lf 1071971074416656582) (lf 2039929) (lf 811043)) (node (lf 15906218155) (lf 136904298930377) (lf 3195205) (lf 15906218155)) (node (lf 9076653868811560468630) (lf 958565) (lf 136351119769646) (lf 9076653868811560468630))) (node (node (lf 14161436819) (lf 5973286983) (lf 1990771) (lf 138554706460786)) (node (lf 1368103) (lf 133605361377491) (lf 16846315739) (lf 1368103)) (node (lf 8781505959783715651726) (lf 1126020867820175514) (lf 3187075) (lf 8781505959783715651726)) (node (lf 103916399583387) (lf 9076870068535266394310) (lf 14631256122) (lf 103916399583387)))) (node (node (node (lf 1335443) (lf 103916399599773) (lf 1117020815994978472) (lf 1786062)) (node (lf 1269787) (lf 120410416439435) (lf 66528306159669) (lf 1269787)) (node (lf 12416524455) (lf 9003002018649834406036) (lf 2105595) (lf 12416524455)) (node (lf 133602945163411) (lf 9298154428528259072156) (lf 12215148598) (lf 133602945163411))) (node (node (lf 1812062219) (lf 1728707) (lf 1941613) (lf 16913186940)) (node (lf 121508719763613) (lf 15906513101) (lf 9298276040562678857908) (lf 121508719763613)) (node (lf 129205167038635) (lf 123709622509781) (lf 3195139) (lf 129205167038635)) (node (lf 3691397142) (lf 1859683) (lf 102266258800686) (lf 3691397142))) (node (node (lf 385039) (lf 127007486189767) (lf 16040943847) (lf 15705350250)) (node (lf 1859747) (lf 1071970524325265550) (lf 8121024600) (lf 1859747)) (node (lf 15906218125) (lf 9150562459341049888920) (lf 3211591) (lf 15906218125)) (node (lf 136901614182553) (lf 2007269) (lf 13825916982) (lf 136901614182553))) (node (node (lf 3691192343) (lf 14564270279) (lf 63228495937586) (lf 3691192343)) (node (lf 30239724199943) (lf 8043744303020015894674) (lf 16846119099) (lf 30239724199943)) (node (lf 11879694504) (lf 123709890977997) (lf 15033630744) (lf 11879694504)) (node (lf 102816351084699) (lf 9076870068535266164902) (lf 128655343566906) (lf 102816351084699)))) (node (node (node (lf 1543626759) (lf 139100905906333) (lf 59380809154602) (lf 15705161834)) (node (lf 102814874558611) (lf 8634004080183119200394) (lf 68727597867061) (lf 102814874558611)) (node (lf 15637881001) (lf 135804250415303) (lf 2056439) (lf 15637881001)) (node (lf 8929061900174174208146) (lf 141302345474257) (lf 1753123) (lf 8929061900174174208146))) (node (node (lf 10403029131) (lf 1679555) (lf 68726792478765) (lf 15705260138)) (node (lf 221207) (lf 131405666967755) (lf 16712130743) (lf 221207)) (node (lf 129204361715851) (lf 136904298930391) (lf 3178789) (lf 129204361715851)) (node (lf 101717107859607) (lf 106994141370980030466244642) (lf 14362722350) (lf 101717107859607))) (node (node (lf 1812127763) (lf 118211393151111) (lf 16040911023) (lf 128658296356966)) (node (lf 1482915) (lf 114912791199944) (lf 9445854497302812229816) (lf 1482915)) (node (lf 3154460686) (lf 138003542139083) (lf 3162451) (lf 3154460686)) (node (lf 32989308665898) (lf 57181517660198) (lf 126456051843126) (lf 32989308665898))) (node (node (lf 118209782145171) (lf 14027399305) (lf 134706483585203) (lf 118209782145171)) (node (lf 88859811120682653817520134) (lf 6241820755) (lf 68727262249020) (lf 88859811120682653817520134)) (node (lf 63225610018867) (lf 121510733455517) (lf 138548666662936) (lf 63225610018867)) (node (lf 9224227823600260169882) (lf 7047274569) (lf 1753155) (lf 9224227823600260169882))))) (node (node (node (node (lf 1138823) (lf 8389107771) (lf 8121032745) (lf 1876163)) (node (lf 88520954929301) (lf 120410416455883) (lf 9224480056519836713138) (lf 88520954929301)) (node (lf 127005875298439) (lf 14832804051) (lf 139104664395965) (lf 127005875298439)) (node (lf 63225610002451) (lf 123709890928797) (lf 15033663516) (lf 63225610002451))) (node (node (lf 11208351879) (lf 12819292335) (lf 129207851638955) (lf 1835222)) (node (lf 120409073868947) (lf 6241787981) (lf 139104664576181) (lf 120409073868947)) (node (lf 32438747488267) (lf 1108004270019068102) (lf 1958079) (lf 32438747488267)) (node (lf 16443154611) (lf 141302345441441) (lf 1876131) (lf 16443154611))) (node (node (lf 11476885643) (lf 1745101) (lf 139104127639725) (lf 1876192)) (node (lf 319523) (lf 131405532717255) (lf 16577781943) (lf 319523)) (node (lf 1417261) (lf 136904298930389) (lf 3162419) (lf 1417261)) (node (lf 9076653869361651925142) (lf 827491) (lf 126455514972206) (lf 9076653869361651925142))) (node (node (lf 14161207443) (lf 8486466154191170060422) (lf 884840) (lf 136355146301546)) (node (lf 1876141) (lf 133605092925651) (lf 16980599003) (lf 1876141)) (node (lf 105015105904783) (lf 1126020867820241098) (lf 3309923) (lf 105015105904783)) (node (lf 105016045559963) (lf 131407143526599) (lf 13087752250) (lf 105016045559963)))) (node (node (node (lf 1204363) (lf 8389107757) (lf 136904835670185) (lf 16644595832)) (node (lf 119309428007063) (lf 120410282221707) (lf 2007157) (lf 119309428007063)) (node (lf 8486322021408760414342) (lf 14564368533) (lf 9445872513900345000124) (lf 8486322021408760414342)) (node (lf 133603213615283) (lf 139103053717661) (lf 138548935098396) (lf 133603213615283))) (node (node (lf 13356032135) (lf 811075) (lf 9224444023324234301610) (lf 15705227370)) (node (lf 88521223397517) (lf 14832738507) (lf 9298276040563618513076) (lf 88521223397517)) (node (lf 102816082665643) (lf 1108003719927611542) (lf 17249018081) (lf 102816082665643)) (node (lf 16443154581) (lf 1153045214430691488) (lf 16644333688) (lf 16443154581))) (node (node (lf 95118293049483) (lf 1630279) (lf 1135037413930598572) (lf 16644833400)) (node (lf 1368227) (lf 936862535504150670) (lf 66528238960728) (lf 1368227)) (node (lf 12685025453) (lf 123709622395033) (lf 3260741) (lf 12685025453)) (node (lf 136901614297269) (lf 1876195) (lf 138550143057966) (lf 136901614297269))) (node (node (lf 954862087250813074) (lf 5973352521) (lf 63779392733266) (lf 138555109113976)) (node (lf 30239724216359) (lf 120410953375891) (lf 16846315707) (lf 30239724216359)) (node (lf 8781505959783715618958) (lf 1126020317460381850) (lf 3219847) (lf 8781505959783715618958)) (node (lf 105015911276715) (lf 9076870068535266394278) (lf 15033909306) (lf 105015911276715)))) (node (node (node (lf 1597587) (lf 139100906021037) (lf 1925227) (lf 1835214)) (node (lf 3959660571) (lf 129206509461643) (lf 68727329415253) (lf 3959660571)) (node (lf 15637749927) (lf 119311441748167) (lf 2105591) (lf 15637749927)) (node (lf 133603213598867) (lf 123709890961617) (lf 12483584058) (lf 133603213598867))) (node (node (lf 2885902347) (lf 1859779) (lf 8389501035) (lf 1835226)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 16712130803) (lf 8117414157133615939732)) (node (lf 129204227498123) (lf 136903762043093) (lf 3293443) (lf 129204227498123)) (node (lf 3691298838) (lf 63229100089443) (lf 11677491246) (lf 3691298838))) (node (node (lf 113811198697611) (lf 127008023060679) (lf 16040943823) (lf 16242221170)) (node (lf 10773348927599370633250) (lf 1712209) (lf 136904835801273) (lf 10773348927599370633250)) (node (lf 8707709976289488486540) (lf 121510733439179) (lf 3342663) (lf 8707709976289488486540)) (node (lf 833265998702641304) (lf 1892455) (lf 14362787894) (lf 833265998702641304))) (node (node (lf 118207768879251) (lf 15638012103) (lf 135806129692883) (lf 118207768879251)) (node (lf 56628540203047) (lf 8929188018558074372242) (lf 9298289549712696230074) (lf 56628540203047)) (node (lf 11879678120) (lf 139103322218715) (lf 126454038577176) (lf 11879678120)) (node (lf 9224227824150620029098) (lf 9076870067985174806694) (lf 136351925076026) (lf 9224227824150620029098)))) (node (node (node (lf 2617368583) (lf 851282596235411612) (lf 58830449360938) (lf 16242032754)) (node (lf 120407060603027) (lf 8634058123378647646346) (lf 139104933028083) (lf 120407060603027)) (node (lf 1400875) (lf 119311441649815) (lf 2056431) (lf 1400875)) (node (lf 1482805) (lf 123709890896033) (lf 1753251) (lf 1482805))) (node (node (lf 13624254603) (lf 1745091) (lf 59930564993069) (lf 16242131058)) (node (lf 221199) (lf 114912858300559) (lf 16577880295) (lf 221199)) (node (lf 129205167022219) (lf 123709622509721) (lf 3309861) (lf 129205167022219)) (node (lf 105015642841239) (lf 133606435250403) (lf 14631157806) (lf 105015642841239))) (node (node (lf 5570453523) (lf 127007486173319) (lf 16040714415) (lf 133056342933606)) (node (lf 1417385) (lf 123159329734856) (lf 9187586568371679461560) (lf 1417385)) (node (lf 3154427918) (lf 121510733373595) (lf 3211609) (lf 3154427918)) (node (lf 32989308665882) (lf 57181517430822) (lf 128655075131446) (lf 32989308665882))) (node (node (lf 118209782145159) (lf 15638143177) (lf 138005018468531) (lf 118209782145159)) (node (lf 127005875314855) (lf 6241853525) (lf 68727262117948) (lf 127005875314855)) (node (lf 63225878454323) (lf 139103053766861) (lf 100066027552796) (lf 63225878454323)) (node (lf 1548349) (lf 7047274537) (lf 1753283) (lf 1548349))))) (node (node (node (node (lf 1204359) (lf 68723570860085) (lf 136904835915977) (lf 15436636262)) (node (lf 88520954929289) (lf 129206509478091) (lf 9076897096180008894642) (lf 88520954929289)) (node (lf 6715398561535624495238) (lf 16443416787) (lf 139104127525053) (lf 6715398561535624495238)) (node (lf 92484965266054652776169490) (lf 139103322218701) (lf 15369207836) (lf 92484965266054652776169490))) (node (node (lf 13355835527) (lf 105015844192430) (lf 9224444023324234498250) (lf 1753189)) (node (lf 120409073868939) (lf 7315529805) (lf 139104933028053) (lf 120409073868939)) (node (lf 58827831894059) (lf 972895731106496662) (lf 1153058960071049406) (lf 58827831894059)) (node (lf 12685090997) (lf 141302345375905) (lf 15436374118) (lf 12685090997))) (node (node (lf 13624369291) (lf 1876173) (lf 130307900154029) (lf 15436873830)) (node (lf 352291) (lf 113813078204559) (lf 16577650871) (lf 352291)) (node (lf 11879686315) (lf 123709622493337) (lf 3350935) (lf 11879686315)) (node (lf 9076626847213796245654) (lf 860261) (lf 128654538260526) (lf 9076626847213796245654))) (node (node (lf 12013756563) (lf 1646665) (lf 884816) (lf 138554169589866)) (node (lf 1876149) (lf 118211795902611) (lf 16980598971) (lf 1876149)) (node (lf 105015105872015) (lf 990912328639266970) (lf 3342691) (lf 105015105872015)) (node (lf 103916399648939) (lf 131407143526567) (lf 13825949754) (lf 103916399648939)))) (node (node (node (lf 1335435) (lf 8389107741) (lf 1117020816129425576) (lf 16913031292)) (node (lf 101715631349909) (lf 129206375243915) (lf 68727597867123) (lf 101715631349909)) (node (lf 1384489) (lf 16443482325) (lf 9445872513899808129212) (lf 1384489)) (node (lf 102816619585683) (lf 139103053652125) (lf 11677319203) (lf 102816619585683))) (node (node (lf 7305658333200028598407) (lf 1630403) (lf 9224435015574619766954) (lf 16242098290)) (node (lf 103914654638235) (lf 15906480331) (lf 9150688575524852891828) (lf 103914654638235)) (node (lf 129204361732267) (lf 1777753) (lf 141304157634784) (lf 129204361732267)) (node (lf 1499191) (lf 1153045214430625952) (lf 16912769148) (lf 1499191))) (node (node (lf 112161729912970) (lf 1468213065706651654) (lf 1067481769849749676) (lf 16913268860)) (node (lf 1400995) (lf 1071971074416656526) (lf 8121122920) (lf 1400995)) (node (lf 15906250925) (lf 136904298930329) (lf 3293509) (lf 15906250925)) (node (lf 136901614297257) (lf 1908965) (lf 102266795671606) (lf 136901614297257))) (node (node (lf 954862087519248530) (lf 7047094345) (lf 63779392733234) (lf 954862087519248530)) (node (lf 56628003282983) (lf 133605092909203) (lf 16846250203) (lf 56628003282983)) (node (lf 8781505959233624260750) (lf 1810525) (lf 102264782405656) (lf 8781505959233624260750)) (node (lf 105015911276699) (lf 8781695141208057757862) (lf 15369453626) (lf 105015911276699)))) (node (node (node (lf 873787397950750854) (lf 139100906021021) (lf 59380809351242) (lf 1876174)) (node (lf 3959644179) (lf 129207314768011) (lf 68727329415221) (lf 3959644179)) (node (lf 12416589993) (lf 135804250415315) (lf 2105583) (lf 12416589993)) (node (lf 6863008549520194945170) (lf 141302345474265) (lf 1597603) (lf 6863008549520194945170))) (node (node (lf 5033517067) (lf 11953940565911115726914) (lf 7315742797) (lf 1876186)) (node (lf 8117414155484147122316) (lf 8707854109071898132620) (lf 16712130791) (lf 8117414155484147122316)) (node (lf 102816082649227) (lf 119311441764505) (lf 3326211) (lf 102816082649227)) (node (lf 101717107957911) (lf 106993846205060452603936802) (lf 13087653934) (lf 101717107957911))) (node (node (lf 113811198697607) (lf 118210990497927) (lf 16040943791) (lf 16644874360)) (node (lf 1384611) (lf 123709085573325) (lf 9445854497302812360920) (lf 1384611)) (node (lf 1433647) (lf 138003542139091) (lf 3162443) (lf 1433647)) (node (lf 1531963) (lf 57731273482279) (lf 14631223350) (lf 1531963))) (node (node (lf 118207768879239) (lf 14564335817) (lf 134706483716307) (lf 118207768879239)) (node (lf 56628003266567) (lf 8929206032956583854226) (lf 2072701) (lf 56628003266567)) (node (lf 1466419) (lf 123709890977949) (lf 133051108442136) (lf 1466419)) (node (lf 9224227824150620029082) (lf 1908841) (lf 138550948364346) (lf 9224227824150620029082)))) (node (node (node (lf 4765048839) (lf 1135011022027194524) (lf 131407546245323) (lf 16644685944)) (node (lf 102814874558603) (lf 1679437) (lf 136905641320661) (lf 102814874558603)) (node (lf 32438747504683) (lf 135804116164807) (lf 2056383) (lf 32438747504683)) (node (lf 7852171315) (lf 141302345474209) (lf 1786019) (lf 7852171315))) (node (node (lf 10403045515) (lf 1679561) (lf 8389501005) (lf 16644784248)) (node (lf 1745010702) (lf 131405666967751) (lf 16577880279) (lf 1745010702)) (node (lf 6862972516324592599178) (lf 136903762043081) (lf 3326245) (lf 6862972516324592599178)) (node (lf 100617327796375) (lf 8634112179769926238370) (lf 15033810990) (lf 100617327796375))) (node (node (lf 10403094675) (lf 127008023044231) (lf 1076488969238724782) (lf 136354877866086)) (node (lf 1482921) (lf 1728595) (lf 9445854497302006923448) (lf 1482921)) (node (lf 25841342136334) (lf 138003407855819) (lf 3277145) (lf 25841342136334)) (node (lf 32989308600346) (lf 56631426072614) (lf 133053121708086) (lf 32989308600346))) (node (node (lf 819738705199775878) (lf 8560262142083443769480) (lf 133605898215603) (lf 819738705199775878)) (node (lf 100617059360903) (lf 7852466261) (lf 68726725247036) (lf 100617059360903)) (node (lf 63225475784723) (lf 121510733389981) (lf 102265050841116) (lf 63225475784723)) (node (lf 4094124085) (lf 66527500755017) (lf 1786051) (lf 4094124085))))) (node (node (node (node (lf 1335431) (lf 68723570860061) (lf 136904835915945) (lf 15705071722)) (node (lf 101715631349911) (lf 113813212455051) (lf 9224471048769685307570) (lf 101715631349911)) (node (lf 8486322024707362447522) (lf 14832836821) (lf 9445872513900345131228) (lf 8486322024707362447522)) (node (lf 102816619602099) (lf 123709890863261) (lf 126454307012636) (lf 102816619602099))) (node (node (lf 11208417415) (lf 581699) (lf 9224444023324234498218) (lf 1876182)) (node (lf 837755303000948874) (lf 7315628109) (lf 139104933028021) (lf 837755303000948874)) (node (lf 58827026554891) (lf 1108004270019068054) (lf 17249050873) (lf 58827026554891)) (node (lf 16443187381) (lf 1153045214430691536) (lf 15704809578) (lf 16443187381))) (node (node (lf 13624500363) (lf 1876181) (lf 139104127393965) (lf 15705309290)) (node (lf 417827) (lf 131405532717199) (lf 9150697582724241866934) (lf 417827)) (node (lf 12684992683) (lf 136903762026649) (lf 3178821) (lf 12684992683)) (node (lf 9076653869361651826838) (lf 893029) (lf 133052584837166) (lf 9076653869361651826838))) (node (node (lf 14161240211) (lf 5436416071) (lf 852048) (lf 136355683172466)) (node (lf 1026919682631073954) (lf 133605361361107) (lf 16846315755) (lf 1026919682631073954)) (node (lf 8781505959783715651750) (lf 1126020867820241050) (lf 3285391) (lf 8781505959783715651750)) (node (lf 103916399648923) (lf 127008828350631) (lf 14362820666) (lf 103916399648923)))) (node (node (node (lf 1597579) (lf 139100906021045) (lf 1049465172316979368) (lf 1753294)) (node (lf 7969822186296669536392) (lf 129207314800843) (lf 66528306159701) (lf 7969822186296669536392)) (node (lf 11879653543) (lf 16443416725) (lf 9335178535360133824700) (lf 11879653543)) (node (lf 133603213631667) (lf 8265136760400524181660) (lf 11678277678) (lf 133603213631667))) (node (node (lf 92919001325703) (lf 1663171) (lf 9224444022773874507946) (lf 16644751480)) (node (lf 121506840682651) (lf 14832771277) (lf 9298262528114529304756) (lf 121506840682651)) (node (lf 102815948431499) (lf 1549287205720621080) (lf 3162371) (lf 102815948431499)) (node (lf 3691397158) (lf 1153045214162190496) (lf 100067235512366) (lf 3691397158))) (node (node (lf 1171471) (lf 118211393167559) (lf 1135037413527748780) (lf 15436914790)) (node (lf 1466531) (lf 1071971074416623758) (lf 8121122904) (lf 1466531)) (node (lf 15906349229) (lf 136903761928345) (lf 3342661) (lf 15906349229)) (node (lf 136901614297241) (lf 1941733) (lf 13087719478) (lf 136901614297241))) (node (node (lf 1237015) (lf 14027399367) (lf 63779392602162) (lf 1237015)) (node (lf 56628540153895) (lf 133605361344659) (lf 16846250171) (lf 56628540153895)) (node (lf 11879694508) (lf 123709890978005) (lf 14362542104) (lf 11879694508)) (node (lf 105015911211163) (lf 9076843046387410583718) (lf 126456320278586) (lf 105015911211163)))) (node (node (node (lf 1105927) (lf 139100905971869) (lf 59380809351210) (lf 15436726374)) (node (lf 3959644171) (lf 8043708269824413548682) (lf 68727597867093) (lf 3959644171)) (node (lf 15637815465) (lf 119311441748119) (lf 2105535) (lf 15637815465)) (node (lf 8929043885775664726162) (lf 123709890961569) (lf 1687715) (lf 8929043885775664726162))) (node (node (lf 9597722763) (lf 1646787) (lf 7315742765) (lf 15436824678)) (node (lf 8117414157133615890572) (lf 114912858300615) (lf 16712130775) (lf 8117414157133615890572)) (node (lf 129205167055019) (lf 123709622509769) (lf 3350935) (lf 129205167055019)) (node (lf 105015777091735) (lf 106994141352965631956762658) (lf 13825851438) (lf 105015777091735))) (node (node (lf 95667109314694) (lf 127008023109831) (lf 16040911055) (lf 16913309820)) (node (lf 1417379) (lf 123709085573321) (lf 9445854497302812360888) (lf 1417379)) (node (lf 3154460710) (lf 121510733439131) (lf 3342667) (lf 3154460710)) (node (lf 33539064487979) (lf 57181517660230) (lf 15033876534) (lf 33539064487979))) (node (node (lf 118209782161559) (lf 15638077641) (lf 134706483716275) (lf 118209782161559)) (node (lf 56628540137479) (lf 1744981) (lf 68727262249052) (lf 56628540137479)) (node (lf 32439284441139) (lf 139103053766869) (lf 136349643374616) (lf 32439284441139)) (node (lf 9224227824150619963546) (lf 8121032807) (lf 1687747) (lf 9224227824150619963546)))) (node (node (node (lf 10134560903) (lf 12819325111) (lf 131407546245291) (lf 16913121404)) (node (lf 120407060603019) (lf 5436448843) (lf 136905641320629) (lf 120407060603019)) (node (lf 58827026571307) (lf 118211661586583) (lf 2023663) (lf 58827026571307)) (node (lf 12416622771) (lf 141302345441489) (lf 1835043) (lf 12416622771))) (node (node (lf 11476787339) (lf 1745097) (lf 8389500973) (lf 16913219708)) (node (lf 123705863938201) (lf 114912858267791) (lf 16577880247) (lf 123705863938201)) (node (lf 8633859947400709554314) (lf 119311441666201) (lf 3326247) (lf 8633859947400709554314)) (node (lf 105015642742935) (lf 8929260084949279064226) (lf 11677769774) (lf 105015642742935))) (node (node (lf 10403111059) (lf 7896134315035445444742) (lf 7315726417) (lf 138553901154406)) (node (lf 1876137) (lf 1522262859110170642) (lf 16980599027) (lf 1876137)) (node (lf 105015105904807) (lf 120410684874907) (lf 3318163) (lf 105015105904807)) (node (lf 32438948806682) (lf 128108608643271) (lf 136351656640566) (lf 32438948806682))) (node (node (lf 963853893275631750) (lf 1663051) (lf 9224480056519836844242) (lf 963853893275631750)) (node (lf 127005875364007) (lf 7852499029) (lf 141304224522429) (lf 127005875364007)) (node (lf 32439284424723) (lf 139103053766813) (lf 14362574876) (lf 32439284424723)) (node (lf 4094124077) (lf 66527500754985) (lf 1835075) (lf 4094124077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b6113822b07ad 0x19be06180c907b1 0xb32338c2750491 0x192a339c2d104de) (w 0x15a33ac64507ee 0xeec1f44677807e 0xcfe19f82488cf3 0xd8a33dc3f70995)) (q (w 0x44c208467d851e 0x1a0601082ce8cff 0xb3c341c2a90ce1 0x12241f381c88d0b) (w 0x145c28985110322 0xaec13c802c87cf 0x9e609b816c805b 0x54a343c18f0385))) (q (q (w 0xfc029803702e2 0x1a1634282d08d13 0x1a24073468b8a2a 0x4640e04689801a) (w 0x145428980fb07e2 0xfdc233468d8a2e 0x1a4609281588d1f 0x64e06781930029)) (q (w 0xb222a1c5690a85 0x69c2584693850e 0x126410284f88d2b 0x1a6620184628d2f) (w 0x1a6e13782750651 0x134234ec51b0d25 0x67c0ca469f87ee 0x51c0a485088d43)))) (q (q (q (w 0xeb418086828d47 0x1a961b483670756 0x1372353c0ff07d5 0x130429246a98682) (w 0x17ec2cd80148d57 0x26c04f80148d5b 0x178c2c985e90d5f 0x17f42ce80148d63)) (q (w 0x28404c809d0b3b 0x183400a40998d62 0x180400a45ad8b5a 0x164c00a45fd8b42) (w 0x14dc2a745e38bc6 0x1ace29e82350d63 0xe0435ac2d70491 0x14a41d583af070a))) (q (q (w 0x1ae612b82c88d6f 0xeb235ac3710d69 0xd14124838505aa 0x1aee29486b70696) (w 0x1af61c283810491 0x138c1bd828306d1 0xcd619a833e8d7f 0xcfe17484bd0645)) (q (w 0x922360c6bb0c1d 0x4c05346c385aa 0x168c00a46c5801e 0xd8a363c2490b47) (w 0x70a364c22f0462 0x15ac2a446cb898a 0x156e19782350ab6 0x1b361e783d10a0d))))) (q (q (q (q (w 0xdcc1d683630d06 0x88c29246cf89c6 0x173c2c880148da3 0x173e1bd82488b23) (w 0x166e313859b01cd 0x14de06985370a79 0x149229ec4bf0a49 0x126c26c46d38a52)) (q (w 0x1b5e17583268dab 0x1b6606580cf0391 0x1b6e11682310655 0x1b7627781370855) (w 0x120236fc1b30bad 0xeec21346e18936 0xb2402080568dc7 0x8b413146e5859e))) (q (q (w 0x8bc15582488dcf 0x1ba616a83ad0592 0x162a375c29106c5 0x52376c2030402) (w 0x52377c58f0b6a 0x1b6626286db0db2 0x165e2fb85970029 0x17de32483b30c8d)) (q (w 0x1bc61e583d108fd 0x135a084c0cb0211 0x113a379c3cd07a2 0xb3a37ac3cf0562) (w 0x4940ee46f784b6 0x1940cb46f9840e 0x148428c81f303ee 0x1bf60c081da8df7)))) (q (q (q (w 0xecc23646ff840e 0x1c0e21984168e03 0x60423647058236 0x56a384c5eb0e0f) (w 0xcd4192470b81e6 0x1cc1b58283058a 0x196a386c51905d6 0x18b2387c4c1097a)) (q (w 0x1c3e38786290976 0x10cc388c3f708c1 0x1c560a3813e8e27 0x1c5238bc1f503f2) (w 0x14640fa81f9007e 0x15a429747158a42 0x14be06980010a72 0x133238cc11f024e))) (q (q (w 0x13c385471b87ea 0x15c403881b28e3b 0x184c30080a30e1a 0x15402985fd0e12) (w 0x192c324848d0c26 0x12f42fb864d0b7a 0x188c3198643096e 0x1c140fc471d8e3a)) (q (w 0x11b40ba81810bd6 0x123432385210a32 0x192432684b70c96 0x1c1631184bd0bee) (w 0x28c2c186ff0bd5 0x17f438280910d5e 0x1924309805500a6 0x12f4300864d0b7a)))))) (q (q (q (q (q (w 0x3cc31186330b42 0x130431146af8e3a 0x188a357c6af0c8a 0x1abe35785d7098a) (w 0x1c1632e84c10c5d 0x1c1425a84b70c51 0x12cc25b862c8e0b 0x199c25e862e8e3b)) (q (w 0x9bc373471d8e3a 0x1c86246846e8e3f 0x1c7e168871f0599 0x5ac0a2c1450281) (w 0x146438b472382da 0x3340b647178a42 0x1c96290851f0196 0x1c94290851f0e45))) (q (q (w 0x1c9610181dc8e47 0x13ea083c0cb020d 0x148428c81f503f6 0x1c9c0ba846c8e4f) (w 0x1c9e28c836706da 0x1234394c2dd08d5 0x12f432484b70c96 0x1cb621984148e57)) (q (w 0x964168872f84fe 0x2942fe851f0c26 0x192c24687270146 0x1cac25e8649096e) (w 0x192c324848d0e12 0x1abc32686470bae 0x17dc31984b7098a 0x188c2608645097a)))) (q (q (q (w 0x1c260c081de8d5f 0xefa0aec0f302b9 0x10ba393c0d10796 0xb42395c043008a) (w 0x12343244731851e 0x1cce25b84bd0c96 0xc741b1836d09ed 0x1094218864d0e66)) (q (w 0x14643198613051e 0x180425e87270a3e 0x1cce35786230982 0x52439986f50591) (w 0x184c147842f084a 0x188c26084bd0e4e 0x1804357851f0a32 0x10421746af8c66))) (q (q (w 0xa3c3094733807e 0x16f407981ae8e6b 0x1cd639a86328e6f 0x5b239cc48b0a0d) (w 0x76a39dc0e90236 0xefa39ec1810402 0xefa39fc4b50966 0xefa3a0c4bf0986)) (q (w 0x173a3a1c0d10466 0x1d161b185cf86ee 0x9223a3c1590b79 0x93c220836306ee) (w 0xb44212822d063a 0x184c26084bd0e86 0x147c28c86230c86 0x1d2631987350d5e))))) (q (q (q (q (w 0x7d40ba87370bad 0x141400a8055027a 0xdac1b4823105d6 0x184c2d086330a42) (w 0x10bc01f8645098a 0x1d0c21284430e92 0x188c26084bd0c86 0x1abc39a851f0a32)) (q (w 0x13c02a87468e6f 0x1d24217811b0c26 0x130425e86430e86 0x1cd428f85190c46) (w 0x1d3613a83248e97 0x1d3e124824f0592 0xbac02f836306ee 0x1cdc3a585fd0026))) (q (q (w 0x10bc212803f0882 0x184c26084bd0e86 0x18cc3a486230c86 0x1abc28f85190e6a) (w 0x38425686a28e6f 0x28c1bb81410d47 0x1464289836b06c6 0x1d2618484ac8e87)) (q (w 0x1a8e28c85130d45 0x19142fb841b0c8d 0x188c25e87370982 0x46c3a1827f0e97) (w 0x168432187370d5e 0x18cc17584bd096e 0x3cc36f47438c46 0x1b7e2eb85bd00e2)))) (q (q (q (w 0x175c3a8c0710361 0x1c340fc857102ea 0x190c29085190146 0x1d0c3118013098a) (w 0x1c3630986330bfa 0x4c19a80730649 0x1d4e0c087508e87 0x15c42eb86490bd6)) (q (w 0xa0c162870d0e86 0x12f426286130c86 0x18cc2fe862305d6 0xddc1bd874e8e1b) (w 0x1c341b5836300be 0x14642fe801305d6 0x18cc31186af0a3e 0x19c2386c6130c86))) (q (q (w 0xd8c164837706f6 0x142a3a7c51f0a32 0x144c0f986fb0346 0x1b7a37dc5210a32) (w 0x4fa36fc61300aa 0x1d5628686fb0292 0x130432284c50dbd 0x1d3c14183350ae2)) (q (w 0x1abc321800904b2 0x188c18a870d0c26 0x60423843358c66 0x175c32485718bd6) (w 0x84c07346df8bee 0x1c640f9810d041e 0x43629085190236 0x57238cc4310e71))))))) (q (q (q (q (q (q (w 0x5d40bc8183021a 0x175c32485bd08e2 0x167c2ff86410c8e 0x17dc2d086430d5e) (w 0xc9416e86df002e 0x1540108259066a 0x191402786130e1a 0x188c26284bd0982)) (q (w 0x1a8c09f40178e6e 0x60e1ab81f6821b 0x7dc19ac20f032d 0xdac16e86df0e2a) (w 0xf401f80530082 0x148428c80170016 0x168431987370d5e 0x191425e84c50c26))) (q (q (w 0x1bea00bc6230982 0xd4c38b810d066a 0xb84168829106be 0x131428f831d05d6) (w 0xb3a19ac4bd096e 0x184124824f0e9a 0xd9c0cb822f06ee 0x146435f81f906d6)) (q (w 0x12f426285210a3e 0x1bee22685068dbf 0x1c3628c8513095a 0xa0c28c85130df5) (w 0x5c12c863305a2 0x1cdc32186130a3e 0x6ca37dc6230d5e 0xc24192871580de)))) (q (q (q (w 0xa0c1ad870d0df6 0x28c2fe825905a2 0x83c109813f0dbe 0x3cc25e84b70a3e) (w 0x19142de84c50bae 0x184c00b83350982 0x188c31986430b42 0xd9a36fc6af0e6e)) (q (w 0x17f41bb86fb8146 0xa0c12782590492 0x147c28c82cd059e 0x190c31986230d5e) (w 0x17f238bc0170c26 0xdac16880a304b2 0x18cc311851f0a32 0x43239cc0170c26))) (q (q (w 0x14641b381f706ee 0xd6c3aa410d8a42 0x144c36f8739021a 0x12f425b84c50a32) (w 0x16843098017066a 0x1cdc31186330c86 0xa441b5410d8d5e 0x146419a810d014a)) (q (w 0x18cc31187370d5e 0x5c30985a10c86 0x93c2e786ea821b 0x3c14882d1063a) (w 0x173a19ac51f0a32 0xb441b1822d049e 0x6ca36fc51f0a32 0x13142eb873981e6))))) (q (q (q (q (w 0x188c26086450b7a 0xb3c341832500de 0x147c1bb8249049e 0x5c36f8283045e) (w 0x18cc35786230c86 0x494384474d8c26 0x24432485eb0e13 0x18cc28c874d06ce)) (q (w 0x188c26285d7097a 0x4342de87370c8e 0x36c06e870c821b 0xd4c124802d020e) (w 0xb4416785fd0506 0xc8418e82eb05c2 0x1cdc28f810d0462 0x12f426084b7098a))) (q (q (w 0x190c3098017066a 0xb635786230c66 0x113428681a90a0d 0x41e28c85130e1a) (w 0x12b40b4814d0a0d 0x41e08380e10d46 0x146428982e106a6 0x12f425b85210a3e)) (q (w 0x144c083410d8506 0x12dc290851f0a32 0x5340b44107897a 0xc86290851f0292) (w 0x14340a3814b02d1 0x147c28c85130642 0x7a40b643218a42 0x17c2fe80270e46)))) (q (q (q (w 0x14342838309064a 0x1cdc290851f0a26 0x190c3098017066a 0xd9c01686af0c46) (w 0xadc22686330a32 0x18cc1418107021a 0x1cdc31186430c26 0x1abc00b802d0642)) (q (w 0x1a8e0878168820f 0x96439181410216 0xc8408382cf0e2e 0x13142d085210a3e) (w 0x43411783350982 0x190c3098017005a 0x1abc39b86230c66 0x43c013810a820f))) (q (q (w 0x148428f816902da 0x43c08d874a821f 0x93c1678683064a 0x43408383770492) (w 0x147c117827f0506 0x130426285a10e6e 0x18cc3218613002e 0xb601686af0c46)) (q (w 0xb4168831d0dbd 0x18cc3218613002e 0x5e357851f0c46 0x143428381a90959) (w 0x41e18282f2805b 0x43638283b30e39 0x43e117823106d5 0xb7c2a385690ab1)))))) (q (q (q (q (q (w 0x15a42aa42df846a 0xc7611a82810a8e 0x1ad219ac48d0c3d 0xeac1d7837786de) (w 0x3340fc85928aab 0x10cc27e4559802a 0x93c19882488b27 0xca22d0c32b064e)) (q (w 0xdaa341c337049e 0x1192357c4e905d2 0x115c35c46b58866 0x1b7e1b882488d73) (w 0xb2a382c3070491 0xd9a386c0230056 0xcdc124471780be 0x96419547378662))) (q (q (w 0x1d361a482488e97 0x9223a7c48d099d 0x69c25747558606 0x5ba0d3c4d509ba) (w 0x11ba0b7c17101b6 0xadc19141718302 0xfd424584d48eaf 0x136408c840e8eb3)) (q (w 0x1d4060475b89aa 0xf54231475d8142 0x1d7e08283ea87ab 0x1bd2361c2d70d85) (w 0x1d86212842f0292 0x4223b1c4ef0849 0x1d9e0e187658222 0x11541de47698392)))) (q (q (q (w 0x5fc297476b88b2 0x3cc1ec452f82ee 0x523b7c3f70edb 0x63c0e440d581aa) (w 0xebc15783aa8ee3 0x1dce11e824306a2 0x148c28d818f03f1 0x1ace35980d28eeb)) (q (w 0x1dde1d682750755 0x171a3bcc3090a0d 0x6cc0c0865b01e6 0xf2c1de477b8362) (w 0xdec1448368877b 0x1dfe186847e8efb 0x1b523c0c2e706ce 0xa3c16446d58966))) (q (q (w 0x142a3c2c4530f07 0x46426c478786e6 0x1442d7478989aa 0x1b8e22886e28f17) (w 0x1e361b582ab06cd 0x1e3e275818f0911 0xefe25e84c1077d 0x1e4613b826f07e1)) (q (w 0x14743c3814f0a0d 0xa623c9c3730a2e 0x1e561b38363008a 0xb628a851b0059) (w 0xd161a583450491 0xbd23a6c3430e99 0x7ca3cbc4ed09ce 0x192a3ccc1a30352))))) (q (q (q (q (w 0x14923cdc64d0a4e 0x1e7e275879d843e 0xcaa3d0c4df0a0d 0x1a8c0b647a384ae) (w 0x14a410e46a388b6 0xb3c01186e4843b 0x11401e82cc8dcb 0x1e9e0c784808f4b)) (q (w 0x2da2a7c54f0469 0x81c0ed47a982a2 0xd8c1b785bc8f57 0x11823d6c4e70b76) (w 0x12f42dc47af85a6 0xc8c01483268f63 0xb3401282c88f67 0x96401082d08f6b))) (q (q (w 0xa3c2db47b78e96 0xc8a3d6c5bb0f5a 0x98a3dcc7b304c2 0x1d6a131c2c90f6a) (w 0xe9a3ddc52b0672 0x4223dec52b0672 0x7040e180dd004e 0x139c1b185ba8f7f)) (q (w 0x1eb412482b3055a 0xe9a3d6c5c10b6a 0x16ea3e0c2b30562 0x15a42a347c385d2) (w 0x16e22a3c2350ac2 0x1eb63d687c38f86 0xf5a3e2c2e70b75 0x3ec1f547c787ee)))) (q (q (q (w 0x6242404407880e 0xac12f47c9893e 0xfca3e5c3e907d6 0x1e8233fc3e90cfe) (w 0x1dc23e6c5270936 0xa141314771843e 0x1f3e12484530d86 0x1f46144837106c5)) (q (w 0x71c3e9c113081d 0x15362a682348fab 0x12c23ebc24b07ad 0x1f6623f84890346) (w 0x14fe11a86b10a7d 0xa241b183710b79 0x16d412484e70b76 0x2941b546b18b82))) (q (q (w 0xdbc33e87b88fb7 0x16e42da85bb0662 0x1f7e1d883d68fbb 0x1ac427387dd0b79) (w 0x1f761c087a08d63 0x1ac23f0c36f0cf9 0x10443e546b18f62 0x5409e87b301b6)) (q (w 0xa5c1b3806503e2 0x10443af47cb808e 0x5409e819101b6 0x19fc3e5825b0326) (w 0x90c184830d093a 0x11c25d848908fe 0x64e2da85c10b1e 0x16ea2c7c5290a19)))))))) (q (q (q (q (q (q (q (w 0x17040c982490512 0xeec22884250b6a 0x1eb427386b10dc6 0x1ac612b83228327) (w 0x1c9a3afc2d30d1d 0x3441de47278466 0x6660678198877b 0xbc2082c0cb0209)) (q (w 0xf4425642f18462 0x12be1e884ae895b 0x97a1e0c0d10781 0x33c0cb425f845a) (w 0xbd611882f4832f 0x50209ec0cd0279 0x33409f4141819a 0xa5e1178296827f))) (q (q (w 0x42a179c23105e5 0x8b4130410b8196 0x12ae1e884aa84c3 0x1a520cac0cf0329) (w 0xf44258469587a2 0xa6e117829a8963 0xa62226c3cf0899 0xf342064299845e)) (q (w 0x103e1e6840e881b 0x113a208c3cd0821 0xf3c224444f879e 0x112e1e7844a8893) (w 0x41a350c0cf0d41 0xf443a441078462 0x1cfe068873e8e93 0x1d020a2c0cd0289)))) (q (q (q (w 0x3443b5474181a2 0x1e3e25f878e8ed7 0xefa371c4e70dc5 0x8c43cb43bf81a2) (w 0x1e8e26087a28f2f 0x4a23b8c4bf0ee1 0x8a414040c5818a 0x31e06381848253)) (q (w 0x932061c0c301f1 0x3241db40f9844e 0x8a606483b4830b 0x1df2064c0c90771) (w 0x138c3c3424d89c2 0xed625c84068503 0x1e021dbc4bf0f3d 0x14a436743b989d2))) (q (q (w 0x168636d85a0880f 0x2367c23d0dd1 0x14d400045338a66 0x629880008a6b) (w 0x34a298c53901a5 0x152411a40d38a76 0x8d62a582348a73 0x229dc5690ac1)) (q (w 0x15ac29c40018ad6 0x8d62b382348a73 0x1532299c55f0a65 0x15142a045498abe) (w 0x14d62a285348a83 0x52065c0cb0029 0x34400a40d981b2 0x336066801481a3))))) (q (q (q (q (w 0x52067c0cf0029 0x169400a40d781ae 0x152e2d480148a8b 0x522a6c5ab0029) (w 0x1c07340158b4e 0x3600680e6800f 0x39a008c01101cd 0x8ac0c240e78b2a)) (q (w 0x8a61158228830b 0x612064c22b0191 0xf0c11441858786 0x3261e180c88453) (w 0xef21e1c6030b45 0xf2c1e0455f8466 0x1586119873e8783 0x1daa2b3c2330e81))) (q (q (w 0x8cc1df45698796 0x34611980d0877f 0xa02073c60301cd 0x13b433e42818a52) (w 0x151630285448ad7 0x15322a5c6090a95 0x181c00a454d8c16 0x165612286ce802b)) (q (w 0x16e22d1c24b0591 0x1f0c0c945a585d2 0x33c3d985b88327 0xd8c3ca83090522) (w 0xdbc244847f00ca 0x16ec27482e70772 0x16d41de85c10492 0x1c06745a78326)))) (q (q (q (w 0x148c16645a9801a 0xff41ff86b28b57 0x180e3b281c887fb 0x181600280630ed1) (w 0x4fe0fa8147027d 0x51e005806703f2 0x14340f380ad014d 0x122403285c10fb2)) (q (w 0x18243de85b88c13 0xa2c15682a9075a 0x16d41de878d06c6 0x16941b884e90486) (w 0x18262d385bb0326 0x1f6233ec28304c5 0x1824294852b0b4a 0x169c12185bb09d2))) (q (q (w 0x64c2da83bd0b82 0xc0c3bf41938f62 0x120418284888b4b 0x1826020829a8b4f) (w 0x16ea367c2cf0592 0x53c22646e986de 0x1f743a0c50b0e7f 0x1dae35885b88ecb)) (q (w 0x1dac3bec3310b71 0x64c25d85b70f8a 0x64e2da85c10492 0x14da3bfc2d308c9) (w 0x100435947818416 0x18c17847878806 0x1eb61d8872c8f3f 0x15a178c06905e1)))))) (q (q (q (q (q (w 0x4fc3ba4057807a 0xd8a09fc523031e 0xbb419547758552 0x1f0e12e832a8f63) (w 0xba41b182830b6d 0x16ec27483710b72 0x12dc3dd41938326 0x170437482488f77)) (q (w 0x52422746e98b6a 0x10943e5c42f0f8b 0x1f8e01180ca8fbb 0x19ea3f2c28f06d1) (w 0x11437747e7891a 0x1ecc1b1836700be 0x6ba377c2e1064e 0x14dc07485af02f2))) (q (q (w 0x1dac2a783ed0986 0x10d41fa84010806 0x1dfc23385c3086e 0xadc2e283c10ebe) (w 0xd8c2db856b0572 0x16342d985bf0b6a 0xb4c2e385bb05ee 0xb842dc42f7874e)) (q (w 0x16e217bc5bb05ee 0xbdc28984358dde 0x9240c9877d0b76 0x172437485b50b82) (w 0x10fc21e86b28327 0x1ac438985c285ef 0xb4c2dc82e10b6e 0x17142e5877d074e)))) (q (q (q (w 0x14642dd84ed09c6 0x9242e481930a22 0x64e37485b50b82 0x141a21bc4530a49) (w 0x16be252858d8e82 0x16ce13f809106d1 0x10d22dfc28f0fb9 0x16d42e082490686)) (q (w 0x1bbe219877e886b 0x13b427185c50b96 0xd0c29583a7086a 0x92437481930b76) (w 0x16e221ac5b50b82 0x64e0c98435096e 0x12b221ac0690c09 0x5d40fa45b58352))) (q (q (w 0x141c2da850c8b8b 0x922302c2b10b6b 0x1de21c5c38b071a 0x1ba62da838d860e) (w 0x13da3a0c40308cd 0x18c17a476b8866 0xfa23bcc3290646 0x114433c477d84a6)) (q (w 0x1dfe1dd84248cf3 0xb8c23f47dd88a2 0x1fa625e84df0942 0x1f0a3f5c523038d) (w 0xa8420a47c380f6 0x12343b542a7854e 0x29414a83688fdb 0xfcc13983ea8fdf))))) (q (q (q (q (w 0x14940f1850c8fe3 0x12c434a87be8fe7 0x130412e83288f7f 0x7dc0d081968feb) (w 0x95412447f783f2 0xda403382f28ff3 0x51e03481468ff7 0x1de233cc4bb0cf1)) (q (w 0x1ff611f84c104a6 0x12fc10f818f0381 0xdf41bc82488fff 0x10bc15987c486fb) (w 0xac08247c5884a 0x662400c3eb07d2 0x200e0e481c7033e 0x12d4402c4510a49))) (q (q (w 0xcf41998248900f 0x1114021813c9013 0x1df2405c425085e 0x1fd225ac4b5080a) (w 0xd1c124477d80f6 0xc340d34347869e 0xc1c1578670869f 0x1fee3fd83628ce3)) (q (w 0xf8619483e1038d 0x412406c09b06cd 0xfbc01381110372 0x72c26b480f8652) (w 0x142a408c527094e 0x129e29384a7041e 0x110428681e90859 0x1c9a409c289049a)))) (q (q (q (w 0x204c3f9881588a2 0x69a126c24d0882 0x722409c23f04ee 0x72c26c4817831a) (w 0x206e0d484ae9033 0x138422182190a19 0xaa415587bc903b 0x103c06e84ae903f)) (q (w 0x1e76277879c9043 0x2066259849f1031 0x208e15982ad06c5 0x922412c5470309) (w 0x151c0644827855e 0x142410a838e8a8f 0x137c24d85270f9a 0x11fc17884809053))) (q (q (w 0x1f1412187fa85e3 0xc043fd482b8b7e 0x95c1f4482d8ad6 0x9c4131482f88ae) (w 0xc042b542638592 0x20ce14187fa9063 0xca241ac1490279 0x1d6a340c2590d02)) (q (w 0x15aa41bc23f094a 0x92241cc30d060a 0xa3c41545af8b5e 0x92422085b49057) (w 0x93c3bc483b89c2 0xfc166483d847e 0x114c149842f107f 0x20c618388309083))))))) (q (q (q (q (q (q (w 0xd9a421c48d09f5 0x14e42a848458132 0xffc07783d88a73 0xffe13f82cc81df) (w 0xc9a423c2ab0e09 0x11fa424c2ed00f2 0xb22425c2e3093a 0xa14164484d8626)) (q (w 0x1ae430482ce909f 0x93c367460984ae 0x122c2414851847a 0x1d56155875490a7) (w 0x215619582c506c9 0xc4242bc1810361 0xbbc40644ab8956 0x18c358480d89d2))) (q (q (w 0x216612b84c10652 0x216e033805f0f45 0x21761f4827b0cfd 0x135a42fc2b10491) (w 0x1e240e683170faa 0x93c17683228fab 0x20ae276882a90c3 0x1d3419c83710ff5)) (q (w 0xba412783228ff7 0x14a435e883a90c7 0xeb41a486bc9077 0xb543a64865875e) (w 0x114c273852490cf 0x21ae25d852490d3 0x126624c849705ed 0x32a436c4b909b9)))) (q (q (q (w 0x7e2437c02700c6 0x21c628b8511026e 0x1a12439c3bb085d 0x1d2c12c83290602) (w 0xbda43ac5150a26 0xb3243bc4010806 0x21ee28a887980a6 0x25604a80970a69)) (q (w 0xe9c1c383830491 0xc24180847e812f 0x1a8c085816c8707 0x20b6147882c90fb) (w 0x5b236fc3070dbd 0x1bea0a2c16b028a 0x19c1b146fb89e2 0xc043cf487f86d2))) (q (q (w 0x1dfc1dd87ca8f3f 0x1f2e13d82488eff 0x62e0c5849f0901 0x127e0fb806503e5) (w 0x12b2440c2510491 0x17f2239c473060a 0xdac02f8883807a 0x9643198511063e)) (q (w 0x221630982c50c46 0x7240ba84710c91 0x3cc21785d70bee 0xdac2de872705ba) (w 0xfc01e80530d5e 0x145c28985110bfa 0x96407486330a2a 0x184c12b8645058a))))) (q (q (q (q (w 0x10aa442c8850c46 0x1cd4124811b0566 0xc240ee84530ad6 0x19242448483077a) (w 0x24400986430e7a 0x93c193885b00ca 0xbac00b805f0656 0x160c10086230c26)) (q (w 0x18cc05185eb0136 0x1a6c42f473d8bae 0x217e2298783084a 0xd94443c05f0bf9) (w 0x1d1627187449113 0x9643a580210595 0x138c2e783669117 0x115c34f8644911b))) (q (q (w 0x1ec2fe488f8c26 0x1222448c62300f2 0x1edc444489389d2 0x18cc3098623002e) (w 0x19c401e83648f6f 0x222614882c905a2 0x19c4165888b00ad 0x146c22d836306d6)) (q (w 0x19c43db40578646 0xd3e1a784d48f6f 0x20860d388210eb5 0x48424a84930d65) (w 0x17f224ac41708d6 0x2102359c05300aa 0x93c2fe82490562 0x1094311864304b2)))) (q (q (q (w 0x18cc276861308a6 0x1bd43c148958e6a 0x10942178149112a 0xbac17482e10e4e) (w 0x13b430984530c46 0xc8a37ac7350c66 0x15ac22987830ce2 0x1e0c12787448f07)) (q (w 0x8401f85fc912f 0x10bc44a885f05a2 0xbac17482e10e4e 0x5c2298735112e) (w 0x138c30986230c86 0x10c423248978c66 0x226e245846a9133 0x21bc194489d89aa))) (q (q (w 0x3a40d9489f8646 0x5d40d848a187e6 0x22841e084e90906 0x175c03787830612) (w 0x5c35888891122 0x18cc300825708ae 0x184c31187a30c86 0x2024267864a9143)) (q (w 0x13a424182830916 0x18442d832d0d5e 0x228434280210bfa 0x115c00b86b11112) (w 0x190c319860104ae 0x216e30986230f46 0x92414187b70d71 0x216c1e083e904f6)))))) (q (q (q (q (q (w 0x1ac43c188891142 0x5c22b82570f46 0x18cc30986230c86 0x1edc164485b8c02) (w 0x5c19188890656 0x184c31986010c46 0x1f9c32647b78c86 0x7a4226850f1143)) (q (w 0x17f4010816d0256 0x13c437d822106ce 0x3cc0c085bd0bd6 0x216c32281b30362) (w 0x192c037832d0f06 0x222444885d71012 0x184c3db82830656 0xc1c30086430c66))) (q (q (w 0x188c00b83230612 0x175c03781b301d2 0xc8c19588891122 0x184c31986010c92) (w 0x143e00b86430c46 0x7d429284ff1141 0x17ac27886fb0442 0x6c407981810b7a)) (q (w 0x17f402f80610366 0x192428786850042 0x1bc196885b0c8a 0x22442eb88090c96) (w 0x1edc141832b1112 0x5c19186330c26 0x13fe30086430c46 0x1a140308021019d)))) (q (q (q (w 0x13fc27483830912 0xc8c19583bd1112 0x188c32180170f06 0x216c30086330c26) (w 0x81c24584fa89ff 0x28c03285eb0906 0xdf43d285830bfa 0xd8c326836d055e)) (q (w 0x5c141878d0e8a 0x93c12c86010c86 0x13a4311861309fe 0x1eac2f5450f8c66) (w 0x17c0ba85fd014a 0xc9c24180910b06 0x20e4357864d06f2 0x1cd444b856b1062))) (q (q (w 0x13a412c885b002e 0x93c28782490c66 0x190c311861309fe 0x1bac2fe47838c02) (w 0x169c2d2832700c2 0x9243c183bd0706 0x190c00b84e90a1e 0x96442d86010c66)) (q (w 0x188c30984ff049e 0xc9c1838366877b 0x1bfa287c06100ca 0x193432485eb0126) (w 0x1ce42de46ff8bae 0x191437f81f90442 0x46c20d46ff8bae 0xdac13f86ff0f07))))) (q (q (q (q (w 0x160c037805f1122 0x173c1838379064e 0x191c12786010c86 0x216c32283bd0bee) (w 0x13fc12c85fd0a1e 0x5c31186330c26 0x72407483dc860f 0x106a3d5c0170dff)) (q (w 0x1eac11185bd024a 0x9fc2f5805f0e7a 0xc1c1b186fb06ce 0x92c31980170a1e) (w 0x19141de85f70c8e 0x13fc12c85fd10b6 0x192a183c6130c46 0xc9c19688090fce))) (q (q (w 0x90c32486010c86 0x188c42d8645077a 0xc1c271864d002e 0x215c2eb450f8c66) (w 0x17ac287806f1122 0x1924319830709e2 0x81c2c14307877a 0x143e1b6837909f6)) (q (w 0x164a39ec3f507ad 0x1bac1b683790dda 0x193431986130a22 0x1ede21984f886f3) (w 0xd9404f8583040e 0x13541a7848b1143 0xccc32683bd002e 0x93c148874506f2)))) (q (q (q (w 0x1804311861309fe 0x191c18386430c66 0xef42fb824b0e7a 0xcce27f885b0c8a) (w 0x18ca1bcc4f10fb5 0x1234450848d0a1e 0xde42f583330c96 0xc1c14887450c9a)) (q (w 0x180431986430c8e 0x188c30984ff049e 0x221a183c3bd0c92 0x10bc1b583270086) (w 0xc1c27687351062 0x13fc12c8633002e 0xef439386130c46 0x1f142b5430790b6))) (q (q (w 0x164a199c28309da 0x17f405185eb040e 0xabc1be87a50b06 0x9641b5836306da) (w 0x1d1419986470c9a 0x93c18382490506 0x1804321862309fe 0xef430986330e4e)) (q (w 0x5d40ed450f90b6 0x1eac37e85d68e7b 0x17dc324824b0e7a 0x19141de87270666) (w 0x17ac103851d10b6 0x1d14326850f09e2 0x93c18382490506 0x1804321862309fe))))))))) (q (q (q (q (q (q (q (q (w 0x17f237ec6130c66 0xdf41b2809f0136 0xc1c124828304b2 0x190c31184ff049e) (w 0x1cf631986130c02 0x20843d5c67507ad 0x92c00b86fd0636 0xef439383330bee)) (q (w 0x24c288885b0c8a 0x13c42f5873d0b06 0x92414187450a1e 0x184c27f824f060e) (w 0x190c31986010c46 0x29405185fc860f 0xdf42c186f90bd6 0xdac1b1864d0122))) (q (q (w 0x1d2c12782c30e8a 0x188c32180170656 0x16f428d86010c66 0xc1c229864708b6) (w 0x19c43d943338c26 0x17c05285fd1116 0x188c321801706b6 0xccc30086330c26)) (q (w 0x2024447864a877b 0xb0c19184ff865a 0x190c00b878d06d6 0x146c30086330c46) (w 0x15a161c613060e 0x188c32180170636 0xccc18386010c26 0x15e161863306b6)))) (q (q (q (w 0x173c2c186f90c99 0x15c191824f06fa 0x190c00b83bd0bd6 0x16f430086330c46) (w 0xc1c229864708b6 0x15e16180910c26 0x17f414184ff0f65 0x17c02b86eb06c6)) (q (w 0xc1c28d83330586 0x184c3118643002e 0x193202bc6010c66 0xb0e21884330dd2) (w 0x14541b0867508c6 0x15c17484530c8e 0x184c22b86230c66 0x73438585d6860f))) (q (q (w 0xfd426b81a5000e 0x111c165804f08c6 0x141c28584310562 0xd7c1b08313002e) (w 0x15c22d85bd0a2a 0x184c22b86450c66 0xc1c30086431012 0x192416e889b0c46)) (q (w 0x15c17484530bee 0x184c22b86450c66 0x47c20b43338c46 0x674249854f0a6e) (w 0xfec1fc847108d6 0xccc326843308c6 0x190c1838809053a 0x167c32086010bfe))))) (q (q (q (q (w 0x116c2de864905ba 0xba422985f70c8e 0x1914311863300ae 0x5620cec61308ae) (w 0xcce092830780a2 0x6742fe80a50bd6 0x116c22985bd0c8e 0x15c31182eb0c26)) (q (w 0x1a3c3cd419d8c66 0x56409285eb0fe6 0x18cc1b080170c9a 0x191c35a85bd00ae) (w 0x5c1e9872710be 0x13c1b0831705d2 0x9d412482b105a6 0x17f402a835f0592))) (q (q (w 0x67434282eb007a 0x1804321863305c2 0x184c02b86230626 0xdf61fa846686b7) (w 0x8c1ad864507e2 0xb2401e82d30bfa 0x5c1af819d0d0a 0xbac30086130c86)) (q (w 0x188c189863305c2 0x1cd41b4419d80ae 0x16f21adc63309da 0x8c2fe815b00a6) (w 0x1a1402783f301d2 0x184c321801708ae 0x18cc17082eb0c02 0xef602b86230626)))) (q (q (q (w 0x1afc249c6b50c99 0x191c309827505b6 0xb6e0ce835b0c66 0xa0c404867508cd) (w 0x184c32182db0592 0x18041e083bd0626 0x188c319805705d2 0x192a16dc19d06b6)) (q (w 0xb2414188090d3e 0x184c32182db05a6 0xef43228313065a 0x15c17486010782) (w 0x6741ad86230c66 0x146c163836885b7 0x674319861305b6 0x20241618414858f))) (q (q (w 0x146c1b4827f0506 0x17dc163868b0d0a 0x191c1e083bd0c8a 0x184c321819d06b6) (w 0x18cc17082e90c02 0x67602b86230626 0xd6c35f84930c8d 0xb4401085fd007a)) (q (w 0x15c17580170652 0xb4c0ce86230c66 0x10cc23042c38c26 0x20843268675058f) (w 0x190c00b851109c6 0x18cc02b82e905c2 0xfe424a42db8c46 0x17fc219846107f6)))))) (q (q (q (q (q (w 0x192416e859f0c82 0x188c319805705d2 0x141a14ec645053a 0xba432482dd1136) (w 0xef6311863300ae 0x19341de85270f55 0xda405285eb053a 0x225432385f705b6)) (q (w 0x96432287270bfa 0xac4161824b04ae 0xba4175861305a6 0x15c1708249033a) (w 0x180432186330c46 0xb0e0928416853b 0x13c416dc4310bd6 0x16f415a86470bee))) (q (q (w 0x14c01b889506d2 0x17f43228727007a 0x1a0416486b9059a 0x190c00b8249053a) (w 0xb8417586010c26 0x188c319805705d2 0x4943a3429d833a 0x16f432384f10bd6)) (q (w 0xf4029835b06d2 0xb4402780210bfa 0x5c14e824f0652 0x188c02b82eb0c26) (w 0x192a14ec19d0c66 0x22442eb876f113a 0x14434885eb014a 0xba432482dd04ee)))) (q (q (q (w 0xca42de863300ae 0x5c3118613049e 0xb2c010888286b7 0x93c194835b077b) (w 0x15c1758613002e 0xef21adc6230c66 0x15c1758613063e 0xad21dec6230c66)) (q (w 0x17f401c80a505b6 0x5c1de832904b2 0xd6c12485bd05d6 0x114c32382e90bee) (w 0x116c1b484570c8a 0xa7428d85150c26 0x188c02b82e1033a 0xb6e30086430c66))) (q (q (w 0x1bc1adc0510179 0x24416d82bd0652 0x146c22d83690b7a 0x188c3098017053a) (w 0x1c2a14ec19d0c66 0x8842de82db80a2 0x191419488910bae 0x67444f82b90f22)) (q (w 0x92412780170522 0x1804321805705c2 0x18cc309829d0506 0xb7429285710c46) (w 0x22442eb835d0c92 0x1e4432285f70652 0x924127889f0572 0xa4432182e10506))))) (q (q (q (q (w 0x5c300819d0c26 0x188c319805705d2 0x11c21dec29d0e6a 0x19142fb864905ba) (w 0x93c44f82b90f22 0x190c17082830492 0x18040ce86130522 0x18cc02b82e9002e)) (q (w 0xfe614e87350c46 0x6042f5878303f1 0xef428b83f902ea 0xae43c886450bee) (w 0xd7413f82e90c92 0x227c39a864706be 0x93c19488910bae 0x15c17082830492))) (q (q (w 0x67431186010c86 0x18cc14e8291002e 0x17dc3b643bd8c26 0x116c1fa86450b7a) (w 0xef4340827d08ae 0xca4448801f0bae 0xa4412485fd049e 0x67414e87350506)) (q (w 0x18043098643002e 0x15c17482e105d6 0x17aa00fc6230c66 0x116c2de81250fee) (w 0xba417586130a46 0x7c1aa83570c46 0x67608d863300ae 0x14c2de80f307b9)))) (q (q (q (w 0xb2416685fd0496 0x1ae432282eb0f6a 0x15c00f83530c26 0x57214ec6230c66) (w 0x173c12782cb009e 0x116c2de86010c86 0x184c35c8645053a 0x18cc02b801f06a6)) (q (w 0x1c0c326415d8c46 0xa740d6819d02ba 0x574229864682bb 0x1bd20aec613053a) (w 0x140c344419d912e 0x13540e688910a02 0x202440884dd0652 0x1afc00b83f50cea))) (q (q (w 0x173c127805706ae 0x7c30086430c66 0xf6214ec6230c26 0xba4300819d0bee) (w 0x1914311863300ae 0x40be8470877b 0x17fc08f81270a6e 0x192416e859f0c82)) (q (w 0x18040ce85f70c8e 0x18cc311805705d2 0x1d1c32280f501da 0xf5c07c85510aa6) (w 0x16f414e83bd01ea 0xb24165845b009e 0x190c2e78265049e 0x6742fb815d0bae))))))) (q (q (q (q (q (q (w 0x1ae432282e90c02 0x15c00f83530c26 0x11c2000c6230c66 0x1f5207ac1c902ea) (w 0x1c3408480dd095e 0xd3c18b833d01ea 0x5c23183f50cea 0x192417082dd0c86)) (q (w 0xba42fb815d0bae 0x432684330c8a 0x184c35c819d0c8e 0x188c319801f06a6) (w 0x17aa07ac60100ae 0x13c07a821f0d22 0x17dc0ae85d70c8e 0x19141748601033a))) (q (q (w 0x7c1a986130d72 0x16f4311863300ae 0x20843f6864a81eb 0x3d4165824f0626) (w 0x19241708643002e 0x18040ce864706da 0xd4c30986b905d2 0x188c3198057003e)) (q (w 0x1b42000c0010c9a 0x5742eb800108b6 0x6742fb8355002e 0x1ae432282e90c02) (w 0x15c00f83530c26 0xf72000c6230c66 0xb24166824b110a 0x6742fb80010a2a)))) (q (q (q (w 0x180430986b90c8a 0xd4c31182e905d6 0x63198057003e 0xb4c1fb86b50f35) (w 0x67432386450002 0xb4c233860100ae 0x3a40ad40f58002 0x145407a811f8f22)) (q (w 0x9242de8051002e 0x15c170801f055e 0x180432186330c46 0x227433a40f58002) (w 0x6742fb812788ce 0xb74160811f0c8a 0x19c416982e90c92 0x16f4028801704ee))) (q (q (w 0xb8400f82af0492 0x190c319862300ae 0x3d430980010c02 0xb7400b8126823f) (w 0x9dc33882d30c92 0xba422985f701ea 0x47c16884570c8a 0xabc124824f06a6)) (q (w 0x15c170801f0002 0x188c30086430c66 0x1acc16840178c26 0x924127801708b6) (w 0x7c1a98001055e 0x180402b82eb05c2 0x190c31186130c66 0x5e03080ce8003))))) (q (q (q (q (w 0xdac1b48303104d 0x42c06d8140803f 0x149202bc14510fa 0x10c02b40f589da) (w 0x9c4130405790fa 0x122208fc32b064e 0x68c244412785d2 0x71a0aec2e908fe)) (q (w 0x11c43e417d81fe 0x116c16782cd04ae 0xfcc0898104833b 0x180c365410587d2) (w 0x1d2c18083288347 0x115c37b429d84b2 0x10bc41a84248583 0xfe613d83f0877b))) (q (q (w 0x7a1fdc25707e5 0x124e16882cd04de 0xf7607983b307b9 0x37408881990385) (w 0x149224ac8030212 0xecc23544ff89c2 0x114c27785248a03 0x143e12788208a07)) (q (w 0x3e22a8c6f30ca9 0x3d207cc2270a72 0x114c27f40f588a6 0xf34417864e844f) (w 0x80c2f144ff8796 0x154e0c081d88a73 0x15c613d82730651 0x160e0a481510091)))) (q (q (q (w 0xa241b482b30859 0x53c227459f89da 0x125401188028b7b 0x8c01283f28baf) (w 0xbcc18183688bc7 0x8140ec45eb86f2 0x9441fc417782ee 0x219c432420588ae)) (q (w 0xeb21fcc0010d6e 0x17de00083ab10ce 0x1b9a2fec2730dcd 0x110c2d445ff84e2) (w 0x67c1e681eb084e 0x13643c484d50d42 0xbc2300c5230a4e 0x142c1e783531012))) (q (q (w 0x7ac0f08427085e 0x11fc11884810a4e 0x78629184b30936 0x1a8407287cb09ad) (w 0x18040f08603832a 0x11fc03482310a4e 0x786259849b0902 0x68421681e50329)) (q (w 0x11043d085090556 0xd4c0f2842c8c03 0x60a0f2c7a10a12 0x107429241838a0a) (w 0x142c0f38368883b 0x107c29241838306 0x1a840f2841d0306 0x202413d82f109ae)))))) (q (q (q (q (q (w 0x1a430082310492 0x149c24d848108fe 0x74a0c1c4b30706 0x79417888290676) (w 0x37c1e78551032a 0x13241c1818301ca 0x120423f80690c02 0x60e293849b0966)) (q (w 0x16a422182130a11 0x1354350819f079a 0x79629384d90f12 0x7941c181e10305) (w 0x11fc11880690c02 0x12cc293849b0902 0x74c06d844e8307 0xd1c124827b09ae))) (q (q (w 0x7ac0c58427079e 0x1a411881830c06 0x12cc1c1848108fe 0xab4217418b8a46) (w 0xc4c12f41e1884e 0xc09c8841020a 0x1ed412e860e8273 0x148c066810107e6)) (q (w 0x654070813d0462 0x103c09c806903d6 0x37411e82b1055a 0x148c0f081eb032a) (w 0xfcc207413980d2 0xbc409e831302be 0x4e42128289051a 0x1a8406e80e109ae)))) (q (q (q (w 0x8f40f081eb032a 0x11fc03485230316 0x4e625983830902 0x57e00083390c1d) (w 0x12cc09c852508a6 0xa241b883688273 0x212c17386208317 0x1a8409881e10492)) (q (w 0x1e2426c819f0b52 0x1a409c84d5079a 0x12cc240847f0462 0xbc42df860e83cb) (w 0x21c1d7800083d7 0x97e13b857103a6 0x7aa146c045052d 0x7840f2823f04be))) (q (q (w 0x16a435081310306 0xf343c484d9033e 0x8c4034813909aa 0x796259848108fe) (w 0xe9c1d780af0721 0x1a840a781f70002 0xe443de8000815f 0x60c05781530422)) (q (w 0x9dc11f823d0a46 0x4c4228875b05d2 0x13640cf85a90d42 0x11fc11880690f12) (w 0x4e426a83cd0902 0x7da057c1e50966 0x5340a5842d051a 0xec14b414b8262))))) (q (q (q (q (w 0x52c0578151085a 0x8f4229852305d2 0x4c40f284510eb6 0x13640cf85a90d42) (w 0x11fc11880690f12 0x12cc26a83cd0902 0x794229860f0272 0x4e62de81f6815f)) (q (w 0x152a0a5c1e1084e 0x546329800d000e 0x5a40b3803d0fc5 0x60e0fb849f02d3) (w 0x1a520f2c30305e9 0x12020f5c4810b4e 0xa62108c51b0ad2 0x92212fc36b0f1a))) (q (q (w 0x11441f8428d85ca 0xa6619a861a852f 0x9e2172c48d0cc1 0x8fc1c8427988aa) (w 0xcd63bb82f1847a 0xd1e19387b300f9 0xabc35e85cf071d 0x1c9a157c30d0716)) (q (w 0xe2e215842909ce 0x135c26c827b0fa5 0x8fc3e984dc871f 0xe3e1c784af0612) (w 0x144421380470849 0xfdc231440f8a2a 0x107e195860e883b 0xabe28482af0a19)))) (q (q (q (w 0x21b2214c045014d 0x13c41b344af839a 0xdec28345058142 0x1042284c5170a3a) (w 0x134e269811904f6 0x4940ac803103b9 0x9ec13886788063 0x150e2a185308b7b)) (q (w 0x14922e7c1bf0651 0x137c370460188ae 0x184e13b84108c07 0x18ce11f824305b1) (w 0x1ee2320c6d90d59 0x59a321c32304e6 0x1840cc403f807e 0xe9a322c1c70382))) (q (q (w 0x14c0ce464785a6 0xfe01f816a833b 0x5aa057c4e7015d 0x1222324c1170226) (w 0x12f4093464b8966 0xc8c13984dc824f 0x5840fc464d896e 0x7dc09a80168ce3)) (q (w 0x1164435413583ea 0xe34418873e83eb 0xfe41d687730d86 0x145c28e86b70d76) (w 0x8cc1e0438d86e6 0xfe61e585608783 0x15a22b0c3cb0acd 0xf2c1df45678466)))))))) (q (q (q (q (q (q (q (w 0x15a6118886e877f 0x1f7233ac3170f3d 0x1304417468b89ce 0x1ace25c88108d43) (w 0x1b72253c4e5094d 0x13b40c546bb88aa 0x1afe11788468317 0x9e2301c4b30c05)) (q (w 0x8c43aa42798442 0x49e27481268da3 0x1f0a36ec4ed0fa1 0x13bc3f746e18986) (w 0x1bd6259884a8dcf 0x213a37bc4c51091 0x12f40ae46fd88a6 0x89e294822682bb))) (q (q (w 0x173a2d4c0110b51 0x87c40b45cf8a42 0x84628f82108e07 0x1f821fdc45707f5) (w 0x12f4430470b89da 0x1cf600488748e6b 0x165219ec33d0c99 0x1b243ca45958486)) (q (w 0x1cfe37887d88c9b 0x4fa2dfc4ed0b7d 0x91c41b413f89d6 0x13ae22d887c848f) (w 0x6720d1c4c50345 0x43c00f419d8006 0x1d16273877e803f 0x203a33ec23d0cf9)))) (q (q (q (w 0xf1c17b47478982 0x1d5627287f285ef 0x20aa3b9c3c510ed 0xf1c24c477f88a6) (w 0x12660078888878f 0x1d921fec3c507f9 0x149c2d7476589be 0x936277824c8b5f)) (q (w 0x15a1a1c3430ff5 0x1304358405788b6 0x576274815c8d63 0xfea2d4c0e70b51) (w 0x12f443143fb8982 0x16fe22985be8f23 0x1822123c527048d 0x11443a2460988ae))) (q (q (w 0x60e11081828e8b 0x9323b2c5290ec9 0x524226424d86f6 0x169c258848086f7) (w 0xc00280a68f37 0x1eae10684fa8f3f 0x5240a047c38bea 0xb220a0c167007e)) (q (w 0x3a40b541678bfa 0x1f2e2b280c88bfb 0x68408484c30385 0x1fc420847d181ba) (w 0x13a429247d387d6 0x5f6261817c8fab 0x1f6621381e1089d 0x1f6e32d83f70ccd))))) (q (q (q (q (w 0x1f76316848d0c61 0x1f860c784bf0381 0x7aa3cec4c50f39 0x123432b47e3831e) (w 0x5423f7c6550ca6 0x442a685ad091a 0x5463f78007001a 0x157a0c3c1870b51)) (q (w 0xb222d4c48703ea 0x1492131c263045a 0xba423f47f388b6 0xba43d947f7897a) (w 0x116435547fb897a 0xde614a83788d57 0x202621588150859 0xcac36d82710e09))) (q (q (w 0x840e34705864e 0x9d426e480f8046 0x1154217481184ee 0x1f640a68426902b) (w 0x1b2e03c86ca902f 0x70c0e380fb030d 0x12f429241878986 0x10cc24684f8904f)) (q (w 0xc8c1a982c89053 0x20be273853c9057 0x20d629384e30a15 0x77e1b4809103bd) (w 0x4400680070029 0x1c06648378ca2 0x24c2c048478022 0x12cc24d84d68b03)))) (q (q (q (w 0x15be038856e89af 0x1321edc0f307b5 0xe605b80b30072 0x1512026c56f0ba5) (w 0x193c0068011000e 0x177c079865c8023 0x1e3438283668167 0x9ec19f40b785d2)) (q (w 0x9d419f456f84e6 0xa44321484984de 0x120c1ef8061019e 0xc342d287fb067e) (w 0x1abc2b782490d7e 0x1e3408784bd016e 0x2de17484e906ce 0x12c42948389074d))) (q (q (w 0x1e92087c23f04de 0x1ba21efc6c308b6 0x46c0ab484b89c6 0x14542888816909f) (w 0x14dc21f84f8902f 0x32424085650916 0x32628985110762 0x7640ed80330189)) (q (w 0x1cc03a80cc8067 0x15fc1bf883480e7 0x31631886210c5e 0xdfe1e883cd09a9) (w 0xb0a41ac5190a22 0x8ec39f485b8866 0xc9a11dc2330462 0x217e289806900c2)))))) (q (q (q (q (q (w 0x1a1e28b85130d0d 0x1f4a430c4bb0c01 0x4f40ab80db01d2 0x8243c048638236) (w 0x9ac21e85468f03 0x119c231848d092e 0x18942fc8547899a 0x18bc1fb84d10c5e)) (q (w 0x4dc40b818290cb 0x17ec0fd82030bce 0x21ae27a85150a22 0x18c4436c5290c45) (w 0x21d6294800090df 0x1342432c86510dd 0x1dfc30745478a8e 0x53c0c148778c42))) (q (q (w 0x4dc21387d9102e 0x1f720c1c5150a22 0x144c288848b0f4e 0x21f620e862e902f) (w 0x21b443286310866 0x21b6295862290cb 0x46c3ec486590ca 0x144401981d90286)) (q (w 0x11a443b40338a2a 0x1332441c4f50762 0x122c0cd80c90806 0x220c31684810f36) (w 0x18940aa803302ea 0xec428985110b32 0x15942a0862b09ea 0x14ac31788650452)))) (q (q (q (w 0x218a019c5e70406 0x144c2888427081e 0x1522064c52b0a2a 0x119424b84010546) (w 0x10c427c84fd08c6 0xcc2dc80c98192 0x18942fc85e70406 0x158c31586290762)) (q (w 0x14ac31788650452 0x3a438d83ea8067 0x1444213811b02ae 0x18a41d885150a26) (w 0x66e295862f10ca 0x10c434c878109f1 0x15942cc86250336 0x14ac31788650452))) (q (q (w 0x13d401981830b72 0x66e2fd83b10c56 0x3a41f583f50a8d 0x12042e98175035e) (w 0x17e424587dd102e 0x145428985110c4a 0x14ac31788650c52 0x66c1d884f50066)) (q (w 0x15a409d87988067 0x1e3c34387e10f36 0x66e3f187a7031e 0x1f62207c431081d) (w 0x7640ca811b01c2 0x120423f817500d2 0x150628a85130a22 0x145c28985110335))))) (q (q (q (q (w 0xce01986228337 0x20922a3c52b0001 0x9b415182ff091a 0x1ad42c984f908c6) (w 0x17e4101826d8866 0x151c31788650c4a 0x17e413642ff8066 0x151c31788650c4a)) (q (w 0x1714237426d8066 0xa8c2a782f90132 0x15940c287ed091a 0xfac1f485370056) (w 0x118c1fa84010806 0x144c28884330d6a 0x15fc1d885150a2e 0x7ec104820d0416))) (q (q (w 0x18bc17f85e704da 0x166431285f90a8e 0xce01988650c52 0x55c0ac801b0185) (w 0xce019886e8037 0xfd400b840f08c5 0xfac0e381c10052 0x145428b851307e6)) (q (w 0x30e02286ac8133 0xfac3e981190131 0x5a04cc5150a26 0xfc0be81c1004a) (w 0x1f4c08b81190c92 0x144c35380ff07e6 0x21da012c5150a2e 0x5d407481c103d6)))) (q (q (q (w 0x145c28981d907b2 0x1454213811b0066 0x9431483f70a22 0x179c2a3886b0c5e) (w 0x5f62fd84f50306 0xfdc0be843108c5 0x18bc2fd80250c52 0x10cc231417d8a8e)) (q (w 0xfdc0be862b038f 0x18bc2fd80250c52 0x1f720bec86f0a8e 0x82e2f3848b0a82) (w 0xbdc213811b02ed 0x1004201843105f6 0x133427c84fb099e 0x60c43585e70416))) (q (q (w 0x14442fd85990bf2 0x151c31785d30a2a 0x125c3c3417789ea 0x13e434b84630242) (w 0x80c27e8417054e 0x100418e41218866 0x118c01a82a1092e 0x1cb420b859309f2)) (q (w 0x28431040358866 0x15fc20b811b03ee 0xd40c1c1fb041a 0x10cc090c1210bce) (w 0x18942fc81770c56 0xcc28b85110b32 0x5f443785470c5e 0x5f613483c682ef))))))) (q (q (q (q (w 0x1f1c07684cd09a2 0x17e404c862907ee 0x18bc01985fb0b32 0x109c08d815701d2) (w 0x82e28a85110862 0x75434b80c901a5 0x127c06140c98d32 0x53c06485e70296)) (q (w 0x10bc21387d90286 0x3a408181570236 0x17e420e86290132 0x14442fd85990c4a) (w 0x13d42dc85150a2e 0x151c2dc820b0c5e 0x179c0cd88768133 0x13d42a380990406))) (q (q (w 0x13d40bb85470a5a 0x3a442787d88133 0x144440083eb01b6 0xf1a061c5150a26) (w 0x1334268846704d6 0x3ac31480c307ea 0x109c08d815701e6 0x14442cc85f90862)) (q (w 0x174c27a85b90a2a 0x18a41fa80c28193 0x16e4064841d08c6 0x2843f240c389ea) (w 0x1444310860f06ea 0x21b4061862e8193 0x2660bb862b0132 0xcc31285f90069)))) (q (w 0x144442d85e70306 0x21b431780330a2e 0x2640bb85b90866 0x151c090862e806b) (w 0x14442cc86250bf2 0x26621980330a2e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224),(3,1026919682631073927),(6,1026919682631073931),(8,1035926881885814886),(10,1053922586415644778),(11,873796744135131270),(13,10847144912193176551464),(15,75566276427615165891543194),(18,77682634535756256169615535),(22,626472622208519147851827871956),(24,481918149437284363),(25,17248731235),(26,141302412525693),(28,66498447197157976790245524),(31,8781505959783715618955),(38,117659959230487),(43,38884584343482236270221539844836933766),(57,7932973744041330139274),(74,15089733922307694616582),(75,633894217187840459662752759965),(76,141301606490219),(87,77380440032896890051510454),(89,9150620988537844391975),(91,8966167083895043580058),(98,9002974981652933967900),(99,11289668611578937106450),(100,9482684923508562550941),(101,873790146729820294),(102,873792345753075846),(103,873796743799586950),(104,124804368777350),(105,14905419600110310195234),(106,873791246241448070),(107,873793445264703622),(108,873797843311214726),(115,107214464712872),(119,544992186337779753),(122,9445840980454938370238),(124,3689727158896883720198),(130,609138438938087850119729102982),(131,1103514963975757970),(132,1035923583082487942),(133,1035927981128999046),(134,135797739970659),(135,614092314494007733590001352861),(143,74357424376962983069401222),(147,1094498968963571890),(148,181424519471114),(154,5071082779079073583269422193369222),(156,623997346408233102601044181146),(158,837765199746654346),(159,601711101044335287937543651466),(160,589331096188585190322248999078),(162,589330187870888980417432633482),(163,75566497752504807019888787),(168,76171477310752275358351477),(174,1094498968963571893),(175,16711885006),(179,589329887115299721591163273350),(180,589318098612647798129680408722),(183,1450158),(184,522480784196984887),(190,2535600817311067879815307969495074),(194,194621209362531),(195,571997213932168743173653627030),(197,1058469622188712090),(201,1013422079767593006),(202,837769598330101906),(203,1089971177462849682),(204,1089973376486105234),(206,64987437582170569999507595),(209,569517404844666217381389058182),(211,5192920855579336619282645187756244),(227,8389484648),(239,75565981279706128650223658),(240,9224444022773874532522),(242,1089992620489990290),(245,623997346814250652546679382194),(250,9445858999252299530415),(258,9076838535089926774950),(264,9003105614084372316335),(270,9482639867718797721756),(275,9335160516013083713726),(276,194620672491619),(282,14794739153262386675778),(285,9298285049412409254083),(291,9335174032859615396053),(294,633901773749093410625889607867),(303,75566497788544600430035082),(304,1035941177416278150),(305,71939572746743123132670154),(316,1058448728514674830),(320,1139544861244612796),(326,68916704768357243050016915),(331,9076856557736384053414),(332,1135040160829743221),(333,1053962173263995018),(334,9076766475296865173639),(339,58830449516621),(343,5192923331761277647002337042514108),(352,1040445877024571527),(353,486447590205251631),(355,68726658236496),(365,6912663599),(367,30226244917210667918311442),(370,8929278042715825545322),(376,1135028616763613340),(377,1089988771796639890),(378,1089990970819895442),(387,385066),(400,9335165011363018154126),(409,7181131823),(410,77380550627779193211191452),(414,9445854480258100175032),(415,1094495120471548102),(417,5071218968200906540776716456509634),(418,8412728726838417309849),(419,74356907868128917591359634),(423,5192920855579336619282645187797208),(429,3154329622),(443,68917073748282960456048834),(444,1058466323049701515),(445,130307833036971),(446,1908816),(447,1153058410315161816),(449,9224480055968940105941),(453,8781713157805858963626),(454,42041460313226811324623398242581192864),(455,42540407648905925585154422176696664231),(474,9187550532427431993513),(475,1153055111243063479),(476,9076892583234062950554),(478,619041959399944847107890200714),(479,16577749207),(480,16242262243),(481,125903880405126),(483,309521584144417456451582492706),(490,59380540923943),(493,468430990793433135),(494,4243233078742872416303),(495,564568667813838567285166661771),(496,4990049712380053956062190012653718),(499,636374630959568677409763016851),(508,16712130787),(509,1040455773166624934),(510,2454431560583041301546289728946210),(511,1071971074416164939),(515,626465670036407043956284080288),(518,136355080093864),(520,136355079848104),(526,8121057383),(527,1108000970880106646),(532,914332989407846546),(538,74357424358937587900334227),(539,9445859000901835546814),(548,138554371817676),(549,138554371817644),(550,130307833036972),(551,138554371571884),(569,1117028513717313716),(585,5071191729288469771291999106973838),(586,40878669783020095706754333497168642182),(588,589328375552210345581478461579),(595,1139547609687875765),(597,5111781311527836122423186156847252),(598,1117027414004367540),(599,9445854489604351516841),(600,1135043461982617780),(602,9187550532427432255689),(617,15638143161),(619,9445872513350522175672),(629,569514986993022482873876332678),(639,1108011416844623974),(640,522480785875066962),(641,9445840980454132924603),(642,990912328639144093),(644,9335151509363182117055),(647,2854838431414987508888248536998654841682780359),(663,16616688732438838669006218255830958086),(664,14315123789751604543522),(665,14942159955973048975366),(666,15089733908562725388294),(668,6862846396840845221949),(669,3187043),(670,9445858999252769292471),(671,10884029409635961733186),(673,11326751249810657181730),(674,1035908187906162790),(675,2105593),(677,1089951383434608754),(678,1116972981198831736),(679,15052993570294320398402),(680,1153056759906500728),(681,517946946456313898),(682,633894217187853974860151144608),(684,5071082779078704499753216306626618),(685,30226429389155004641198104),(687,15705358563),(688,16577749175),(691,16040878255),(692,116009685147786),(693,1058466873409683663),(695,1094502817254269129),(696,1108013615867830422),(704,119857236893723),(705,8744666513181148037259),(710,77380587633871627180802252),(711,9335178530961349116092),(712,819735405792378934),(713,68726658138172),(714,77380034118939082298540192),(715,113259496685702),(717,117659825176744),(718,119856566452358),(719,8670987648569556943002),(720,609135416402128351665124376726),(721,1071971074416656455),(722,9224480055968940138709),(723,9224480055968940073138),(724,5192915902307911486737922668249263),(725,936862535504093326),(726,1134987379708313724),(727,5132068675007781681574941344465090),(729,1126020867819135003),(730,633901773896694388662761914580),(734,1094503917571219657),(735,9298217483321558556876),(743,7969961822626881396903),(747,40878669783020095706754333497168642191),(753,9076870067985174356103),(757,5071201630088516470234298402881675),(763,77380439960826649750552736),(766,8781505959783715422247),(767,1035947225669755014),(768,9445859000901567111358),(769,1139547611231699122),(770,5192923331761720431916548974321869),(772,70730683825120790760251596),(777,136355079921832),(793,14295900366),(800,7010586989214609522822),(801,609136927743874817037296058562),(802,609139646351094299023111520422),(803,1153045214430691409),(805,9224493566767822160050),(806,75566497793053148128592076),(822,6980165699),(823,6980165667),(824,619027450519005852854880780431),(825,1071970524325290126),(826,119861331779735),(827,95668988403846),(828,1094503917638443206),(829,66528238952536),(830,589328980015106640997672132802),(831,614092617205145552003373007046),(832,74357719529374510963351687),(833,9076811512392650924182),(834,589328375478400849638631948430),(836,584376614952216345828366868619),(837,1094504467595583690),(838,9482666894264565645481),(839,8121016400),(840,58827831894030),(841,8781587041621452046475),(842,1135043461982617785),(845,1108003719860527254),(846,9261202387537900388491),(847,8121016408),(848,1044962122311327951),(849,7637807826663632085134),(850,5192915897471544062447305712992410),(851,74357719601440902302064815),(852,77380440041898040649777305),(853,9445858992654156021935),(854,117657543196806),(855,1094495120404332698),(856,1040450275608510671),(857,1139547610493149365),(858,8389484624),(859,76472970819351584162988192),(860,1040449725382910154),(861,1062978718233223343),(862,9335079445721964413122),(863,1026942225639629000),(864,76472970819350483778666649),(865,8412728724089973891266),(866,107214867234971),(867,64080595611984007657504902),(868,137453719216323),(869,7932955736791659724947),(870,1153060609606852828),(871,71939720325196013834436806),(872,1026942225236975816),(873,9335178536459779711166),(874,9445872513350522044600),(875,9076784491345178968211),(876,64986773391275532749979782),(877,135254360219798),(878,1058469622188753101),(879,68917073748282960992862402),(880,1040449725516931207),(881,1094504467595583658),(882,8781587041620982087847),(883,1058466873409495179),(884,633901773896694388662761914585),(885,9224362949183415115915),(886,138548934582331),(887,14026776683),(888,1126035163082170578),(889,1153058410315161784),(890,9224493566767822201045),(891,1094493471136735379),(892,4612167936026263920666),(893,990912328639144083),(894,1058460275534569670),(895,609123930057148844317820600390),(896,522480785875066930),(897,9076640358011872919699),(898,74357350617011035043365014),(899,522480785270726711),(900,4243233054552609906714),(901,8670983144970466771151),(902,936862535503896711),(903,16576823398),(904,66527702081616),(905,563016481056284752),(906,10133889062),(907,9224362949183414657171),(908,9445872513898733543533),(909,15637356660),(910,16576872562),(911,71939572733228475556675718),(912,563016481592983602),(913,74659803275195596707840138),(914,68723436503066),(915,16242229475),(916,116006262300770),(917,9224444022773874122891),(918,68726658187338),(919,111608819703906),(920,8781708645408595034254),(921,9224444022773874024587),(922,8966090515553747280019),(923,8412728726839155589314),(924,56628540203030),(925,8781505959231744204839),(926,77681896593925265436033159),(927,623997346814250652546679603410),(928,8120827945),(929,68916704763853643288092819),(930,9298253517067185127626),(931,574474002033400409435051335854),(932,1117027414004408500),(933,9076766473647597731975),(934,9187505493132019597506),(935,68727597850712),(936,3691397145),(937,63225878470681),(938,633901773749075396777202901147),(939,74356907868128919403749579),(940,9445854497300932370537),(941,633900564823282800447794643144),(942,66196621566114293829787783),(943,14026743911),(944,76171551079744411881054410),(945,8781713157805590528187),(946,626471413319570497324084535500),(947,4990042272347110940979743299911814),(948,609136019573621941037566181510),(949,68727262240860),(950,468430992672481327),(951,544992186337779759),(952,1094477526070509718),(953,309521583849251543470790049826),(954,9224362949183415132365),(955,1153045214430568608),(956,74357867112334850120122566),(957,8929260055251189686294),(958,1040450275608289415),(959,76171255918323485374070991),(961,94015425626186),(962,1058466322915647686),(964,9445854497302812229801),(965,100067235512335),(966,1126020317460406426),(967,1094498968359362743),(968,8966104026902922125513),(969,9335151503315868049581),(970,619040749920691389469426286786),(971,1130532713315066002),(973,623997346814250652546679341234),(974,9445804951657650806967),(975,102265051635847),(976,9445872510601743139036),(977,1040449725517127830),(978,1071971074416271499),(980,71636972226331059244212372),(981,68727262117917),(982,124802959237194),(983,14026637416),(984,9076892577185339195539),(985,1108004270019068039),(986,1071971074416656519),(987,68727262240828),(988,609136020532996765652872659138),(989,75264635318071910108684488),(990,1121520017039089872),(991,41875712513947110132050694097752965294),(992,1153051811836002509),(993,9297996746458153828381),(994,76171551079744411881152714),(995,66527366496326),(996,75567051312482144939860149),(997,224308023345251),(998,1139547611231781084),(999,4766935778193287541307972288839874),(1000,3854125821646007280145010619760774),(1001,74962477686174994006343846),(1002,9445840984854260048062),(1003,109408387129442),(1004,76171551079744411880751274),(1005,1117025763930816617),(1006,1135040161366614133),(1007,124801549918278),(1011,563016481593155672),(1012,1139544311555875029),(1013,9076874545743392981142),(1014,563016481593188444),(1015,1135043461781430389),(1016,9076870067985174831270),(1017,9445859000899956359343),(1018,1040450275608019079),(1019,9224471048769685381335),(1020,68916704772860842610278535),(1021,1094495120471548039),(1022,8929264583050610270409),(1023,1094477526137757862),(1025,609139646351094298472214610066),(1026,9445859000901835743422),(1027,9445859002551103185086),(1028,9224462037722743783594),(1029,5071191731404348201027432304984219),(1030,1094495670428213395),(1031,9076653869361651638407),(1032,9445854497300463296696),(1033,5192920855579336619280445359136969),(1034,9224430507025579237546),(1036,9445854495651665469621),(1037,1135041812513849533),(1038,9445872505652396794013),(1039,1121520016703463627),(1040,42540407648905925585154422178844410056),(1041,1126030213669077197),(1043,9445858999252769497278),(1044,563016481593188412),(1045,4990062088758242945810153457967302),(1046,619043168325737449487230222543),(1047,9445827471306397302967),(1048,1058466323519676623),(1049,619043167772330620927201632461),(1050,138005421269208),(1051,1053941280395296874),(1052,1103511116020621519),(1053,5132063721132041249219137427275970),(1054,74357867112334850120081609),(1055,8781587041621250498699),(1056,9224430507025982152843),(1057,563016481593065532),(1058,75565981279710533274091578),(1059,68915929865476964667949194),(1060,1094495120404390089),(1061,633901773822880387470550851801),(1062,71939093122388358162145482),(1064,71939720325199862192267465),(1065,9224480055967866044533),(1066,4990017522312218161334353390649487),(1067,63225878470678),(1068,1040450275608486035),(1069,563008783870550063),(1070,614092617205145552003373146310),(1071,1157543865919889555),(1072,9445858999252299669694),(1075,75264044999737504878420162),(1076,9445840984854058623166),(1079,17248731260),(1080,9482684902615425605786),(1081,75566829915520065695465642),(1082,2105597),(1083,1135040162776760534),(1084,8781587041621250531467),(1085,9482563316422213492875),(1086,136353804025959),(1087,1126020867820175507),(1088,69823878752919380542677186),(1094,76472970792326687394119834),(1097,9076892583234062926002),(1100,1941584),(1103,74356907868122321327022218)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s878853,get4 s878853 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s878853 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a2061c7f10491 0xd443741218ede 0x1c0c02f8870806b 0x15402980d1031a) (w 0x1dca0a1c51304f2 0x52e27c84cd05f2 0x11ac236817b1086 0x17e41dd862d0fba)) (q (w 0x18c410180330b32 0x183c3c2862082ef 0x1f1c233824b05a6 0x5dc0c1c62907ee) (w 0x5de2a3862f0066 0x3fc0a1c1430c1d 0xf64074814281ff 0xcc07f862907ee))) (q (q (w 0x5dc2f385470c5e 0x3fe2dc862b10ea 0x50e31687dd0e0d 0x50c0bbc3bb0305) (w 0xcc000852b0c5e 0x13ea0c1c5d3006a 0x5e40f981fb0296 0x1f74235846d02ea)) (q (w 0x14442cc85f90c5a 0x52e31880330a2e 0x32610680c90afd 0x4dc01981770295) (w 0x179c000852b0c5e 0x21d42e980350306 0x18ac01a85b901fe 0x18842b5860e81ff)))) (q (q (q (w 0x52e16e84fb06da 0xcc31687dd08d6 0x80c000852b0c5e 0xbec27d41778c62) (w 0x99c1e380f90996 0x17e420e8467087a 0x18bc1fb85990c4a 0x7407680010a56)) (q (w 0x18a41fb87c707b2 0x80c0bb801d8776 0x14ac31786310066 0xbe416f40ed8002) (w 0x8242a180c681f3 0x10f421f80f91086 0x119c23287410802 0xa8c07c40c780b6))) (q (q (w 0x1334200845f09ee 0x2063c05b018e 0x31c23640c98192 0x17e431687dd08d6) (w 0x6b401985990c4a 0x18c4000852b0c5e 0x3b42f380c9003a 0xcc000852b0c5e)) (q (w 0x3240a5401d8c62 0x1f740a1846b0bce 0x18bc31880330c5a 0x482063c0010a56) (w 0x14ac31780c70776 0x742e980330002 0x18ac07f8875006a 0xffa00ec86f0132))))) (q (q (q (q (w 0x168c1eb4033809e 0x266070879a806b 0x31e02a80530d59 0x106a064c2910ad1) (w 0x1f3a076c1dd0b66 0x183c310867305ce 0x4862a9862c81ff 0x3fe2fd862701fd)) (q (w 0x2fc2bf809303b9 0x17ec3138345075e 0xdd42bf4143803a 0x24404983690297) (w 0x183c310828f0e4a 0x5de315811b0c46 0xb3416080470d59 0xbbc17381630d86))) (q (q (w 0x189c30786210a4a 0x157c311801d0bf6 0x120424182110826 0x5e62f381770bf6) (w 0x1eda0c1c36d09f5 0x116c307419b8406 0x179c0cd81768413 0x153a0bcc1790916)) (q (w 0x25420c8461053e 0x1340d9872501ee 0x19f4124814304ca 0x183c31082e70d86) (w 0x10cc1fb84cd092e 0x166431386250bf2 0x80c31185d30bf6 0x3de1fb84cc812b)))) (q (q (q (w 0x25424381438916 0x12ec387871d0abe 0x46c23481790a3e 0x4842f381770826) (w 0x179c10185d30236 0x26604c87d8812b 0x3fa090c0550d59 0xa3c22a82ef018e)) (q (w 0x214c063c60f0c42 0x18a41fb8623099a 0x13d431780990776 0x60c1d3409988aa) (w 0x188c063848281ff 0x1b0c1a480fe82ef 0x742fd86270f9e 0x5dc245849d0c1e))) (q (q (w 0x5de31582030c46 0x2bc0bcc48b09f1 0x5dc37183bb0862 0x18ac101801d0132) (w 0xdb421884fc8133 0x31c147856b0856 0x12ec311860f0c42 0x18ac22a82030132)) (q (w 0x215c05c81da8133 0x18b40c08203015f 0x183c14786208173 0x2e605c85d2818f) (w 0x50c24040998132 0x18bc209855f0c52 0x1a1414881208287 0x19f4124827104c6)))))) (q (q (q (q (q (w 0x5de2fd862708b6 0x5dc1d3836d09f9 0x16a417782e70d86 0x10cc1fb84cd0916) (w 0x189c31781430a42 0x104c101801d0bf6 0x5dc07f41438c52 0x169c177848b0d86)) (q (w 0x50c259864b0902 0x17ec313860f0c42 0x104c2af8203003a 0xf7c35640ff8c46) (w 0x9fc1b683690f6a 0x17ec361872d0b26 0xec417382ef0c4e 0x10cc0bc84810906))) (q (q (w 0x12ec101860f0c42 0x26407f800108b2 0x2be0c080ae8133 0x179c04a80990171) (w 0x2e42748620812b 0xe9a04ac5e7012a 0xb5433e409986da 0x90c1b8883281ff)) (q (w 0x5e602681b08287 0x405f81838ba6 0x5d40ed80930afe 0x66e2f38203012a) (w 0x76a105c0bf0001 0x98e2bf82118126 0xeb430782d50689 0x17ec31383750756)))) (q (q (q (w 0x18843118263003a 0x179c101809502ea 0x2540ba81830336 0x85c10c859a812b) (w 0x85e245871a8337 0x17ec31386c10c45 0x99e1c4862284c7 0x82c04a82630c61)) (q (w 0x41b986208417 0xa94135855a84c7 0x1344231846705fa 0x18a438e83f7099a) (w 0x17e430788610fe6 0x137c234801d0c4a 0x9ae04a86310102 0xfdc266871908c5))) (q (q (w 0x18bc0fa826d8c52 0x66c08b811509ae 0x45e1c484df003a 0x11940fac32d0c8d) (w 0x122c24d862f099e 0x45c2c7850b0862 0x137c00e86230712 0x116c39d41178c62)) (q (w 0x183c0d9804f03ba 0x15fc1008093017a 0x5aa08bc5d3022e 0x183c22d803f0242) (w 0x188440681b301d2 0x41c485d3009a 0x9ac02681170c62 0x17f201fc5e7012a))))) (q (q (q (q (w 0x183c0d9804f08b6 0xfc2bf8093017a 0x179c135804d022e 0x18aa01fc0950ba6) (w 0xec413f8421082a 0xda431041178862 0x2fc1c641218122 0x189c311860f0c42)) (q (w 0x2fc1d5426b8bf6 0x122c267832d0c46 0x137c285849b0c5e 0x2fc36042a1803a) (w 0x99c15042a38002 0xfc04a863104d6 0x120408b850684d7 0x183a08bc4df003a))) (q (q (w 0x189c1b480ad071a 0xe9a150c6210bf6 0xcb430782df8d86 0x126c250862f099e) (w 0xa8408b82f78916 0x137c00e85fb0c4e 0x1a12150c5210c46 0xd44138820502ca)) (q (w 0x1b0c40683a702ee 0x126c250860f0c42 0x189c31182a10a16 0x18c426f801d0bf6) (w 0x99c04a85230a42 0xfc04a863104d6 0xda41ef80a682ef 0x183c31082ef05ce)))) (q (q (q (w 0x120c2fd8627022e 0x137c0bb803f0a42 0xbdc31180950c62 0x742fd86270c46) (w 0x18c413180950c62 0x189c151403f812a 0x80410840958bf6 0x60408bc20b0afe)) (q (w 0x179c2e9803f0c5a 0x5dc0ba811682ef 0xfc31641178bce 0x174c2f381750302) (w 0xfc08b8182807f 0x137c24d850a807f 0x218416d8628822f 0x2e4307862109d2))) (q (q (w 0x179c11285d3003a 0x2e6318803f0b72 0x14ba0bbc4e710e5 0x47409180f101d6) (w 0x14d43e580ee8307 0xfaa105c17f0a5e 0x11441dd8481042e 0x640ad42118976)) (q (w 0x8961fa8462842f 0xeec37183eb0862 0x8a4248846c84cf 0x14ba069c56301a6) (w 0x85c0d940198032 0x55c091811d0416 0x3cc2cc86250bf2 0x85e09281568417))))))) (q (q (q (q (q (q (w 0x6bc0c080f30416 0x100c00c420b81e6 0x47424584cd0366 0x56c0ab84810246) (w 0x166431285f90776 0x60431684df02ea 0x6410b862a8033 0x82c31481810e1e)) (q (w 0xfc2dc80b90c5e 0x84200cc5e70ba6 0x10ec094421189be 0x155c0c282c30836) (w 0x14bc29985350ac6 0x18ac0bf81810062 0x3c407581830422 0x604316801901d2))) (q (q (w 0x166431285f902ea 0x2e4317820b0c52 0x179c2e9803f0b72 0x18b438782668033) (w 0x48c08e853301a6 0x76c0ec80590236 0x17e431584510362 0x82c31485990c4a)) (q (w 0x6bc07580f101d2 0xc409281d88063 0xfc2dc862f0032 0x19e200cc5e70ba6) (w 0x9242de8409021e 0x189c40e84410b36 0x18bc10586290bf6 0x1284286803f0b72)))) (q (q (q (w 0xe2426f850b0946 0x7ec31182010afe 0x604316801d0032 0xc605c85e70ba6) (w 0x14c429d81850585 0xc4315815701d6 0x18b426f850d0862 0x1664312818103ae)) (q (w 0x16e4317820b003a 0x7fc0fd85d3007e 0x8042bf838903fa 0x188c05c85e70032) (w 0xeec25080c28063 0x18b202cc4510976 0x14ec114805908da 0x6bc07480eb0a62))) (q (q (w 0x17ec2cc86270c4a 0x1104245862b0c52 0x18ac270850d0a16 0x1661c4820b003a) (w 0x1434061c4e30c41 0x2fc02640d38712 0xc2c3d4844c81d7 0xeac158834506a2)) (q (w 0x6c407583ad0eee 0x742fd862701a6 0x1642e983890826 0x8040fe857f0062) (w 0x179c00c81fb03fe 0x2e401f85b90ba6 0x1d3200cc62f0c46 0x1f340908789055a))))) (q (q (q (q (w 0x15fc06283890336 0x742fd86270126 0x126c26f84c909ea 0x1440ad40318966) (w 0x45c1c4857e80b3 0x31600e81fb0402 0x17e402c818303b9 0xc42e985990c4a)) (q (w 0xc406281db018a 0x15fc04a81788063 0x174c0c080af0402 0x16e42f380310c5a) (w 0x6431180b9007e 0x12fc0f581c28033 0x1ccc02184928063 0x72c0e6859a807f))) (q (q (w 0x2be25c87c8812b 0x2e62bf80930bcd 0x74417872710ed 0x132a069c0190446) (w 0xff407c83d704d2 0x16c0bd82a70872 0x1c0442184f905f2 0x1f5202dc3b30a02)) (q (w 0x1f7402d40eb897e 0x18ac31080eb0c5a 0x18942fc862901a6 0x18c4101801d0b32) (w 0x64111862f0bce 0x13b4310405b8b72 0x88c26180d38a4a 0x1eda078c01d0032)))) (q (q (q (w 0x18ac31080eb0fba 0x16e4111805b01e2 0x18c41018019003a 0xd202dc62f0bce) (w 0xfdc1d8846705a6 0x17ec31480ff0b7e 0x5dc01f83bc806b 0x183c31080350776)) (q (w 0x17ec31384e7018e 0x16c0aa862f0c46 0xfe219841c806b 0x3c631786310c52) (w 0x4940ac80bb0e49 0xd4087c62b01f3 0xd602d85e70c62 0x31c1d8872906c5))) (q (q (w 0xdb431084ed10ee 0x179c31882031086 0x18bc01a87dd0c5a 0x16c3db862a80b7) (w 0x80c31780350fba 0x34a01ac5e70c62 0x6401a84b9003a 0x2e41ba812080b7)) (q (w 0x118c3ac84f881a7 0x46c2158431022f 0x189c07f874d0e4a 0x476101801d0bf6) (w 0xed405781490b35 0x2be1dd81770d16 0x13541d383f50f5d 0x13e427e848b06da)))))) (q (q (q (q (q (w 0x77408d88090862 0x4740578343003a 0x31c307862101a6 0x17ec313805b0a3a) (w 0x179c31882030c46 0x16e00c80350972 0x1d342c986ef0131 0x742fd862701fe)) (q (w 0x26631586310406 0x26435383f5038d 0x12e42f386310c46 0x88c07583c10c56) (w 0x183c310801d0032 0x1a4201ac03500b6 0x18c204cc1dd0176 0x16c01a85b9021e))) (q (q (w 0x137c29e40358bce 0x2543a686d480b7 0x126c3e687930882 0xdcc00e85fb0c4e) (w 0x2ee0618034815f 0x86c19082bb0c65 0xc141b38363015a 0x16d41d383ab0352)) (q (w 0xdcc425850d0a0e 0x16c05d85250c42 0x188c00c801d0446 0x11d42da405b806a) (w 0x31c41c856b084a 0x2ee30784e30a0e 0x2ec31581250131 0x74271850d03f6)))) (q (q (q (w 0x16c2dc862106e6 0x16e01a86230bce 0x130c314843110f9 0x6400e82230a4a) (w 0xd431084e300b6 0x1a4401984188133 0x20c44404033824a 0xcc31584410f0a)) (q (w 0x18a423282d3074e 0x742fd8627083a 0x16c218862f0bce 0xd4311862106e6) (w 0xce30780990b72 0x50c252874d05bd 0x189c3e6850700b7 0xdcc271801d0bf6))) (q (q (w 0x2ee12382de8133 0x1d3443f810709b1 0x2bc147856b012a 0x17ec31384430882) (w 0xdcc27184b9003a 0xccc31540958132 0x183c11185b9012a 0x12e431084e30a4a)) (q (w 0x179c00e80350066 0x183a019c6230032 0x16e407c862b08a6 0xcc2f386310412) (w 0x25624584cc806b 0x146c00e845704d9 0xcc01a862106e6 0x55a057c60f0c46))))) (q (q (q (q (w 0x30e09280ed07aa 0x7ec062805b0501 0x18a431584310186 0x115c22980990b72) (w 0x742fd862708b6 0x18bc30783730a36 0x188c2f38621015e 0x162a019c0350066)) (q (w 0x5aa01ac589091a 0x211a02dc111022a 0x70204cc0e7001a 0xc3c03640af8196) (w 0xf14265405d80ba 0x14054406d8792 0x33c05740a98006 0x3c0098544815f))) (q (q (w 0x3160c880ce8187 0x2172065c4c30c01 0x1ac403c849901a2 0x34e37087a304ae) (w 0x39e0dc831f07e5 0x2d2076c85d0651 0x8c39e40f98096 0x1ec06840ff8346)) (q (w 0x13fc076410f80f2 0x32435c40ed84ae 0x19fc30986b10ffa 0x95c27f86a110ba) (w 0x3b2064c7d307a6 0xf341f440ed87a6 0x3fe07f81c88223 0x95c35883050ef1)))) (q (q (q (w 0x1b5433a847e823b 0x2012090c4df0936 0xc14326412389c2 0x142c28684ad088e) (w 0xba4069412989c6 0x1912069c4570986 0x55625c86f3071e 0x19620abc43305c9)) (q (w 0x5de32f865b1052 0xd0403b83e10d51 0xa4405741798986 0xf940f540af845e) (w 0x1720bdc4bf0392 0x13a43fb405d8356 0x2de1e680b682ff 0x209a0c1c5270da9))) (q (q (w 0x87c0c3418589d2 0x66e1c08764830f 0x4d20d4c2411025 0x6943e841358442) (w 0x4862598120834b 0x1cc20bcc1cf02f1 0x12840cd41ab88a6 0x6a613a81a88337)) (q (w 0x48208ec4c10239 0x130407641218a4e 0x32626080c881db 0xd9c1b181910851) (w 0x32a0d7c4bf0912 0x8ac29f40cb89e2 0x216c20c801b053e 0x6e21981250d6a)))))))) (q (q (q (q (q (q (q (w 0x49632f820702ed 0x420bbc6ef0599 0x460a884cd07ee 0x4962f781250b0d) (w 0xcdc19a8849075d 0x3b408980c882a3 0x32622b86a107f6 0x1cfa076c69b05b1)) (q (w 0xba427481af0b4a 0xdcc0d741b9898a 0x10720d7c4df05d2 0xdcc2b541c18862) (w 0x114087832a8387 0x6bc1b3836307c6 0x137c26182e906e6 0x123433d85c28397))) (q (q (w 0x2620ebc5c90b8e 0x644365412b8256 0x77603c86d683b3 0x1dc20fec69f0a89) (w 0x63c10f84bf0ece 0xa54148845c83ff 0x20242cf81388403 0x1c9c05282010276)) (q (w 0xfdc1d987d68273 0xa3c3e2887e8277 0x1a4401420189da 0x1d9c38142078392) (w 0x82e28f87ea8413 0x120a108c45b05a1 0x1a6c130421785c6 0x64417788928437)))) (q (q (q (w 0x11c41f4229897e 0x63410f82088457 0x64421a84888413 0x13140ee4241897e) (w 0x98621a849483bb 0x99e022803d0e3d 0xa4402986af0e3d 0x200c010814484d3)) (q (w 0xc07584f109da 0x3ae1118525000a 0x9ae00083390ef9 0x87c065426d8c42) (w 0x183c13ac0330197 0x9b413580010a56 0xa7e17386c284db 0x3ae07e845b01d5))) (q (q (w 0x169c1af86c30e19 0x157c004864b0392 0x429584b901ea 0x12041e884e904da) (w 0x14ac25c80f50abe 0x3d6274826d0002 0x8401486c30595 0x1e3c07a85a706be)) (q (w 0x157c3138009031e 0x87c25c84f1086e 0xcc30780010a56 0x10cc08b402984da) (w 0x3d6000852b041a 0x429582630175 0x18aa05dc60f0c4e 0x208bc57f01ea))))) (q (q (q (q (w 0x45c31842a18aaa 0xa40a1874d0176 0x13c4313860f086e 0x24019821f0142) (w 0x9b4000852b0972 0x20843e082ae8053 0xa8e000852b0492 0x1e7c10f81e70391)) (q (w 0xeac1bf82a3015a 0xb8401582550f7a 0x1fec194835706c2 0xa403d8339064e) (w 0x429584b90012 0x79e310802984da 0x1dc417a83050f75 0xdfc01582550152))) (q (q (w 0x1ec19c83270652 0x14136802903ce 0xa6000852b0972 0x15fa054c2830e99) (w 0x18c405c85e70df2 0xe9a05cc37306ea 0x45c1ba83690572 0x50c3a680bb0c62)) (q (w 0x79e1ba81168177 0x3ac281813f0175 0x1494313860f0196 0xc019821f09e2) (w 0x429584b90012 0x138c41040bb8052 0x92440f837106d2 0xca41bf82e104aa)))) (q (q (q (w 0xce413583270ff6 0x12e400480bb00f6 0xa601480010a56 0x96430840bb8c42) (w 0x2ec03d83390652 0xa600084b90052 0xa841d683830d85 0x163a05dc4e90002)) (q (w 0xcb434f413f8382 0x9b63af83a684d7 0x18bc153c26b04c6 0x18c2157c0010052) (w 0x18bc31482af007e 0xabe00e862b0052 0xf04309818f0d19 0x32c1f983f10582))) (q (q (w 0xabc081845704b6 0x32e30780330052 0xf0415784570bc5 0x32c01180210ee2) (w 0xa9a065c0330c1e 0x130c31480010a26 0x63e014862f0196 0xfdc0c781c70c61)) (q (w 0x18ac014862f0c52 0x2232065c0cb0986 0x7a41078473047e 0x98c2c785070b6a) (w 0x144c27886270002 0x16fc0f48280831f 0x114c14784f1085e 0x184c08c880e838f)))))) (q (q (q (q (q (w 0x40c12d83f10356 0xb9c0e385610e4e 0x1b0c00f856b1072 0x1ed416b82d506ee) (w 0x13c4065828f08a6 0x189c3078033043e 0x7e01480090002 0x163c20380ad0f3d)) (q (w 0x1b7c258825f1046 0x1bc419883370e6e 0x5740bf874b0f1e 0x427482e90ff6) (w 0x131401480090006 0x175a065c01f00f6 0xa0c3da82cb0a46 0x3ac36182490233))) (q (q (w 0x143418259053a 0x7c03d84c50012 0x14a41b984e30d9a 0x95416c40eb8002) (w 0x439b8329074e 0x107430b415d8012 0x90c2da84310c3a 0xdcc36680eb02ba)) (q (w 0xa400084e30a52 0x32c00f807b098a 0x1fbc33d40eb8abe 0x5fe32a815d8c9e) (w 0x7a619680010e6e 0x140f482d50231 0x157c06580290012 0x1ec12c83290002)))) (q (q (q (w 0x51208cc01f098a 0x88c07e805508b6 0x1fe202ac0030232 0x1cdc3d9832905c2) (w 0x187a08cc0090002 0x187a107c619007e 0xb4c30c82558d6a 0xa4107861c84bf)) (q (w 0x15607580550c2e 0xda4050c0a10181 0xac4156833b075a 0x46412185b50f82) (w 0x429483730d9a 0x7c03d84c50052 0x154278855f0196 0x75e0eb85ca81d7))) (q (q (w 0x1a7c32d874f0cbd 0xa761d98470841f 0x83c32e86630cce 0xa0c38681c902ea) (w 0xa400481e905aa 0x15410f855f0196 0x1d2c16e800101d6 0x1ec12c8329065a)) (q (w 0x133202ac01f098a 0x185c30e83f70532 0x5b408a812a841f 0xb4c233411582d6) (w 0x3ac02a820e8257 0x1562af80cb0052 0x32e00084e30da5 0xfcc1f784d30415))))) (q (q (q (q (w 0x1df412e82e90782 0x131402a81030dc2 0x46202ac01f00f6 0x417486dd0de2) (w 0xa3c21640eb89da 0x38c1e78615027a 0x3a402c413d89da 0x148c22988030b6e)) (q (w 0x4640c582891016 0x140018001027a 0x154075872709da 0x4f600f84c500f6) (w 0x46430a82270b7d 0x1b0c3da416b8002 0x82e004800108a6 0x4c609884451011))) (q (q (w 0x1f04107c32d09a1 0x7c43ec88090a2a 0x4c410f80010392 0xac10783288263) (w 0x185c30e83f70262 0x62c144883b0416 0x5ac11e82450486 0x24000813d043e)) (q (w 0x3ac39384ed0052 0x7c262807b00aa 0x200c09b81e08057 0x88c07e845502d6) (w 0x1c9c27680050056 0x131403d805501d6 0x1bb40ed402b803e 0x7140c3819881fb)))) (q (q (q (w 0x104426980dd01b6 0x97414b8337079a 0x3ac01581030efa 0x7c262807b00aa) (w 0x7e01480050002 0x1a7c31e402b8c42 0xcb4014801f00ab 0x131403d82590652)) (q (w 0x184400f86370056 0x134c0e24029803e 0xfec22b847d07e2 0x40c03d8611098a) (w 0x1df419882f504ba 0x1b84002801f0002 0x2ea002c02b0052 0x41a586df0112))) (q (q (w 0xa63ff8032803f 0x22c04386b703d5 0xae25f81cf036a 0x13741d383730f35) (w 0x13a42d386c3003e 0x14ac3cd401f8002 0x374089801f0a52 0xac0148109037a)) (q (w 0x14000824100fe 0x189c2fd84e9097e 0xa610f8032803f 0x99c134401f803e) (w 0x743f9402b88b6 0x12fc00f822300f7 0x5200fc55f09d2 0x15f2044c5ad0ed6))))))) (q (q (q (q (q (q (w 0x17fc1d3408b8f86 0xb9c01e86c30596 0x13a400086eb06d2 0x2e414886270bf6) (w 0x9043b480cf003a 0x1400085b903fe 0x2ee2fd84e9097e 0x32c29580c50061)) (q (w 0x2ec22d802b0fe6 0x13a425f80050002 0x157c31580290bf6 0x10da00fc60f003e) (w 0x12fc01484e9003a 0x92200fc60f003e 0x1b14295802b867a 0xdc41b783750e7e))) (q (q (w 0x2bc357836306e6 0x1400081bb036a 0x12fc24482290de2 0xc6174878f09d2) (w 0x168406783710dd5 0x1400080310db6 0x12fc24482290de2 0xee2018c2e909d2)) (q (w 0x14ac39f81b9013e 0x12fc00081850196 0x165c174878f09d2 0x2be00282290062) (w 0x1cdc1b984dd0e7d 0x2dc3c683670772 0x13a417486f10002 0xdbc01581b8816f)))) (q (q (q (w 0x27c1b181af06e2 0x2bc28a80b7008a 0x6ec0da8597001e 0x12243c78031023e) (w 0x1bc400280010452 0xae27484bf05d2 0xc604586ed09f5 0x27c1bc84830916)) (q (w 0x93c30f836d0d5e 0xdcc19f836f0492 0x1bdc068829506c6 0x157c36e8737000a) (w 0x1bc4000802b0466 0x7c25f82e909d2 0x2be3e3861c8117 0x22c23b81b509b6))) (q (q (w 0x185c2b7824b0762 0xd8c1b78249049e 0x1437b80d1052a 0x1b7439b8327067e) (w 0x401582330abe 0x12fc17484e90de2 0xe24060401f803e 0x429486b7074e)) (q (w 0x1674007861100ee 0x1400f862100f2 0x102c257402b87a2 0x5bc0a9800d0117) (w 0x1b4422483910162 0x14ac40f80470076 0x112404586888077 0x3041c380b1012e))))) (q (q (q (q (w 0x20641d7803b0596 0xac3df852b0f7a 0xf4433a831f0d86 0x424084890b4e) (w 0x3c3088077097e 0x7c31080790b3a 0xad2015c55f000a 0xa1c16580370382)) (q (w 0x1b0c1d3831b0e6e 0x4294800f0d9a 0x19d4378403b8fd2 0xccc2f440478e6e) (w 0x1ada045c6390b76 0xe241c280470182 0x6d4090863d0076 0x89c3f9855f0056))) (q (q (w 0x184431b8077097e 0x1403c859d001e 0x14a400f86210c6a 0xec31e40478002) (w 0x167430886370c06 0x7c310800500f2 0xb2201dc0470376 0xcc418d80b18d86)) (q (w 0x128410b40b78002 0x157c14980b68177 0x148c294803b074e 0x11c0dd80bb0d86) (w 0x3c0008611097e 0x18d400280790b3a 0xb3a01dc01f0c42 0x93c16480c58082)))) (q (q (q (w 0x2ec361803b0d7a 0x402385230376 0x16740078611097e 0x188431a800500f2) (w 0x19d439f403b803e 0x1b3a023c3390662 0xe9c42085150d26 0x4171831f0d86)) (q (w 0x1ef439f40bb801e 0x160407e40eb8d86 0x3dc31e41038bd2 0x11fc075848b0dea) (w 0x12fc00080470176 0x167400786110c6e 0x188431a800500f2 0x2c205dc03b003e))) (q (q (w 0x2c600082e3063e 0x21a429587c70c79 0x3ae30886370002 0x1274084c68f0c79) (w 0xe9c24182d30d86 0x92c07585170376 0xa4c05b80b10646 0x2ec1d8855f08a6)) (q (w 0x184431b84bf0002 0x1403c859d001e 0x2ee00f86210c6a 0x44e20e84330c71) (w 0x6d423c84d90c7a 0x18fc31b87f30056 0x1b0c420803b008e 0x405d84bf0b4a)))))) (q (q (q (q (q (w 0x16743088635001e 0x1400f862100f2 0x3c06280b08057 0x145401540c5863e) (w 0x169436180c50a46 0x430880bb097e 0x1403c859d001e 0xae00f86210c6a)) (q (w 0x93c29580970205 0x1e3c191873f02ea 0x1694361802b0912 0x184425f8001008e) (w 0x1403c859d001e 0x7c310803b0c6a 0x25c060402b8176 0xc3436183af0077))) (q (q (w 0x3ac28b81bb0906 0x2c4191824b049e 0x157c2298293016e 0x405d802b0762) (w 0x16740078611097e 0x1dc31a800500f2 0x312015c01f0c42 0x3c00082e30d86)) (q (w 0xc6c34e8736808f 0x5d408140b1801e 0xebc127803a8177 0x12fc00080b10646) (w 0x11c288800f00ee 0x1e42ce86350a36 0x1eea01dc611000a 0x31608480b1893a)))) (q (q (q (w 0xec16982d70d86 0x167400786350056 0x403c86370c22 0xae00f8621000a) (w 0xce4245867b0c79 0xbb437b8483065a 0xee25f80010322 0x156196833900a9)) (q (w 0x7c31086370002 0x14a435e83a681d7 0x2ec3b441218002 0x14291845b03fe) (w 0x14c04540bb897e 0x25c05d82cd076e 0x16741718249050e 0x48400286370076))) (q (q (w 0x4341863501d6 0x188425f802b0db6 0x1ac05a408b803e 0xad405f844b029e) (w 0x2d6000839d0206 0x2d41d483870205 0x7fc0ba8189006e 0x21ec07f87a5059a)) (q (w 0x48404585170a2a 0xb8c124828701d6 0x12fc00086830db6 0x18dc01d859d0c6a) (w 0x1400f86210056 0x15602a8326806f 0x12fc0008841006e 0xac31b803b0b3a))))) (q (q (q (q (w 0xde002801f0c42 0xb5436182e30b41 0x68c28b87c08117 0xb8c23e83130492) (w 0x12fc36d80050002 0xb341c5805300aa 0x114c149822b0592 0xec2ce80370abe)) (q (w 0x22c31b8683000a 0x188401586db0c6a 0xde00084bf003e 0x121419c83310d29) (w 0x64417686f703b2 0x21e201dc4bf0002 0x11ec12481a3050e 0x146c25f86db05c6))) (q (q (w 0xec2ce80550a3a 0x147426f84e70abe 0x18dc31a808b006e 0xac34186db000a) (w 0x12fc00f86210002 0x18b200fc01f0c22 0x18c4015c6290fce 0x17c031836706e6)) (q (w 0xd143a6807f0c5e 0x50c31385fb065a 0xde31080010c1e 0x18c1b3837301e1) (w 0x188400086ad00be 0xdc08b80050c56 0xdcc3188375003e 0x1ab402f806306ce)))) (q (q (q (w 0xde3108001000a 0x12e431787ed0c59 0xdb41b98631006e 0x402f806306ce) (w 0x143568621003e 0x2e41b340378c56 0x1da421a820900ca 0x188400080050b72)) (q (w 0xa4307807b0c56 0x7e41bd818e8053 0x50c2fd80a3031a 0x148431080010c1e) (w 0xa400f80330972 0xee00286ad006e 0x1fb202ac3b30e59 0x1cbc43f806386da))) (q (q (w 0xec318862d0766 0xdc01484b90c5e 0x18a4310801f0c56 0x21fa014c0050d5a) (w 0xa4147877f04c6 0x7c39380050d5a 0x1632014c60f0c42 0x98c29486eb020e)) (q (w 0x1884000860f0286 0x2942f540378016 0xa44019803b8016 0x7c31080290c1e) (w 0x1ee3f984948053 0x40fe81f50d1d 0x1fe002854d0a8a 0x22e00083730a52))))))))) (q (q (q (q (q (q (q (q (w 0xce412386c30f79 0x131400285970116 0xdcc36686c90052 0x1682045c0010a52) (w 0xbac43f811f0506 0xdcc366808b00f2 0x14a401484c5000a 0xa342d0408b8002)) (q (w 0x16d205ac6830026 0x18dc00f863d0382 0x1a0c35e80b50486 0x4c262861100f2) (w 0xa400085290c6a 0x1af405a82d50f7a 0x167400980790d06 0x404586110c6a))) (q (q (w 0x22e01484c5000a 0x1b0c1d385150591 0xd8c1708317063e 0x15205cc0010d92) (w 0x141e180b904fe 0x190410f85388177 0x22427c836d0176 0x542d68433091a)) (q (w 0x1d5c1b14089800a 0x1ef436182e10177 0x3ae00083390d92 0x1a0c15080770181) (w 0xdbc1ba8821046e 0x1534295833901d6 0x15141e185970112 0x7c00280010a96)))) (q (q (q (w 0x2260458029098a 0x194c32b87e70ca9 0xa0c0bf80b481e3 0x21fc1b881e881ff) (w 0x47c196833901fe 0x4c03c82eb03ba 0x7c00280010112 0x2260458029098a)) (q (w 0x18fc07fc03f0c6d 0x40e044808b0c72 0x18f429583391041 0x1a0c05a82430206) (w 0x184431a859d00f2 0x14000808b0112 0x22601484c5003e 0x8e43648373089d))) (q (q (w 0x10bc21280cd0292 0x42cb8453051e 0x47c0e185be8117 0x22c03c82eb0dba) (w 0x7c39380050002 0x40e0448029098a 0x10dc3ce82230779 0xc9a083c453098a)) (q (w 0x4dc0b08207041e 0x41c28b81590b76 0xacc3de863d07ee 0xb34212811b009e) (w 0x2d416a828503c2 0x18d42ce845300f2 0x22408186370c22 0x7c39380050002))))) (q (q (q (q (w 0x1ea044c029098a 0x29401e86c30b56 0x1bac05c836905c2 0x3c26280050522) (w 0x14a41b986cd0016 0x208c37441038002 0xdcc36683170e6e 0x4a2083c0010a52)) (q (w 0x16d422680e1029e 0xdcc294879505c2 0x90c30241178002 0x41c094c3a7022e) (w 0x41e00083730a52 0x3404f821901f1 0x1acc25780c100d6 0x27c060406b8016))) (q (q (w 0x16bc145836901f3 0x1ef41d5806b04ee 0x1dc083815f048e 0xdcc366800f098a) (w 0x22408180010a52 0xeb2083c01f0052 0x429483730182 0xac41b4833b013e)) (q (w 0x45c2da828b0f82 0x42948373001e 0x14083811f05c2 0x7c0448103098a) (w 0x86c19441318052 0x41c098815f0f7a 0x1400083730206 0x22401484c5003e)))) (q (q (q (w 0x84437c85c0820f 0x194432b85ed0b0a 0xda404880b9063e 0x194435a86568173) (w 0xb4c09bc6c30263 0x3c00085230f4a 0x1b0c0718172827b 0x1a8c28a887b02d2)) (q (w 0x2e409e807b04c2 0x29401e809f0086 0x4375836905c2 0xa4262801f000a) (w 0xa44083800b001e 0x24c05e407b8112 0xeba05cc5f50b16 0x1b0c39b813d8182))) (q (q (w 0x1dc044800f0002 0x1fb432a41498052 0x54e32986510cae 0x5261b6801f0292) (w 0xce41bf80c10541 0x41c00784c50292 0xdd41b783710112 0xa403b800100f6)) (q (w 0xb2418f836a8293 0x52428a83990f4a 0x22414880290002 0x1fbc27b414980f6) (w 0xdfa0acc6570866 0x19440ac852b0672 0xdbc0a486830492 0x403d836d06e2)))))) (q (q (q (q (q (w 0x3c01484c5003e 0xd8a03dc1070112 0xc5c39b81498516 0x18620b4c00f0002) (w 0xb843dc416b8e26 0x18740d4816f9042 0x41d382d302d6 0x5ce30f86170c2a)) (q (w 0xfdc0bac48d0999 0x5a40b9852b0c3a 0x3c01484c50002 0x41c30f86150112) (w 0x1ec30b801f0c36 0x18742468500830f 0x2ba0c4c0010672 0xca40b9824b0a56))) (q (q (w 0x61c08f82dd0312 0xa426280050002 0x41c30f8089001e 0x186400f861b0766) (w 0xd3a057c07b0c2e 0xdc439b8433044a 0x18540008089001e 0x2bc1b687ed0c3a)) (q (w 0x187c30c801f0c36 0x1ec01484c5020e 0xdb43f6861d0a56 0x187c30c861b015e) (w 0x7c000810700f6 0x210416a85be80f7 0x7c39380010206 0x40e06083aa815f)))) (q (q (q (w 0x1104130873700ee 0x1cac40488150a46 0xd8c1b4809f0086 0x429483730dce) (w 0x131400f8727000a 0x2bc30a8295001e 0x41e014808900f6 0x98403b81690205)) (q (w 0x1cac40a85230a2a 0xd8c1b4809f0086 0x1c9c00280010dce 0x7c30a8295098a) (w 0xa4044807b015e 0xdd41b680308207 0x115429181390002 0x1c9c14a81030f8a))) (q (q (w 0x7c30d861d091a 0x1ec05781070c3e 0x4f2018c0290112 0x125403b80310352) (w 0x148c28a84550272 0xdd43e287370492 0x41c081837106de 0x1ec14a80af0c2a)) (q (w 0x7c39380050002 0x2c0078029098a 0x9ac31b400b8112 0x9b4005863d0063) (w 0x18f400085290c6e 0xcdc41e407b8016 0x3c35e807a815f 0x184405786350112))))) (q (q (q (q (w 0x7c01484c50016 0x1ebc1d3407b8002 0x18f420e86368207 0x18e403d863f0866) (w 0x1b0c090407b8016 0x1372083c001048e 0x118429283f5036e 0xc9c19182d3057a)) (q (w 0x10cc18683050f7a 0x1eec083863f1042 0x18e403d852b0672 0x2bc31a8089001e) (w 0x401484c50c22 0x42203dc01f0016 0x160c39b844f048e 0x109416982d50d86))) (q (q (w 0xa4c42087330e56 0x184431a807b08a6 0x224007800b0c6e 0x1c9c0008029098a) (w 0xcb43f3400b803e 0x2c27880328053 0x22612587c680f7 0xb22084c7e70ca5)) (q (w 0x1bfa08fc22d045e 0xd9401e854d00ca 0x2dc164824b0626 0x1cdc1d98283059a) (w 0x198c30586670d86 0x1464002826b0caa 0xcc4276851d0a36 0x3c436f41218002)))) (q (q (q (w 0xd641c982c9045a 0xcb4271851b0242 0x492078c001066e 0x215401e86d90136) (w 0xb3416480b70626 0x1400087370506 0x13c428e851b0a32 0x138c00f864f09da)) (q (w 0x1b7c361851b023e 0x3c432e864f0186 0x140008331066e 0x26e03d800b003e) (w 0x3e4005851100fd 0xc8c03b82b706ca 0x77428c82e1064e 0x14441d583a700f6))) (q (q (w 0x1b0c04d80010016 0x14441d382d30262 0x13b4271809b0002 0x8b4191407f8016) (w 0x54c12440b78462 0xdbc1aa8323049e 0x13b4000836d06e2 0x3c628c80b709c6)) (q (w 0x3e633586b50cc5 0x2dc00f80f100fd 0x2c28c807b0136 0xd9404f812480ff) (w 0x41d386c305c2 0x146405b84f10a22 0xa4427184ed0c9e 0xdb401481028137))))))) (q (q (q (q (q (q (w 0x18741fb87ed0866 0x185c30c861b0c3e 0x144400f800100fe 0x1fe00584e309da) (w 0x27c00a86b50b59 0x1dc15b83650182 0x1b0c17083270646 0x20d405b82a105a6)) (q (w 0x1ec19c87bd03ba 0x146428880050002 0x1fc00584e309da 0x1d340b381a680f7) (w 0x42fd86270d86 0xc8c41a850e81e3 0xd541ac80f10672 0x403d837106de))) (q (q (w 0x1464288801f000a 0x1fc00584e30a36 0x138c288816e80f7 0x190a078c519016e) (w 0x6a40d383a706aa 0x57c05b80f1047e 0x1fc03d860f0c2a 0x144400f800109c6)) (q (w 0x167203dc00b0a32 0x18da03fc00f0026 0x428883a70ebe 0xc603d800b0062) (w 0xe2a078c43108c1 0x10d43e0820702c2 0x1e5c166824900f2 0x144400086d10606)))) (q (q (q (w 0x13bc28e851b0a32 0xe2c21884f68207 0x1e42ce822b0526 0xa42468103064e) (w 0x18fc1b687ed0c72 0x1403f80310d7a 0x18d431d8001015e 0x1ec31086370c22)) (q (w 0x7c00585190a36 0x1ec31b83f70256 0x4cc44c838a8063 0x13cc0aa81cd001a) (w 0xb4c254851d0a36 0xc343de8323056e 0xc1419380790b3a 0x144403f81071042))) (q (q (w 0x7c30880af0f76 0xc431e83390c6a 0x188400585190002 0x122081c00500f6) (w 0x304097804b013a 0x11841fa84af001a 0x40c28186390866 0x1dc15b82bf0b3a)) (q (w 0xc9c19182d300f2 0xc1425487bd0bee 0x41c31f8821061a 0xc431e83390f76) (w 0x184431a80af00fe 0x146428e807b0c42 0x14000800b0a22 0x1d24140400b803e))))) (q (q (q (q (w 0x14a437480e1029e 0x113200fc37309c6 0x14a4374801f105a 0x138c000814306e6) (w 0xc60d482d8803f 0x11e19180470b39 0x12614580a506d1 0x187a025c2030bc9)) (q (w 0x27630d807b8e9e 0x188430782750015 0xa443d283688207 0x49613a86208243) (w 0x2172081c01d0205 0x8bc05441118222 0x227c06883fa8153 0x1ec2095c25710b2))) (q (q (w 0x19fc1e080d1021e 0xce419b87370dfa 0xb3c11780410256 0x115c27f86b904ae) (w 0x130c1e980050002 0x5ea020c1030016 0x28c03281d90396 0xd8c022859700f2)) (q (w 0x1400082e906ce 0x146c02081030016 0x1a442f240a38a46 0x1bea028c0510c32) (w 0x126024859705d6 0x165c0d280fb0019 0x21fc18b82e9040e 0xa041568823088e)))) (q (q (q (w 0x116429184c30a0e 0xe9c39b80490016 0x185400086c90a2a 0x1408180410a36) (w 0xba442280a2801b 0x123424b861b0036 0x100c200800d0c3e 0x133c268806d0916)) (q (w 0x6b400083a7065a 0x187408183d3000a 0x11642db85150a36 0x10400584510c32) (w 0xcfc3f6861a801b 0xe5c05b824904a6 0x1854081800b0986 0xdbc1b8836d0c32))) (q (q (w 0x10400083730c3e 0x3c00985968037 0xc4c1e0867e801f 0x122c267406d85d2) (w 0x16d407dc7a10147 0x1cfa087c4e31046 0xd8c13f809d0f5a 0x43c30f800b0986)) (q (w 0x1854002800f0e6e 0xe9c30e832d0662 0x4be02081030002 0x4bc274874f0c35) (w 0x1864036810f0c3e 0x3430e800b0986 0x1cdc19b8331065a 0xe9c30a8005001e)))))) (q (q (q (q (q (w 0x43e02081030002 0x1b74174883b0139 0xcc419b8737021e 0x40c00083a7065a) (w 0x104007861d0c2a 0x524326410f800a 0x130c11283e8825f 0x12402841318016)) (q (w 0x4c4129824900a3 0xb841e080250b6e 0x7742cb812f05d2 0x1854081800b0746) (w 0x14440068005001e 0x14a430f86190866 0x960208001021e 0x1e420f83e70139))) (q (q (w 0xcdc036812f0b2e 0x130c01283a9065a 0x187430a81030016 0x144400680050082) (w 0x96000810f0a52 0x1e61d8848d08d5 0xb74174872b0c36 0x165c14a836306d2)) (q (w 0x40c00283a303ba 0x104294861f0a22 0xba404e41318002 0xea419687370dba) (w 0x43c29480250262 0x18540818001001a 0x14020800f0c3a 0x114400d83ae801b)))) (q (q (q (w 0xdc439b800b0a2a 0x40818005001e 0x186200dc0410c2a 0x9630d861d0fda) (w 0x1f1404ec3b108d5 0x123400d8025021f 0x186c16e835506a6 0x924129833f0646)) (q (w 0xdc41b7861f0e6e 0x3c006836d06e6 0x1400086150c3a 0x104081800b0986) (w 0x101419f834e801b 0xdc41b7824904a6 0xdfc3de80b706e6 0x4006852b0672))) (q (q (w 0x1844081800b0986 0xa541b1400d8082 0x13b412f401b8c9a 0x1862012c611001a) (w 0x149422880418d6a 0x2c2618001074a 0x9430f800d05a6 0x16dc02887368207)) (q (w 0x149435583ab08a2 0x183c00584c30002 0x1400786110c2a 0x106169804080a3) (w 0x2743954131801a 0xa541b1836905ba 0x77424685970262 0x1454295839f0c3a))))) (q (q (q (q (w 0x187c012810300a2 0x183c00680050002 0x1aa012c61b0c22 0xfd4218802d02f2) (w 0x32c169846708ca 0x7742cb812f05c2 0x185426181230742 0x42948005001a)) (q (w 0x183c308802509c6 0xac4374402d8016 0xeac028c3390e6e 0x138c294802d00d7) (w 0x183c0068001004a 0x1400786110c2a 0xda4021842a804b 0x119430c8431052a))) (q (q (w 0xe840ee85970d6a 0x3416980050002 0x148c28e86110c1e 0xce43a7861c805b) (w 0x401683ab065a 0x9428b861b0c1e 0x32e1998618805b 0x3043e0807701d9)) (q (w 0xda4021809f1012 0x7742cb80cb052a 0x2c26180010742 0x14308860f001a) (w 0x87c2f285170a3a 0x1ac01282230b6e 0x147428b802d0c3e 0x183c0068001004a)))) (q (q (q (w 0x96002800f0c2a 0xaa42cb873703b9 0xba41b38363008a 0x34000802509d2) (w 0x3c30886150c1e 0x173c2924025800a 0x1fb430c8451052e 0xc8c30d861d06aa)) (q (w 0x94c42481a904ee 0xdc41b7861f0492 0xdb41c9839906e6 0x1854308800f004a) (w 0x130c00280010c1e 0x1b0a012c00d0016 0xce435880b705c2 0x427683c10192))) (q (q (w 0xf4c26184ff001a 0x1362016c0250016 0x115c26180c901ce 0xdf426a406b8d62) (w 0x11ac246863d00ef 0xca416e806b0762 0x18fc39b86b1023a 0x95c016807f0c76)) (q (w 0x130c1e9800509fe 0x9416a800b05a6 0x27e2888001001a 0x13b431586ef0019) (w 0x27e04f86210c62 0x1b0c39b82e10d61 0x400682d50d92 0x2c1e984c309fe)))))))) (q (q (q (q (w 0x32403c863c8197 0x1ac416e863b0a56 0x13fc002807f0e6e 0x3416a83d30986) (w 0x1e600580250002 0xf04073c37d052d 0x1e4292806b037e 0x18fc39b811d0652)) (q (w 0x13fc12b80cb00fe 0xb4c26183d3000a 0x9416a800b08ae 0x1e604f8001001a) (w 0x1e43108275003a 0x79203cc0250016 0x216435880b706ee 0x2c26183d309fe))) (q (q (w 0x27e00680010726 0x18842fd862706ed 0x940068001013e 0x9401680ca813f) (w 0x2264283402d813e 0x1ac1e084e10197 0x1fc39b8329023a 0x1427f8257005a)) (q (w 0xb4c00584c307a6 0x14a4006802505aa 0x494000809f00f2 0x2c04f80790a52) (w 0xcfa016c001004a 0xb400080d30672 0x95c1e984c309fe 0x1ac2035c0250016)))) (q (q (w 0x1fc361873705c6 0xf4c00284ff00d6 0x9416a800b0986 0x2e0168001001a) (w 0x8a4035c3b10829 0x1ab4318827f0866 0x1bac1b1862b0336 0x1b0c1bb82e70e16)) (w 0x18842fd862709d2 0x9416a802d0016 0x1600680050002 0xb8ba2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,224),(2,183),(3,1026919682631073927),(5,1687606),(7,13826023558),(8,623996742129907824115299188857),(10,1053922586415644778),(11,873796744135131270),(12,14362820790),(13,75565981279710536562999435),(14,2105558),(15,76473708765677376149045455),(20,977349846737248359),(21,8929260077245851967576),(24,633901471628336989656982339788),(25,1753274),(26,9298248970029465772060),(27,9335178534260487929995),(28,66498447197157976790245524),(29,75566792936451978537951371),(31,68727597785191),(32,128656887890045),(35,2743322453429071602393406603116387671781556358),(36,619036518643411233522295726214),(37,113262180933693),(38,117659959230487),(40,348491185633609317359981654726537731776706),(42,563013182521401418),(43,38884584343482236270221539844836933766),(44,385062),(45,8781505964731517968526),(46,134700644655253),(49,995364245246730347),(53,124801818386506),(54,337600986574234253350121305957592513274056),(57,7932973744041330139274),(59,9445854497302812229712),(61,1135020363916140632),(63,14631329926),(68,109409527980130),(69,75566534713562889016393862),(74,16442663016),(75,633894217187840459662752759965),(76,1026919682631098536),(77,341683710200993679676211796582410683883622),(78,124802355322962),(80,986391133537132696),(81,16442663000),(84,75264044999738604926918859),(87,74357867143861147023302857),(88,616567590294190183953049755848),(89,9150620988537844391975),(90,609135416402128350015655166099),(91,135254427492547),(92,9297996768450533572622),(93,5071211533911246738686683689656527),(97,126456924520550),(98,40379965890744327558886182737549254736),(99,15772336331),(100,9150675058678522634447),(101,9445872513900345000016),(102,873792345753075846),(103,873796743799586950),(104,124804368777350),(106,873791246241448070),(107,873793445264703622),(108,873797843311214726),(115,9076856557184413384784),(117,619045284351786174056805097679),(119,544992186337779753),(120,15905652816),(122,9187586552971335131165),(123,8121122919),(124,1135043461243666512),(125,77380587602342030802362456),(126,1134992871964164122),(127,1035947769452241003),(130,609138438938087850119729102982),(131,5132066198220861172148631166845122),(132,8929255524717688578136),(133,1035927981128999046),(134,135797739970659),(135,5111786262079620869163812379320402),(136,74962477686174994006745286),(137,1053962167961722983),(138,4827778043757888041548151833018510),(139,42041906583190285529886819535013118146),(140,74357350608003835385528455),(142,74055635715979087561023695),(143,130855844044995),(144,75566645367005737670795403),(147,1094498968963571890),(148,23386847581885638712816705479541351469153290666178),(149,609136322764451667660093079686),(154,619028659481759488027248484486),(155,623992510262268825559037919312),(157,896282854018605159),(159,76473782476093025130848359),(160,589331096188585190322248999078),(161,75566792963476325886714061),(162,589330187870888980417432633482),(163,75566497752504807019888787),(165,1013431426891825180),(168,633901471406881470336348717212),(169,9298276038913814208604),(171,8929278042715825545325),(172,9298276038913477664860),(174,76171477310779766973866072),(181,8634004036746906230864),(184,522480784196984887),(186,68727597850728),(187,8781582535268817150059),(190,2535600817311067879815307969495074),(191,9298276038913545773144),(193,1139547611231617208),(194,9445827471305323765950),(197,1058469622188712090),(201,1013422079767593006),(202,837769598330101906),(203,1089971177462849682),(205,9335147004664445837516),(206,64987437582170569999507595),(211,5192920855579336619282645187756244),(212,77380550735880980182737097),(213,1058466322848465038),(224,15905792103),(227,4949489843422082541634181110653083),(235,76171477310779763282608174),(239,75565981279706128650223658),(243,5050929128539056820363020627263613),(244,623996742129907844459150278850),(256,76171108344370895697600659),(258,9076838535089926774950),(261,8670996651920655466631),(270,9482639867718797721756),(274,1908844),(277,1071971074416402571),(282,14794739153262386675778),(285,9298285049412409254083),(294,633901773749093410625889607867),(298,138552290402384),(303,138554170286286),(309,14563614823),(316,1058448728514674830),(331,9076856557736384053414),(333,1053962173263995018),(334,517972787932577842),(335,601707776166434084964129169602),(337,2787932111932450930433155914165987760290676924),(352,1040445877024571527),(355,68726658236496),(376,1135028616763613340),(377,1089988771796639890),(387,385066),(409,7181131823),(414,9445854480258100175032),(415,1094495120471548102),(418,8412728726838417309849),(419,74356907868128917591359634),(429,3154329622),(443,68917073748282960456048834),(446,1908816),(447,1153058410315161816),(449,9224480055968940105941),(453,8781713157805858963626),(479,16577749207),(480,16242262243),(493,468430990793433135),(494,4243233078742872416303),(508,16712130787),(509,1040455773166624934),(518,136355080093864),(549,138554371817644),(595,1139547609687875765),(597,5111781311527836122423186156847252),(602,9187550532427432255689),(629,569514986993022482873876332678),(640,522480785875066962),(642,990912328639144093),(644,9335151509363182117055),(674,1035908187906162790),(677,1089951383434608754),(678,1116972981198831736),(680,1153056759906500728),(684,5071082779078704499753216306626618),(691,16040878255),(692,116009685147786),(693,1058466873409683663),(695,1094502817254269129),(696,1108013615867830422),(710,77380587633871627180802252),(712,819735405792378934),(713,68726658138172),(714,77380034118939082298540192),(715,113259496685702),(718,119856566452358),(720,609135416402128351665124376726),(722,9224480055968940138709),(723,9224480055968940073138),(726,1134987379708313724),(727,5132068675007781681574941344465090),(730,633901773896694388662761914580),(735,9298217483321558556876),(763,77380439960826649750552736),(772,70730683825120790760251596),(793,14295900366),(801,609136927743874817037296058562),(806,75566497793053148128592076),(822,6980165699),(823,6980165667),(824,619027450519005852854880780431),(827,95668988403846),(831,614092617205145552003373007046),(832,74357719529374510963351687),(833,9076811512392650924182),(834,589328375478400849638631948430),(839,8121016400),(845,1108003719860527254),(847,8121016408),(850,5192915897471544062447305712992410),(854,117657543196806),(856,1040450275608510671),(858,8389484624),(859,76472970819351584162988192),(860,1040449725382910154),(861,1062978718233223343),(862,9335079445721964413122),(863,1026942225639629000),(865,8412728724089973891266),(867,64080595611984007657504902),(868,137453719216323),(870,1153060609606852828),(872,1026942225236975816),(877,135254360219798),(878,1058469622188753101),(882,8781587041620982087847),(883,1058466873409495179),(884,633901773896694388662761914585),(885,9224362949183415115915),(886,138548934582331),(887,14026776683),(888,1126035163082170578),(893,990912328639144083),(898,74357350617011035043365014),(900,4243233054552609906714),(901,8670983144970466771151),(903,16576823398),(904,66527702081616),(905,563016481056284752),(906,10133889062),(907,9224362949183414657171),(909,15637356660),(912,563016481592983602),(913,74659803275195596707840138),(915,16242229475),(916,116006262300770),(918,68726658187338),(919,111608819703906),(922,8966090515553747280019),(923,8412728726839155589314),(924,56628540203030),(927,623997346814250652546679603410),(929,68916704763853643288092819),(930,9298253517067185127626),(931,574474002033400409435051335854),(934,9187505493132019597506),(935,68727597850712),(936,3691397145),(937,63225878470681),(938,633901773749075396777202901147),(941,633900564823282800447794643144),(942,66196621566114293829787783),(944,76171551079744411881054410),(945,8781713157805590528187),(949,68727262240860),(950,468430992672481327),(951,544992186337779759),(954,9224362949183415132365),(957,8929260055251189686294),(959,76171255918323485374070991),(961,94015425626186),(962,1058466322915647686),(964,9445854497302812229801),(965,100067235512335),(968,8966104026902922125513),(970,619040749920691389469426286786),(976,9445872510601743139036),(981,68727262117917),(982,124802959237194),(985,1108004270019068039),(986,1071971074416656519),(989,75264635318071910108684488),(990,1121520017039089872),(992,1153051811836002509),(994,76171551079744411881152714),(995,66527366496326),(1005,1117025763930816617),(1006,1135040161366614133),(1007,124801549918278),(1011,563016481593155672),(1014,563016481593188444),(1015,1135043461781430389),(1016,9076870067985174831270),(1018,1040450275608019079),(1021,1094495120471548039),(1027,9445859002551103185086),(1028,9224462037722743783594),(1032,9445854497300463296696),(1037,1135041812513849533),(1040,42540407648905925585154422178844410056),(1041,1126030213669077197),(1045,4990062088758242945810153457967302),(1046,619043168325737449487230222543),(1051,1053941280395296874),(1052,1103511116020621519),(1053,5132063721132041249219137427275970),(1054,74357867112334850120081609),(1060,1094495120404390089),(1062,71939093122388358162145482),(1064,71939720325199862192267465),(1067,63225878470678),(1068,1040450275608486035),(1071,1157543865919889555),(1072,9445858999252299669694),(1075,75264044999737504878420162),(1076,9445840984854058623166),(1087,1126020867820175507),(1103,74356907868122321327022218)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s878853 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x3630e832d0e9d 0x183c00087bd074e 0x2400740258c3e 0x13b412f8024801f) (w 0x9630d851109c6 0x1ea016c32d099d 0x2a03cc61d065a 0x2842f2409f8e12)) (q (w 0x24422c85b7013e 0xab4411836900da 0x186c30c80790b6a 0xcdc19883ad004a) (w 0xcec30a800f0e6e 0x183c00087bd074e 0x1b441d807a80db 0xcdc198832d0c36))) (q (q (w 0x18741d38615001e 0x1b630780010f7a 0x1ef430e826b074d 0x1b430b860f0002) (w 0x1ecc024879480db 0x19fa03cc00f0c1e 0x183c11e804904ba 0x4d4082409f8c2a)) (q (w 0xca444f8027014a 0x27c12482530fe2 0x80c2f2807905c2 0x1400684f903f6) (w 0x1874246800f0c2a 0x10cc30780010f7a 0x3dc30b400d8c32 0x941e0800d00f3)))) (q (q (q (w 0x14a430f848d0a2a 0x1ef430e806d0c36 0x1c82006c60f0002 0x215c037832705ba) (w 0x27e2468181005a 0x165a016c02d0c39 0x29630787b30df6 0x974013809d07e5)) (q (w 0xb7417585970fea 0x43de802d014a 0x179403c86e70c1e 0x187c246800d013e) (w 0x187403685150a52 0x186c30780010f7a 0x1ba403d400d8016 0xce439b861d0562))) (q (q (w 0x18543078001065a 0xb6012800f0c36 0x45a036c7750f29 0x1ee00085b50f82) (w 0x1f04284848b08dd 0x429284b50492 0x185a04fc4590302 0xccc2db809f053a)) (q (w 0xb4020861f00f6 0x1864005861b0302 0x1b417082dd0782 0x34007860f004a) (w 0x104006409f8c2a 0x1f043aa83688083 0x425a82490552 0xda43ae87f4814b))))) (q (q (q (q (w 0xeac30782a90092 0x1d1c40840d38002 0x34c124825304ee 0x185430780a508b2) (w 0xbc04740a5801e 0x304003807503a2 0xda410a821300ba 0xaa402482a30f76)) (q (w 0x3402883ab047a 0x183c30a800f004a 0x1402003c4a70002 0x92413b84d50916) (w 0x1ec0528617000e 0x1794020861f00a2 0xf0430c861b013e 0x9403682e105ba))) (q (q (w 0x3c00686150c1e 0x14a412a40078002 0xb4c0008619000e 0xb40064007801a) (w 0x6c02f8596805b 0x1ecc19386dd06ce 0x202200dc60f0002 0xaa43e081df0236)) (q (w 0x604390402f8002 0x46c18385b68083 0xaa43e088090d76 0xa5c03c40498002) (w 0x46413b826f0ad2 0x1b9c2cb80490492 0x187424680410bca 0xbac16e800b0c36)))) (q (q (q (w 0x1c016801b05c2 0x3430a860f004a 0x1bc42b4049801e 0x7bc3fa85e500bb) (w 0x20244038043019a 0xaa43e0818b1042 0xb8402480310352 0x4016801b05d6)) (q (w 0x2c30d86150c1e 0x1c0068025001e 0x2743b1402d89ea 0xc630d82a90562) (w 0x15a414b868f0c2d 0x92408c827704de 0x179437385970062 0xb7417582e10082))) (q (q (w 0xe7c30e801b091a 0x401685150a56 0x2c30d86150c1e 0x341698025001e) (w 0x17434d402d800e 0x4294802e8063 0xbc0188248805f 0xb84005861b0302)) (q (w 0x187c29480510036 0x1854007800d005a 0x183c01280070002 0x16dc39c8616805f) (w 0x15a40108279052e 0x46413b826f00de 0x1b9c12685970492 0xbac170802f0bca)))))) (q (q (q (q (q (w 0x187c29480510036 0x40068007005a 0x3c00586150c1e 0xa41d34007804a) (w 0x1874289861b0002 0x1c2608617096e 0xb4c0b5400d8c1e 0x185c25b861d001a)) (q (w 0x3630780070982 0x1cdc37483151045 0x4a425b85130002 0x1854000800d0c3e) (w 0x12dc2898025001e 0x1b72006c60f000e 0x1e2014c737062a 0x18cc2da402d891a))) (q (q (w 0xe9c16984610862 0x187c30b83f70002 0x18540078029005a 0x130425b861d0002) (w 0x1c30d80250a26 0x1cda003c00d0c1e 0x15ca006c22f0506 0x1c405e40258ea2)) (q (w 0x10c410184f88053 0xad405580c0805f 0xb241b2822d0e6e 0xcec28883ad001a) (w 0x193a018c51b0002 0x123401780310212 0xf0400380c9065a 0xbe000833909da)))) (q (q (q (w 0xf7408581410b91 0x112c12580db029a 0x3401887b50592 0x177c32a865d0cc6) (w 0x147428d8005005e 0x1c06484f109c6 0x419c84ed0782 0x1f6c2688666805f)) (q (w 0xc60008339065a 0xbc2f787e70be5 0x324018832d09e2 0xce427683c1000e) (w 0x1d4c2bc402f8002 0xc401785f50bc2 0xcec27884e3000a 0x13b41e080070192))) (q (q (w 0x2132017c0010672 0x146c003802f06ba 0xbe27880050032 0x1684004801300f9) (w 0x416a80050d86 0x5fc00086c30462 0xce419d83310192 0x64000832d0782)) (q (w 0x14640038005005e 0xbe27684f109c6 0x3f40c0878b0179 0x1a3c04d4031800a) (w 0x17c1a380bf014e 0xc9c19182b706ca 0x13c428c800505c2 0xeac00383a705a6))))) (q (q (q (q (w 0x4dc0008511005e 0x14441d382d309c6 0xf040648519016e 0x4003802f09da) (w 0xb4c27684e301f2 0xbc0008511074e 0x198435a86688087 0x5dc2f840318062)) (q (w 0xd1c05f80310bea 0xd94048805f00ae 0xc8c03782bf056e 0xb843d986b1064e) (w 0x2dc021837f0d86 0x147428d8519000a 0xb4c27684f109c6 0xbc1d58007074e))) (q (q (w 0x13c400c80010a22 0xa0c0f44019800a 0x1ce2017c3c10192 0x17bc2b6803180e2) (w 0x1762021c0050b9a 0x15ca024c5db007e 0x1763f380578052 0x15c02e80310ae9)) (q (w 0xf0406480050092 0xa42bb4049809e 0x15e2014c0050bbe 0x1242f0865f0062) (w 0x116c02781d70052 0xc4c04882c90596 0x14017836306d2 0x32419d832d0d92)))) (q (q (q (w 0x6400087bd0782 0x6040124031800e 0x1409f85d90cb6 0x75405380ad0002) (w 0x10c2d840258032 0xf401480250142 0xb24165845b009e 0xd8c1b483130122)) (q (w 0x1b341d6800d10fe 0xf0406480310a52 0x64000833b0f7a 0xc4c2b54025800e) (w 0x9600380250f0a 0x15142a5813b0029 0x48443f82c90a9a 0xc9c02f83468053))) (q (q (w 0x52018c00506ce 0x16b42a2854b00aa 0x1c095803105d6 0x29a00ac0190d92) (w 0xf61b3832700be 0x16b42c880410a95 0x2fc01e82dd05d6 0x400c8005002a)) (q (w 0x1c5c05a404183aa 0x432a854d05d6 0x35c06c821c8087 0x5c02f807303e6) (w 0x41b38327007a 0xf628b85130d92 0xbac1af80cf0ab1 0x5402080bf007a))))))) (q (q (q (q (q (q (w 0xa413f82830086 0x14a428b83a90f7a 0x145409086810256 0x941d38513000e) (w 0x5600c86c90002 0x1c9c00a82010115 0x14a409086810256 0x941d385130a2a)) (q (w 0x6436480070002 0x9600285d2802b 0x96c011822507d9 0x10cc1e084570582) (w 0xcb4356802b0c56 0x50c364874d0c5e 0x400a86310c4e 0x1bec00c80070dd6))) (q (q (w 0x51a014c0150066 0xfb416785210ce2 0x19c03484570222 0xd44015827104f6) (w 0xcc014830105e6 0x1d343178345065a 0x6400381430d92 0xf0431886270002)) (q (w 0x20b40034029802a 0x7c014402b8032 0x189c364874d0056 0x400380150286) (w 0x741d3401f8032 0x560008015003e 0xf2c32a80c902b9 0x419683390e6e)))) (q (q (q (w 0x1434785d8803f 0x1ce43bd85ee8053 0x9c0a281930052 0x405380bf00fa) (w 0xa602f806f000a 0x17842ee80550bb1 0x1962015c0050bb6 0xb4c24680f70d6a)) (q (w 0x64c3c1816c8083 0x199432f83b30e72 0x416a82d70082 0x198416386688083) (w 0x9c01580410fb6 0x1484169800500fa 0x12ac363402b80de 0x10603a808301b2))) (q (q (w 0x19ac331810d0e59 0xc9402f80410056 0xaec15c82b70646 0x1bac1b3836304fe) (w 0x1b2416a801f05ae 0x541e080c90032 0x193a015c0070002 0x194c3f786510a02)) (q (w 0x10616e82e10d86 0x1b241e080c90056 0x1c00080150032 0xb841e586c28057) (w 0x10e16a856b0b7e 0xac25b837f01d5 0x10c16a801f0756 0x1c00c86c9002a))))) (q (q (q (q (w 0x10405d402b8002 0xac289852b0192 0x1b2400f80430782 0x1c00a82d50032) (w 0x1a3c2a2401f8002 0xa428280c100ea 0x1bac35883ab05a6 0xaec16a82d70e16)) (q (w 0x17c05d85210572 0x1441b182b7064a 0x1b3436182e106ce 0x400a801f0a52) (w 0xa600c86c9000e 0x64c39185050181 0x153403a802706b6 0xc94037805f0052))) (q (q (w 0x16bc04882bb056e 0x1bac1b383630176 0xeac36182e10e16 0x7c29486cd00a2) (w 0xb5416b80190d92 0x7e0008007002a 0x18ac31886ef0029 0xec3564029803e)) (q (w 0x1c3a015c25b056e 0x6ac01180e708d6 0xcc373802b01a2 0x31c43f801505a6) (w 0x15ac16e8019003e 0x1c9c1e983b1000e 0x18bc3ee80290efe 0x1da011c01f000e)))) (q (q (q (w 0xa43bf883907f2 0xb4c011852b10ce 0x6436486270d86 0x1c0008015003e) (w 0xa600f80328047 0x3a408080590b71 0x1ab423383f507da 0xd8c15b80290df6)) (q (w 0x7c01b83c105a6 0x115c00a80230032 0x1a3c3144029800e 0xb4c2c683050052) (w 0x18bc29486c305aa 0x643648023002a 0x1c000801f0c4e 0xa441c80ca8053))) (q (q (w 0x1b2431386c305a6 0x1c00a801f0032 0xa600080230a52 0x71c0f183f90a49) (w 0x114c28583690066 0xa42d784a5018e 0x189c36180230a52 0x5416b82d5003e)) (q (w 0x400380190d92 0x5600285d4800f 0x32400cc0f70c6d 0x18f424686110c42) (w 0x7e1e080070c76 0x8e21987110c6d 0xa611782850e6d 0xa4c01486810255)))))) (q (q (q (q (q (w 0x130406486b90466 0xae00c84530002 0x123431a86110c42 0x18fc00f863b0c7a) (w 0x82c03f4037800e 0x419880290e6e 0xee31a86110c42 0x32435883b10e51)) (q (w 0xec308863b0c42 0x7c16a8019000e 0x18f431d863f091a 0x1c3088001006e) (w 0x9c043807c803f 0x21641fd832909b2 0x18440028257023a 0x12dc00083390a56))) (q (q (w 0x4542dd40278c42 0x5431a80e901e6 0x17a201bc51d09e6 0x16ec01b85250442) (w 0x11b40c081b301e6 0xafc23083f509ba 0x1684191806f057a 0xecc24583050952)) (q (w 0x10cc01386370eb6 0x5431d86390782 0xb4c29581a90c7e 0x12dc05b86c305aa) (w 0x431a86210672 0x47403b40378c22 0x12dc00083390a56 0x52020c6110c42)))) (q (q (q (w 0x262021c6370e72 0x16ec275812d00b6 0x141be84dd0086 0x419c852b0c6a) (w 0x18442298621096e 0x10c28e87608087 0x1ecc03782bf056e 0xc1425485a10646)) (q (w 0x114c02087270eb6 0xb5405b86c3006e 0x12dc0d483ab05a6 0x7c29583390f7a) (w 0x18d430886210002 0xf04064401f800e 0x10e34f8636806f 0x18841d3832d006e))) (q (q (w 0x400f85290c22 0x1fa01bc0070c7a 0x1ef401b40498012 0xde00386210002) (w 0x224194806f0361 0x146427285e90302 0x188416a8737002a 0x184400086350092)) (q (w 0x15404a858c80ab 0xecc00f82d50a52 0x18dc1fb863b0c72 0x18f41e086210192) (w 0x1c3088001006e 0x12dc013810680ab 0xb5439b86b700aa 0x18841e0803705ae))))) (q (q (q (q (w 0x400f86350c22 0x20ea013c0070092 0x1ef41d38331066e 0x32a01bc0010a52) (w 0xdc02882d3023a 0x188401384e10a52 0x431a8049003e 0x141a02ac0070c22)) (q (w 0x15431b83f701e2 0x427085290c7a 0x18d4024803705a6 0x1c310801f004e) (w 0x15431b83f7012a 0x41a02ac0070c7a 0x14402a84b70082 0x138401b82d305ae))) (q (q (w 0x7c2948049004e 0x1c31086110c6a 0x1cbc1b140078002 0xec400384e905d2) (w 0x187c32682430e7e 0x13a417484bd0c32 0x2fc01e401f800e 0x1fec1d383a90062)) (q (w 0x1bc4000801f001a 0xd9c1b18045097a 0x7e00384e905d2 0x7c036800d0175) (w 0x12f417486f106c6 0x1c27486c90002 0x9e14187b4803f 0x81434281650dc9)))) (q (q (q (w 0x189c364835104e2 0x1c274860f08ae 0xc403583828063 0xd8c13f8283068a) (w 0x1c27486c90002 0xd1201bc6270c1e 0xbbc01886ad004e 0x484219803705ce)) (q (w 0x13a4364845710c2 0x18ac313860f000e 0x9e000801f0c62 0x9c018c69f0c51) (w 0x9e196801f0c5e 0x48443f87b50d59 0xde00384e90c1e 0x9e00f801d004d))) (q (q (w 0x1c01384bb0061 0x9e196801f0c5e 0x65407081a10071 0x149403281ed014e) (w 0xe600380050906 0xe425d87130c51 0x1a941b186eb0572 0xe84173830b0612)) (q (w 0xb4c16a86c3073e 0x13a43648001004e 0x18ac313860f000e 0x9e00f86310c5e) (w 0xec401981ed0b4d 0x18a2019c5250e5a 0xae401984bb0e22 0xb9c1b3836304fe)))))))) (q (q (q (q (q (q (q (w 0x1b241d382d30d86 0x18bc313800709d2 0x430780270866 0x7400f862b0c62) (w 0xcb4051401d803e 0x1b441183a70f42 0x14a4364861d0c9a 0x13a41748001003a)) (q (w 0x2ec1d3401f800e 0xba41b1801f001a 0x1c27486cd097a 0x36000801d0a52) (w 0x183c01b84570061 0xa0c051858c803f 0x183c00384e9003e 0x7429483a7065a))) (q (q (w 0x7e006862f0002 0x7c16a819b0d85 0x14a4366800d0c1e 0x13a43648001003a) (w 0x2ec036400d800e 0x417483390f7a 0x7625984e90d92 0x9402687390b71)) (q (w 0x115c22d8629000a 0xe9c054834d006e 0x1c00e86270c1e 0x7e000800d0a56) (w 0x120c0cf808d03a5 0x127426c87890622 0x7c361886705ce 0x7430786270bee)))) (q (q (q (w 0x4006852b0966 0x1c27486c9000a 0x1b7439b801a801b 0x12f417486f10ad6) (w 0x1c27486c90002 0xa7c01b401b801a 0x189c06384530ad6 0x1b24006801b0c1e)) (q (w 0x36003800109d2 0x95c088827f0f59 0x18fa00dc4bd0d72 0xab41d8872d01f6) (w 0x1ae412b811104fe 0x1c25e861108ae 0x18d40248737065a 0x431087bd0c7a))) (q (q (w 0xcb431c8043001a 0x188400087bd0c7a 0x6c021401d801a 0x7428a85290c7e) (w 0x18e40038611065a 0x188400087bd0c7a 0xa1c095401b801a 0x3fc00ec6b90c12)) (q (w 0x145429486810c7e 0x1ef431e801b074e 0x12f402486110002 0x3431c80070c42) (w 0x10cc388863c8037 0x1ac431f86370162 0x1b0c39b82e30336 0x6c16982d705aa))))) (q (q (q (q (w 0x18d430880010c72 0x1c00686210092 0x7e35c80428037 0x6c31e832d0052) (w 0x188430886350f7a 0x4aa012c00d0002 0x114c34086b90526 0x5c3ef8488804f)) (q (w 0xc9c1ed85bb00a6 0xfdc34084e7002a 0x12f401280270c6e 0x1ef431e8049000e) (w 0x92c16680010c42 0x184400d84530592 0x7041c54017801a 0x5c176859d0456))) (q (q (w 0x1ef431e84530d02 0x9401386370002 0x12400384bd0036 0x5e00686210c22) (w 0x108c1ed84eb0b75 0xc8c244824b058a 0xa4c2ce82ed10be 0x9c31b83f7002e)) (q (w 0x941d386810a2e 0x1400087bd0c7a 0x188425e8049002a 0x6c229800709ce) (w 0x18da00bc00d0c22 0xec17186b1018a 0xb4c16b82d50d86 0x18d4024801b002e)))) (q (q (q (w 0x1c00686210c22 0x186403180078002 0x18c30f400d8c3e 0x1864003800106e6) (w 0x6e1ba80c0802f 0x136404380070002 0x15c421984f70916 0x5c30e84b7034e)) (q (w 0x187c30d836d075e 0x1cdc1b782490c32 0xdcc1b8800f0c2a 0x187200bc0070002) (w 0x186400b852b0fda 0xdcc30f861b06da 0x43a00bc001000e 0x9619182dd06a6))) (q (q (w 0x41b9845104a6 0x92439b807909da 0x18541b78371001e 0xdcc30f848d002e) (w 0xa630d80070002 0x123401484c100f1 0x1c1b9861f0c36 0x1ce42db40298002)) (q (w 0xd4c03787c508aa 0x190c2b886170e4e 0x187425b81a7080a 0x1cdc1b9800b0052) (w 0xdbc1b8800f0492 0x13b430a8001000e 0x1cdc0124029802e 0x13b41b8800f0c2a)))))) (q (q (q (q (q (w 0x41b9861f091a 0x94c03c4025800e 0x14ac30e848d004a 0x5c01485130a2a) (w 0x186c007861f0492 0xdbc1b883730c2a 0x1b6a00bc001000e 0x1cdc004801300fa)) (q (w 0x32401383c08027 0x182c1244025816e 0xa619c83370caa 0x177c2bd80f50bb5) (w 0x56a018c0050bc2 0xce00285c90166 0x10cc33081710be1 0x206c0fb80b908c6))) (q (q (w 0xc401984d90916 0x21433b827d07ea 0xb2c027802100fa 0xd5c291845708b6) (w 0xb74175835506a6 0x1e14191882b00de 0x2dc124824f0d06 0xdd41b980050aa2)) (q (w 0xdbc01483af002e 0xa6000800706e2 0x1c9c12485bf02a5 0x2dc4158025049e) (w 0x144c28a852b072a 0xdbc1b8837306da 0xa3c1e040258002 0x4a018c0c90d72)))) (q (q (q (w 0xdcc1b6800502a6 0xcec19c800706e2 0xbc16440138002 0x4c28f8319023e) (w 0xce401887270b7e 0x5c000837106e6 0x95c4154013800e 0xdfc0a9402f88ae)) (q (w 0x24c0ab85f48063 0x133405e803508c6 0x103406e819703f2 0xa413e84c907ea) (w 0x1f404380850cee 0x116c165804f0042 0xd541a983570a46 0xc8c415806f05d6))) (q (q (w 0xc4124824f0d06 0x2dc01787270b7e 0xdc41b9836d000a 0x4c1d7837506de) (w 0x40038017004a 0x38c00886548053 0xeba008c0e501be 0x6e00380010036)) (q (w 0x21406a840d04f9 0x8400d83250e86 0xd4c14882cf064a 0xdbc124824f0592) (w 0x147c08f83730022 0xebc01484b70982 0xdc40098017004a 0xd1a008c0070002))))) (q (q (q (q (w 0x1cfc030833d010e 0x1cdc3828005024e 0xdc4124837302a2 0x12f417486f106de) (w 0x4003837509d2 0x88402584fa8027 0x3cc2db8567030a 0x187426a848b0366)) (q (w 0xdb400983b10f8e 0x187c005870500de 0x185c125856f06e6 0x92439b833f04a6) (w 0x1c1b78371001e 0x12f417486f10002 0x1f7a005c01109d2 0x14ac30e873f07ee))) (q (q (w 0x92c12986170016 0x3c39b8249067e 0x41b8836f06e6 0x12f417486f1000e) (w 0x922005c01109d2 0xba437887370f22 0x2da009c4e9097a 0x2c009823b0672)) (q (w 0xdcc00884e9097a 0x4003836f06e2 0x36006861a8017 0x1c0068451021d) (w 0x187c246832305ba 0xd4c24680790c36 0x6a4191861d06aa 0x187c30d83990726)))) (q (q (q (w 0x3c124826f06e6 0x4003836f06e2 0x1872006c00b0c2a 0x3425b84c1005a) (w 0x41b9861b0c3e 0x56441b400d800e 0x37c071837f0b7e 0x2dc1bb80e50796)) (q (w 0xe4c1b8837306da 0x1942007c0010732 0x195c32a864f0e26 0x30c38986068023) (w 0xddc004860d0c16 0x12dc26085bf0022 0xdcc006800f077e 0xb4c003800106e2))) (q (q (w 0x1bc412440098016 0x12f41748849016e 0x2c1c9800909d2 0x4003836f06e2) (w 0x1c0a580008013 0x3dc314400b8012 0x1c00083730fba 0x1c6c1f4400d8012)) (q (w 0x115c12887850782 0xddc1b987dd001a 0xdc431382490c1e 0x17ec000800706de) (w 0x79c318400d8012 0x14ac0d382730f0a 0x34317874d06e6 0xddc1b783710492))))))) (q (q (q (q (q (q (w 0x183c2fd80070c4e 0x13da006c0090002 0x1dac315400f8916 0x131c3ee82510f0a) (w 0x18c41b680050c5e 0x924307837706e6 0x1c1b783710c4e 0x3400485fb0002)) (q (w 0x18ac10685928023 0x3400883f90efe 0x41b986310016 0x1c1b680090c1e) (w 0xdb410684fc801b 0x2431884330016 0x18ac003800106e6 0x1f1c31440118012))) (q (q (w 0x1e143a283b10496 0xdcc008828f0b7e 0x1c313837706e2 0x34000860f0bf6) (w 0x1eaa009c0090c5e 0x1e1413984d50916 0x14ac259874d0022 0x924005800d0026)) (q (w 0x17ec313863106ee 0xdc41b780090c1e 0x1c1b6800106e6 0xdb43f686388013) (w 0x1af431f863b0c7a 0x1243108611015e 0x2400080070c6a 0x360ba863e8017)))) (q (q (q (w 0x1c31a80490d7a 0xaa008c3f70002 0x12435e863f091a 0x2c31e80070c6a) (w 0x43108611015e 0x62005c0090c76 0xe4c36183030d62 0x1af431f848d0016)) (q (w 0x18840038001015e 0x18f402486350c22 0x42005c0090c76 0x2400640118012) (w 0x118c15284668027 0x204197855d046a 0x994336869f0182 0x123c1e480070712))) (q (q (w 0xebc1fb801301ee 0x18dc0088001066e 0x18f431d85130982 0x4600580090c42) (w 0xe6c1c986b70019 0x130431b83f70022 0x1c000863b0016 0x12431a86110c42)) (q (w 0x7a005c0090c7a 0x18f4308832d0d7e 0x2400386350c42 0x18fc0048112801b) (w 0x400386350d7a 0x34340801d0c6e 0x1844024800b097a 0x2144004863d0c42))))) (q (q (q (q (w 0x3600486110c42 0x46004803f0c79 0x18fc35e87150d05 0x18dc2dd80f30022) (w 0x4006845708b6 0x5431a8611000e 0x188400584bd0092 0x8a006c0090c72)) (q (w 0x1adc171863f0d62 0xb4c1cd83930d86 0x1c0008639001a 0x18f402486350c22) (w 0x3600486210016 0x169439f86d10f89 0x1db400a401189ce 0x1a7a009c00907ee))) (q (q (w 0x1f1c07784fd02fa 0x1bb427d866f0cda 0x4c2dd82210bd2 0x18dc1fb80110762) (w 0xe74013809710d2 0x18f400a836d072e 0x114c310800b097a 0x1af431f8611001a)) (q (w 0x400386350092 0x2242ca40138012 0x1c00083950076 0x184400684530c7a) (w 0x22419140178012 0x16ec0ce859d05da 0x1a041d785170ede 0xec41dd8637002e)))) (q (q (q (w 0x435e80130022 0x5431a8007000a 0x188425e863d0092 0x184400684530016) (w 0x1a0402340138012 0xcdc12787350d06 0x12f431a80010026 0x3422986210016)) (q (w 0x18da009c0090c22 0xec41dd83230112 0x1b0c35b801105c6 0x4c1cd839305ae) (w 0x2c25e800d08a6 0x188400380010c7a 0x2402486350c22 0x1d6c219800e8017))) (q (q (w 0xdb4340801d001b 0xce429584b70c22 0x1af431f86210016 0x400386350092) (w 0x32007c0090c72 0xdb431c800f08ae 0x188419c84b70c22 0x1af431f800b0a56)) (q (w 0x400386350092 0x58c33b400d8012 0xacc43482cd0716 0xc3412488210556) (w 0x114c01386810eb6 0x184400386bd001a 0xce425b80490c6a 0x2c29580090c42)))))) (q (q (w 0x60c178400d8002 0xa6a007c0bf010e 0x84165868108a6 0x1a0c007807d0006) (w 0x8f4127883d0e6a 0x1c00283af001a 0xce425b852b0c22 0x2431080010016)) (q (w 0xc34358875a8007 0xc16b86c30606 0x2c29584b70672 0x188430886350092) (w 0x80070012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h8 h15 h28 h32 h55 h56 h59 h61
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u79 := (R u15 Z724 15)
  have u16 := (R u32 (R u15 (R u8 Z785 8) 15) 32)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u56 (R u32 (R u8 Z1202 8) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u160 := (R (R u32 (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u188 := (R Z3864 u216 216)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u47 := (R (R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64) u191 191)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u63 (R u47 (R u15 Z2392 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2398 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2401 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2402 15) 47) 63)
  have good : Claims4 f s878853 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1503 32),(R u56 Z2664 56),(R Z4086 u48 48)⟩,⟨Z565,(R (R Z1874 u39 39) u45 45),Z2960,Z565⟩,⟨Z962,(R u98 Z2145 98),Z3220,Z962⟩,⟨Z1248,Z2367,(R Z3951 u45 45),Z1248⟩⟩,⟨⟨(R u65 Z125 65),(R u127 Z1594 127),Z2732,(R (R Z4114 u43 43) u45 45)⟩,⟨Z654,(R u34 Z1910 34),Z2997,Z654⟩,⟨Z1032,Z2212,(R u127 Z3259 127),Z1032⟩,⟨(R u82 Z1319 82),Z2479,(R Z4000 u48 48),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1737 98),Z2787,(R Z4133 u48 48)⟩,⟨(R (R (R Z824 u72 72) u79 79) u96 96),Z1994,(R u127 Z3061 127),(R (R (R Z824 u72 72) u79 79) u96 96)⟩,⟨Z1074,Z2259,Z3525,Z1074⟩,⟨Z1389,Z2539,Z4027,Z1389⟩⟩,⟨⟨(R u65 Z446 65),Z1795,(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4159⟩,⟨(R u82 Z910 82),Z2091,(R u127 Z3152 127),(R u82 Z910 82)⟩,⟨Z1167,Z2321,Z3765,Z1167⟩,⟨Z1474,Z2630,Z4049,Z1474⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1513 32),Z2683,Z4098⟩,⟨Z598,Z1886,Z2964,Z598⟩,⟨Z966,(R u98 Z2157 98),Z3225,Z966⟩,⟨Z1265,Z2371,Z3958,Z1265⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1666 1) 34),Z2749,(R Z4118 u43 43)⟩,⟨(R Z670 u79 79),(R u98 Z1932 98),Z3007,(R Z670 u79 79)⟩,⟨Z1046,(R Z2221 u111 111),(R u127 Z3293 127),Z1046⟩,⟨(R u82 Z1332 82),(R Z2483 u111 111),Z4012,(R u82 Z1332 82)⟩⟩,⟨⟨Z244,(R u98 (R Z1745 u66 66) 98),(R Z2800 u120 120),(R Z4138 u48 48)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2005 u111 111),Z3071,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1109 82),Z2266,Z3633,(R u82 Z1109 82)⟩,⟨Z1393,(R u34 (R u18 Z2561 18) 34),Z4032,Z1393⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1801 34),Z2912,Z4166⟩,⟨Z917,Z2102,(R u127 Z3162 127),Z917⟩,⟨Z1179,(R Z2326 u111 111),Z3866,Z1179⟩,⟨Z1481,Z2641,(R Z4055 u45 45),Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1534,(R Z2699 u120 120),(R (R Z4104 u39 39) u45 45)⟩,⟨Z618,Z1893,Z2969,Z618⟩,⟨(R u82 Z998 82),Z2166,(R u127 Z3248 127),(R u82 Z998 82)⟩,⟨Z1277,Z2380,Z3984,Z1277⟩⟩,⟨⟨(R u1 Z205 1),(R u98 (R u65 Z1694 65) 98),Z2753,(R Z4123 u43 43)⟩,⟨Z713,(R u98 Z1943 98),Z3017,Z713⟩,⟨Z1058,Z2250,Z3319,Z1058⟩,⟨(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),Z2488,Z4018,(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z1778,(R u127 Z2843 127),Z4144⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2010 u111 111),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1121 82),Z2273,Z3644,(R u82 Z1121 82)⟩,⟨Z1440,(R u98 (R u82 Z2587 82) 98),(R Z4038 u39 39),Z1440⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1827 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u15 Z518 15)⟩,⟨Z934,Z2112,(R u127 Z3166 127),Z934⟩,⟨(R (R (R Z1233 u72 72) u96 96) u120 120),Z2357,(R Z3931 u48 48),(R (R (R Z1233 u72 72) u96 96) u120 120)⟩,⟨Z1490,Z2645,Z4060,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1546,(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4109 u39 39)⟩,⟨Z650,Z1901,Z2978,Z650⟩,⟨(R u82 Z1011 82),Z2204,(R u127 Z3253 127),(R u82 Z1011 82)⟩,⟨Z1286,Z2475,(R Z3995 u43 43),Z1286⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1731 98),Z2762,(R Z4128 u45 45)⟩,⟨(R u47 (R u15 Z737 15) 47),Z1987,(R u127 Z3051 127),(R u47 (R u15 Z737 15) 47)⟩,⟨Z1065,Z2255,Z3488,Z1065⟩,⟨Z1375,Z2513,(R Z4023 u43 43),Z1375⟩⟩,⟨⟨(R u1 Z417 1),Z1790,(R u127 Z2850 127),Z4153⟩,⟨(R u82 Z903 82),(R (R Z2060 u72 72) u120 120),Z3120,(R u82 Z903 82)⟩,⟨(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151),Z2310,Z3697,(R (R (R (R Z1153 u24 24) u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4044,(R (R (R Z1469 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z554,(R u98 Z1838 98),Z2948,Z554⟩,⟨Z941,(R u34 Z2122 34),(R (R (R Z3199 u61 61) u64 64) u190 190),Z941⟩,⟨Z1239,Z2362,Z3939,Z1239⟩,⟨Z1499,(R u56 Z2653 56),(R Z4081 u43 43),Z1499⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1504 32),(R u56 Z2665 56),Z4090⟩,⟨Z592,Z1880,Z2961,Z592⟩,⟨Z963,(R u98 Z2148 98),Z3222,Z963⟩,⟨Z1251,Z2368,(R Z3952 u48 48),Z1251⟩⟩,⟨⟨(R u65 Z126 65),(R u127 Z1597 127),Z2745,(R (R Z4115 u43 43) u48 48)⟩,⟨Z663,(R u34 Z1916 34),Z2998,Z663⟩,⟨Z1037,(R Z2217 u111 111),(R u127 Z3261 127),Z1037⟩,⟨(R u82 Z1323 82),Z2480,Z4004,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1739 98),Z2788,(R Z4134 u48 48)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1996,(R u127 Z3062 127),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1076,Z2261,Z3553,Z1076⟩,⟨Z1390,(R u34 (R u18 Z2551 18) 34),Z4028,Z1390⟩⟩,⟨⟨(R u65 Z447 65),Z1796,(R (R (R u56 (R (R Z2881 u24 24) u55 55) 56) u64 64) u184 184),Z4160⟩,⟨(R u82 Z912 82),Z2093,(R u127 Z3153 127),(R u82 Z912 82)⟩,⟨Z1169,(R Z2323 u111 111),Z3773,Z1169⟩,⟨Z1476,Z2632,Z4052,Z1476⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u32 Z1515 32),Z2693,Z4100⟩,⟨Z601,Z1887,Z2965,Z601⟩,⟨Z967,(R u98 Z2158 98),Z3226,Z967⟩,⟨Z1268,Z2374,Z3960,Z1268⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1669 1) 34),Z2750,(R Z4119 u43 43)⟩,⟨Z699,(R u98 Z1936 98),Z3013,Z699⟩,⟨Z1051,(R Z2222 u111 111),(R u127 Z3296 127),Z1051⟩,⟨(R u82 Z1334 82),(R Z2484 u111 111),Z4014,(R u82 Z1334 82)⟩⟩,⟨⟨Z281,Z1746,(R Z2801 u120 120),(R Z4139 u48 48)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2006 u111 111),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1113 82),Z2267,Z3637,(R u82 Z1113 82)⟩,⟨Z1424,(R u98 (R u82 Z2577 82) 98),Z4033,Z1424⟩⟩,⟨⟨(R Z509 u66 66),(R u34 Z1810 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4167⟩,⟨Z922,Z2103,(R u127 Z3163 127),Z922⟩,⟨Z1180,(R Z2328 u111 111),Z3868,Z1180⟩,⟨Z1484,Z2642,(R Z4056 u48 48),Z1484⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1535,Z2700,(R (R Z4105 u39 39) u48 48)⟩,⟨(R u15 Z621 15),Z1894,Z2971,(R u15 Z621 15)⟩,⟨(R u82 Z1000 82),Z2198,(R u127 Z3249 127),(R u82 Z1000 82)⟩,⟨Z1280,Z2472,Z3986,Z1280⟩⟩,⟨⟨(R u1 Z211 1),(R u98 (R u65 Z1695 65) 98),(R u56 Z2755 56),(R (R Z4124 u45 45) u48 48)⟩,⟨Z720,(R u98 Z1948 98),(R u127 Z3045 127),Z720⟩,⟨Z1059,Z2252,Z3325,Z1059⟩,⟨(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),Z2499,Z4020,(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z342,Z1780,(R u127 Z2846 127),Z4148⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z3117,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1126,Z2307,Z3651,Z1126⟩,⟨(R Z1441 u96 96),Z2594,(R Z4039 u43 43),(R Z1441 u96 96)⟩⟩,⟨⟨Z542,(R u98 Z1828 98),Z2941,Z542⟩,⟨Z935,Z2114,Z3175,Z935⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),Z2358,Z3934,(R (R (R Z1234 u72 72) u96 96) u120 120)⟩,⟨Z1495,Z2646,Z4063,Z1495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1547 u96 96),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4111 u39 39)⟩,⟨Z651,Z1903,Z2992,Z651⟩,⟨Z1023,Z2205,(R u127 Z3254 127),Z1023⟩,⟨Z1288,Z2476,(R Z3996 u43 43),Z1288⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1732 98),Z2763,(R Z4130 u45 45)⟩,⟨(R u47 (R u15 Z739 15) 47),Z1988,(R u127 Z3055 127),(R u47 (R u15 Z739 15) 47)⟩,⟨Z1069,Z2256,Z3495,Z1069⟩,⟨Z1379,Z2525,(R Z4024 u45 45),Z1379⟩⟩,⟨⟨(R u1 Z426 1),Z1791,(R u127 Z2852 127),Z4155⟩,⟨(R u82 Z906 82),(R (R Z2063 u72 72) u120 120),Z3121,(R u82 Z906 82)⟩,⟨(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151),Z2311,Z3726,(R (R (R (R Z1154 u24 24) u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4045,(R (R (R Z1470 u31 31) u61 61) u157 157)⟩⟩,⟨⟨Z558,(R u98 Z1839 98),Z2957,Z558⟩,⟨Z952,(R u34 Z2128 34),(R (R (R Z3200 u61 61) u64 64) u190 190),Z952⟩,⟨Z1242,Z2363,Z3944,Z1242⟩,⟨Z1500,(R u56 Z2654 56),(R Z4082 u43 43),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1507,Z2681,Z4092⟩,⟨Z596,Z1881,Z2962,Z596⟩,⟨Z964,(R u98 Z2151 98),Z3223,Z964⟩,⟨Z1256,Z2369,Z3954,Z1256⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1600 u79 79) u96 96),Z2747,(R Z4116 u43 43)⟩,⟨Z664,(R u34 Z1917 34),Z3003,Z664⟩,⟨Z1038,(R Z2218 u111 111),(R u127 (R Z3263 u111 111) 127),Z1038⟩,⟨(R u82 Z1325 82),Z2481,Z4006,(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1740 98),Z2789,(R Z4135 u48 48)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1997,(R u127 Z3063 127),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1103 82),Z2262,Z3613,(R u82 Z1103 82)⟩,⟨Z1391,(R u34 (R u18 Z2557 18) 34),Z4029,Z1391⟩⟩,⟨⟨(R u65 Z449 65),Z1799,(R (R (R u56 (R (R Z2883 u24 24) u55 55) 56) u64 64) u184 184),Z4161⟩,⟨(R u82 Z914 82),Z2094,(R u127 Z3154 127),(R u82 Z914 82)⟩,⟨Z1172,(R Z2324 u111 111),Z3774,Z1172⟩,⟨Z1478,Z2633,(R Z4053 u39 39),Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1516 32),(R Z2695 u120 120),Z4102⟩,⟨Z603,Z1888,Z2966,Z603⟩,⟨Z970,(R u98 Z2160 98),Z3227,Z970⟩,⟨Z1273,Z2375,Z3981,Z1273⟩⟩,⟨⟨Z139,(R u98 (R u65 Z1689 65) 98),Z2751,(R Z4121 u43 43)⟩,⟨Z700,(R u98 Z1937 98),Z3015,Z700⟩,⟨Z1053,Z2223,(R (R Z3316 u96 96) u120 120),Z1053⟩,⟨Z1341,(R Z2485 u111 111),Z4016,Z1341⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1768 u39 39) u43 43),(R Z2802 u120 120),(R Z4140 u48 48)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2008 u111 111),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1115 82),Z2268,Z3639,(R u82 Z1115 82)⟩,⟨Z1429,(R u98 (R u82 Z2583 82) 98),Z4034,Z1429⟩⟩,⟨⟨(R Z510 u66 66),(R u34 Z1811 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z510 u66 66)⟩,⟨Z924,Z2106,(R u127 Z3164 127),Z924⟩,⟨Z1181,Z2329,Z3924,Z1181⟩,⟨Z1485,Z2643,Z4058,Z1485⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1536,(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4107 u39 39)⟩,⟨(R u15 Z630 15),Z1898,Z2972,(R u15 Z630 15)⟩,⟨(R u82 Z1007 82),Z2199,(R u127 Z3250 127),(R u82 Z1007 82)⟩,⟨Z1282,Z2473,Z3992,Z1282⟩⟩,⟨⟨(R u1 Z213 1),(R u34 (R Z1729 u2 2) 34),(R u56 Z2756 56),(R Z4126 u45 45)⟩,⟨Z722,Z1955,(R u127 Z3049 127),Z722⟩,⟨Z1063,Z2253,Z3327,Z1063⟩,⟨Z1370,Z2511,Z4021,Z1370⟩⟩,⟨⟨Z345,Z1781,(R u127 Z2847 127),Z4150⟩,⟨(R u82 Z901 82),Z2039,Z3118,(R u82 Z901 82)⟩,⟨Z1129,Z2308,Z3661,Z1129⟩,⟨Z1447,Z2598,(R Z4040 u45 45),Z1447⟩⟩,⟨⟨Z547,(R u98 Z1836 98),Z2946,Z547⟩,⟨Z936,Z2115,Z3177,Z936⟩,⟨Z1235,Z2359,Z3937,Z1235⟩,⟨Z1496,Z2647,Z4064,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1552 u96 96),Z2729,(R Z4112 u39 39)⟩,⟨Z652,Z1905,Z2994,Z652⟩,⟨Z1025,Z2210,(R u127 Z3256 127),Z1025⟩,⟨(R u18 Z1297 18),Z2477,(R Z3998 u45 45),(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1735 98),(R u56 Z2767 56),(R Z4131 u45 45)⟩,⟨(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143),Z1990,(R u127 Z3056 127),(R (R (R (R u15 Z745 15) u16 16) u31 31) u143 143)⟩,⟨Z1070,Z2257,Z3496,Z1070⟩,⟨Z1381,Z2537,(R Z4025 u48 48),Z1381⟩⟩,⟨⟨(R u65 Z437 65),Z1792,(R Z2855 u120 120),Z4156⟩,⟨(R u82 Z907 82),Z2064,Z3122,(R u82 Z907 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2319,Z3729,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4047,(R (R (R Z1471 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R Z559 u79 79),Z1850,Z2958,(R Z559 u79 79)⟩,⟨Z960,(R u34 Z2131 34),(R (R (R Z3201 u61 61) u64 64) u190 190),Z960⟩,⟨Z1245,Z2364,Z3945,Z1245⟩,⟨(R u32 Z1501 32),Z2655,(R Z4084 u45 45),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1510,Z2682,Z4094⟩,⟨Z597,Z1882,Z2963,Z597⟩,⟨Z965,(R u98 Z2154 98),Z3224,Z965⟩,⟨Z1262,Z2370,Z3955,Z1262⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1663 1) 34),Z2748,(R Z4117 u43 43)⟩,⟨(R Z665 u79 79),(R u34 Z1922 34),Z3004,(R Z665 u79 79)⟩,⟨Z1039,(R Z2219 u111 111),(R u127 Z3291 127),Z1039⟩,⟨(R u82 Z1329 82),(R Z2482 u111 111),Z4008,(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1742 98),Z2799,(R Z4136 u48 48)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2000,Z3068,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1107 82),Z2265,Z3632,(R u82 Z1107 82)⟩,⟨Z1392,(R u34 (R u18 Z2560 18) 34),Z4031,Z1392⟩⟩,⟨⟨(R u65 Z450 65),(R u34 Z1800 34),(R (R (R u56 (R (R Z2884 u24 24) u55 55) 56) u64 64) u184 184),Z4165⟩,⟨(R u82 (R Z916 u66 66) 82),Z2096,(R u127 Z3161 127),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1177,(R Z2325 u111 111),Z3823,Z1177⟩,⟨Z1479,Z2636,(R Z4054 u43 43),Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1533,(R Z2696 u120 120),(R (R Z4103 u39 39) u43 43)⟩,⟨Z615,Z1892,Z2968,Z615⟩,⟨(R u82 Z997 82),(R u98 Z2163 98),Z3228,(R u82 Z997 82)⟩,⟨Z1274,Z2377,Z3982,Z1274⟩⟩,⟨⟨Z175,(R u98 (R u65 Z1692 65) 98),Z2752,(R Z4122 u43 43)⟩,⟨Z701,(R u98 Z1942 98),Z3016,Z701⟩,⟨Z1057,(R (R Z2245 u43 43) u48 48),Z3317,Z1057⟩,⟨(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R Z2486 u111 111),Z4017,(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z300,Z1777,(R Z2805 u120 120),Z4142⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2009 u111 111),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1120 82),Z2269,Z3641,(R u82 Z1120 82)⟩,⟨Z1430,(R u98 (R u82 Z2586 82) 98),Z4037,Z1430⟩⟩,⟨⟨Z512,(R u98 Z1826 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z512⟩,⟨Z926,Z2109,(R u127 Z3165 127),Z926⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),Z2356,(R Z3929 u43 43),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩,⟨Z1487,Z2644,Z4059,Z1487⟩⟩⟩,⟨⟨⟨Z88,Z1545,(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4108 u39 39)⟩,⟨(R u15 Z632 15),Z1900,Z2977,(R u15 Z632 15)⟩,⟨(R u82 Z1009 82),Z2200,(R u127 Z3252 127),(R u82 Z1009 82)⟩,⟨Z1285,Z2474,(R Z3994 u39 39),Z1285⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1730 98),(R u56 Z2757 56),(R Z4127 u45 45)⟩,⟨Z723,Z1985,(R u127 Z3050 127),Z723⟩,⟨Z1064,Z2254,Z3328,Z1064⟩,⟨Z1373,Z2512,(R Z4022 u39 39),Z1373⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1789,(R u127 Z2849 127),Z4152⟩,⟨(R u82 Z902 82),Z2042,Z3119,(R u82 Z902 82)⟩,⟨(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151),Z2309,Z3670,(R (R (R (R Z1151 u24 24) u31 31) u55 55) u151 151)⟩,⟨Z1452,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4041 u48 48),Z1452⟩⟩,⟨⟨Z548,(R u98 Z1837 98),Z2947,Z548⟩,⟨Z937,Z2117,(R (R (R Z3198 u61 61) u64 64) u190 190),Z937⟩,⟨Z1236,Z2361,Z3938,Z1236⟩,⟨Z1497,(R u56 Z2652 56),(R Z4080 u39 39),Z1497⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z1592 127),Z2730,(R Z4113 u39 39)⟩,⟨Z653,(R u34 Z1906 34),Z2995,Z653⟩,⟨Z1027,Z2211,(R u127 Z3257 127),Z1027⟩,⟨(R u82 Z1316 82),Z2478,(R Z3999 u48 48),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1736 98),(R u56 Z2768 56),(R Z4132 u45 45)⟩,⟨Z816,Z1991,(R u127 Z3057 127),Z816⟩,⟨Z1072,Z2258,Z3506,Z1072⟩,⟨Z1384,Z2538,Z4026,Z1384⟩⟩,⟨⟨(R u65 Z443 65),Z1794,(R u56 Z2871 56),Z4157⟩,⟨(R u82 Z909 82),(R (R Z2086 u43 43) u45 45),(R u127 Z3151 127),(R u82 Z909 82)⟩,⟨Z1166,Z2320,Z3756,Z1166⟩,⟨(R (R (R Z1473 u31 31) u61 61) u157 157),Z2623,Z4048,(R (R (R Z1473 u31 31) u61 61) u157 157)⟩⟩,⟨⟨(R Z560 u79 79),Z1852,Z2959,(R Z560 u79 79)⟩,⟨Z961,(R u34 Z2134 34),Z3219,Z961⟩,⟨Z1247,Z2365,(R Z3950 u43 43),Z1247⟩,⟨(R u32 Z1502 32),Z2656,(R Z4085 u48 48),(R u32 Z1502 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
