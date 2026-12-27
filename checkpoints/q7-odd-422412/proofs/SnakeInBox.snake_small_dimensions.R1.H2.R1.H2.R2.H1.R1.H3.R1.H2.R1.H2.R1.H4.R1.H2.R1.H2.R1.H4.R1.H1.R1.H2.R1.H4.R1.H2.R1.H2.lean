import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2561499 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 286750) (lf 155655) (lf 155655)) (lf 12282306727) (lf 5973352521) (lf 16443662517)) (node (node (lf 17043571204107) (lf 12214730806) (lf 17043571204107) (lf 17043571204107)) (lf 1433647) (lf 114363102478478) (lf 3457297)) (node (node (lf 117108525703317) (lf 1015920) (lf 117108525703317) (lf 117108525703317)) (lf 12416622771) (lf 1777865) (lf 3162443)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 1925227) (lf 3219847))) (node (node (node (lf 4764852231) (lf 11677319203) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 50033081294923) (lf 8389615723)) (node (node (lf 113811198713999) (lf 737344) (lf 113811198713999) (lf 113811198713999)) (lf 96768768688294) (lf 101553901283135817486237712) (lf 3195173)) (node (lf 31337759301641) (lf 65424633258007) (lf 68725718605853) (lf 3473755)) (node (lf 53328528793625) (lf 4362592311) (lf 68727060930637) (lf 9663922192))) (node (node (node (lf 84122371432583) (lf 1876003) (lf 84122371432583) (lf 84122371432583)) (lf 90068884478223274941366282) (lf 1679437) (lf 14020088513050675216444)) (node (node (lf 7674566190327676371080) (lf 13825163342) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524526737) (lf 1744981) (lf 3522863)) (node (lf 17044376608787) (lf 35737953558581) (lf 12986944728738600517664) (lf 3211625)) (node (lf 319523) (lf 11806208974138999439392) (lf 62129856716849) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 11677728814) (lf 13624254603) (lf 13624254603)) (lf 3288703019) (lf 15906611405) (lf 3227907)) (node (node (lf 14161191059) (lf 1876064) (lf 14161191059) (lf 14161191059)) (lf 133603213615283) (lf 9003002018649834406036) (lf 3375425)) (node (lf 102265051635858) (lf 94905178124558541550665770) (lf 1941733) (lf 3506545)) (node (lf 1417385) (lf 125358554317000) (lf 111830139851395719213236274) (lf 10469269532)))) (node (node (node (node (lf 1138823) (lf 12482723870) (lf 1138823) (lf 1138823)) (lf 11745419399) (lf 7047028745) (lf 2007273)) (node (node (lf 43432789811215) (lf 12482797626) (lf 43432789811215) (lf 43432789811215)) (lf 26941189316623) (lf 53331750412365) (lf 3277077)) (node (lf 17044108140563) (lf 12685090997) (lf 67626206978123) (lf 3440975)) (node (lf 86441664234464075638292494) (lf 68723570860077) (lf 109412288176133265261412394) (lf 3473789))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (lf 12416589993) (lf 58829979607051) (lf 8255332443)) (node (node (lf 927820697673220230) (lf 15704342592) (lf 927820697673220230) (lf 927820697673220230)) (lf 96218677297294) (lf 114912791199888) (lf 3326245)) (node (lf 84628054144109948558278664) (lf 93696104730989123407855638) (lf 68725987057693) (lf 3375457)) (node (lf 35736342732825) (lf 4228341807) (lf 130307900154029) (lf 102264245534736))) (node (node (node (lf 900812294115631238) (lf 917539) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361732267) (lf 6241787981) (lf 1007727)) (node (node (lf 7674638256168252833928) (lf 128656685744206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 7852466261) (lf 3359031)) (node (lf 50031738724379) (lf 35737953443865) (lf 1859683) (lf 3391851)) (node (lf 1368227) (lf 811075) (lf 13577312605488510992432) (lf 102264782405656))) (node (node (node (lf 11476885643) (lf 11677859886) (lf 11476885643) (lf 11476885643)) (lf 3288702989) (lf 1695823) (lf 3350935)) (node (node (lf 12013756563) (lf 1015904) (lf 12013756563) (lf 12013756563)) (lf 133602945163411) (lf 14161600663) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 103916399648939) (lf 15637995687) (lf 3473779)) (node (lf 1876141) (lf 13893181639) (lf 134706483585203) (lf 102265050841116)))) (node (node (node (node (lf 1335435) (lf 737310) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 13490512009) (lf 16443580601)) (node (node (lf 25840603750407) (lf 12483076154) (lf 25840603750407) (lf 25840603750407)) (lf 91277957943850287122169894) (lf 62128917192783) (lf 3522845)) (node (lf 30238650327047) (lf 1499191) (lf 104576584825608357357961242) (lf 3244369)) (node (lf 86441664369572064459407374) (lf 68723839311917) (lf 129758144512170) (lf 3383707))) (node (node (node (lf 11208351879) (lf 548899) (lf 11208351879) (lf 11208351879)) (lf 15637749897) (lf 129206509478091) (lf 8255135803)) (node (node (lf 1187857) (lf 13825065027) (lf 1187857) (lf 1187857)) (lf 35737416622097) (lf 63228026200147) (lf 3195179)) (node (lf 119307280507029) (lf 101717107859607) (lf 6510338139) (lf 3490145)) (node (lf 53330676293661) (lf 4228243487) (lf 7584211051) (lf 9664413712))) (node (node (node (lf 1812062219) (lf 1015843) (lf 1812062219) (lf 1812062219)) (lf 102816082649227) (lf 7315496973) (lf 974911)) (node (node (lf 5570224147) (lf 786522) (lf 5570224147) (lf 5570224147)) (lf 63225878470707) (lf 14832804051) (lf 3359035)) (node (lf 50029859659787) (lf 12416639145) (lf 1089999767986790562) (lf 3244397)) (node (lf 368675) (lf 630857) (lf 65428794531939) (lf 10201284632))) (node (node (node (lf 1155085) (lf 12214337590) (lf 1155085) (lf 1155085)) (lf 11879686315) (lf 43435743043599) (lf 3547567)) (node (node (lf 29138736029715) (lf 16241279077) (lf 29138736029715) (lf 29138736029715)) (lf 8929061900174174208146) (lf 14497136790) (lf 3227973)) (node (lf 121508719730843) (lf 846779546229620890) (lf 127558517047462) (lf 3162487)) (node (lf 30239724216359) (lf 1695943) (lf 134156727763122) (lf 10469720092)))) (node (node (node (node (lf 2617319431) (lf 15704342558) (lf 2617319431) (lf 2617319431)) (lf 3825606697) (lf 15638143177) (lf 1777849)) (node (node (lf 96216999387275) (lf 133053390143546) (lf 96216999387275) (lf 96216999387275)) (lf 97318524510351) (lf 53331750395921) (lf 3473695)) (node (lf 12282159251) (lf 65424767508519) (lf 53332555817045) (lf 3178841)) (node (lf 35736342749213) (lf 103916399599773) (lf 68727060930667) (lf 3506559))) (node (node (node (lf 13356032135) (lf 737315) (lf 13356032135) (lf 13356032135)) (lf 58827026571307) (lf 128656686547147) (lf 68727329366077)) (node (node (lf 88520417992841) (lf 15704342595) (lf 88520417992841) (lf 88520417992841)) (lf 62125695672337) (lf 14295916691) (lf 3359023)) (node (lf 7969822190145161576596) (lf 828762948696850582) (lf 6376087583) (lf 3195235)) (node (lf 53330676293649) (lf 11806208975238779568176) (lf 7449960495) (lf 133050571571216))) (node (node (node (lf 5033385995) (lf 11677466670) (lf 5033385995) (lf 5033385995)) (lf 6862972516324592599178) (lf 13758980237) (lf 14093861976347205419070)) (node (node (lf 82814444134824463330082835) (lf 917594) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102816619602099) (lf 16443449557) (lf 3522875)) (node (lf 102814874558611) (lf 833265998702641304) (lf 893029) (lf 3408241)) (node (lf 10773348927599370633250) (lf 1679561) (lf 65428660052019) (lf 10201464856))) (node (node (node (lf 112710479093899) (lf 12214599734) (lf 112710479093899) (lf 112710479093899)) (lf 15906250925) (lf 100949364644900102929432590) (lf 3211529)) (node (node (lf 117108257235091) (lf 15704391786) (lf 117108257235091) (lf 117108257235091)) (lf 4094107701) (lf 53332287234073) (lf 3162439)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 62129453998121) (lf 3309943)) (node (lf 100617059377319) (lf 1646665) (lf 68727329415221) (lf 128653330300956))))) (node (node (node (node (node (lf 286727) (lf 1335326) (lf 286727) (lf 286727)) (lf 11342766215) (lf 7047094345) (lf 1103514964915290292)) (node (node (lf 17043571204103) (lf 133053121708086) (lf 17043571204103) (lf 17043571204103)) (lf 26941189349415) (lf 114363102445710) (lf 3490065)) (node (node (lf 954862087250813074) (lf 16241361010) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685058227) (lf 14564270233) (lf 3195211)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 59930564976683) (lf 3375485))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 58829979639883) (lf 8389615707)) (node (node (lf 113811198697611) (lf 786496) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 114912858316945) (lf 3227941)) (node (lf 48929945346057) (lf 65424633159703) (lf 68725987057749) (lf 3490139)) (node (lf 35736342749201) (lf 4362592303) (lf 68727060930605) (lf 9663963152))) (node (node (node (lf 110511187370119) (lf 1335397) (lf 110511187370119) (lf 110511187370119)) (lf 90068884532266470469812234) (lf 5436448843) (lf 14020088513050138345532)) (node (node (lf 7674638247921714299016) (lf 13825212494) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 5973385299) (lf 3211569)) (node (lf 17044376608779) (lf 35737953558569) (lf 12986944728738600452128) (lf 3309929)) (node (lf 352291) (lf 581699) (lf 62129722695729) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 11677769774) (lf 10403045515) (lf 10403045515)) (lf 4094009387) (lf 14832738445) (lf 3260675)) (node (node (lf 10403111059) (lf 15704342624) (lf 10403111059) (lf 10403111059)) (lf 133602810945683) (lf 14564352199) (lf 3408193)) (node (lf 102265051635850) (lf 94905178124558541550665754) (lf 2007269) (lf 3539313)) (node (lf 1482921) (lf 1630279) (lf 111830139851395168316571698) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 524318) (lf 1204359) (lf 1204359)) (lf 12282290311) (lf 99135754527527676485877768) (lf 2007257)) (node (node (lf 43433863553039) (lf 113262180548666) (lf 43433863553039) (lf 43433863553039)) (lf 61026184060943) (lf 62127843434573) (lf 3522841)) (node (lf 17044108140551) (lf 12685058197) (lf 51133398212635) (lf 3457359)) (node (lf 86441664369572614550798358) (lf 68723570860061) (lf 109412288176132714901618730) (lf 3506557))) (node (node (node (lf 10134560903) (lf 12483584058) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 99739700883462732043010058) (lf 8255332411)) (node (node (lf 927837190414786698) (lf 917568) (lf 927837190414786698) (lf 927837190414786698)) (lf 1450033) (lf 114912791167120) (lf 3162407)) (node (lf 84628054252200188107210760) (lf 93696104730988573316399126) (lf 14832795852) (lf 3408225)) (node (lf 53328528777241) (lf 4228341791) (lf 130307833233612) (lf 9664200720))) (node (node (node (lf 900812294652502150) (lf 1335408) (lf 900812294652502150) (lf 900812294652502150)) (lf 102815948431499) (lf 7315529805) (lf 1007679)) (node (node (lf 1204243) (lf 13825343566) (lf 1204243) (lf 1204243)) (lf 32439284441139) (lf 5973385237) (lf 3424567)) (node (lf 32437673615379) (lf 11511025036863824265240) (lf 13060772240729089523746) (lf 3457387)) (node (lf 1400995) (lf 598083) (lf 13577312605488510795824) (lf 10201071640))) (node (node (node (lf 13624369291) (lf 133052584837166) (lf 13624369291) (lf 13624369291)) (lf 7315267629) (lf 61028331806795) (lf 3449251)) (node (node (lf 14161240211) (lf 15705350250) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 14497235142) (lf 3547567)) (node (lf 85837127663781805736280076) (lf 103916399648923) (lf 15235342503) (lf 3506547)) (node (lf 1876149) (lf 13893181639) (lf 133605898215603) (lf 10469507100)))) (node (node (node (node (lf 1335443) (lf 786462) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 14564335817) (lf 16443449529)) (node (node (lf 43432789794823) (lf 15369453626) (lf 43432789794823) (lf 43432789794823)) (lf 91277957943850287122169870) (lf 53331750412305) (lf 3359007)) (node (lf 10268893331) (lf 31339772796967) (lf 104576584825608357357895706) (lf 3162451)) (node (lf 1318945) (lf 68723839311901) (lf 129758144315562) (lf 3408255))) (node (node (node (lf 13355835527) (lf 1335363) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 113813212455051) (lf 68727732084845)) (node (node (lf 26940249612303) (lf 737347) (lf 26940249612303) (lf 26940249612303)) (lf 62126769446959) (lf 63228026183699) (lf 3244331)) (node (lf 88520954929289) (lf 100617327796375) (lf 6510338127) (lf 3514795)) (node (lf 35736342700049) (lf 35738222010417) (lf 7584211023) (lf 9664462864))) (node (node (node (lf 2885804043) (lf 1335420) (lf 2885804043) (lf 2885804043)) (lf 129205167055019) (lf 14027432139) (lf 909407)) (node (node (lf 3422773267) (lf 827482) (lf 3422773267) (lf 3422773267)) (lf 63225878437907) (lf 16443416787) (lf 3391803)) (node (lf 50031738740763) (lf 12416639129) (lf 1876069) (lf 3309933)) (node (lf 434211) (lf 696393) (lf 65428794531923) (lf 10201333784))) (node (node (node (lf 9887797121271134789642) (lf 12214362166) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 12684992683) (lf 61028197556239) (lf 3383707)) (node (node (lf 10182981059645553156114) (lf 16242221170) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 14094483606) (lf 3260741)) (node (lf 121508719763613) (lf 103366643826858) (lf 15570878630) (lf 3211639)) (node (lf 30239724199943) (lf 13893165191) (lf 133605831098546) (lf 10469769244)))) (node (node (node (node (lf 4764803079) (lf 917534) (lf 4764803079) (lf 4764803079)) (lf 7046832169) (lf 15638012041) (lf 15638143161)) (node (node (lf 113809185431691) (lf 12483264570) (lf 113809185431691) (lf 113809185431691)) (lf 97318524477583) (lf 62128917192777) (lf 3490079)) (node (lf 12282159239) (lf 65424767508503) (lf 53332555817037) (lf 3211609)) (node (lf 53328528793629) (lf 103916332548268) (lf 62129722712141) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 1335386) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 58827831877675) (lf 113263389532298) (lf 68726792364093)) (node (node (lf 114908697043081) (lf 917571) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446953) (lf 133604958691475) (lf 3408175)) (node (lf 7969822190145161576584) (lf 101167352037526) (lf 6375989279) (lf 3309923)) (node (lf 88521223381137) (lf 11806208975238779568160) (lf 7449731119) (lf 9664692240))) (node (node (node (lf 9597722763) (lf 11677491246) (lf 9597722763) (lf 9597722763)) (lf 8633859947400709554314) (lf 14832771277) (lf 3162371)) (node (node (lf 10134659219) (lf 16241279066) (lf 10134659219) (lf 10134659219)) (lf 100617462112403) (lf 16443482325) (lf 3309885)) (node (lf 102814874558603) (lf 1531963) (lf 958565) (lf 3441009)) (node (lf 1384611) (lf 1745097) (lf 63228563054643) (lf 133051108442136))) (node (node (node (lf 95118293082253) (lf 12214640694) (lf 95118293082253) (lf 95118293082253)) (lf 12684992653) (lf 100949364644899552838074382) (lf 3326217)) (node (node (lf 99516339626131) (lf 133056611369066) (lf 99516339626131) (lf 99516339626131)) (lf 3825639445) (lf 1549287205720621080) (lf 3211591)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 1621353596925313064) (lf 3342711)) (node (lf 96218610196615) (lf 5973286983) (lf 13724904574675183108148) (lf 10469900316))))) (node (node (node (node (node (lf 548871) (lf 11677319198) (lf 548871) (lf 548871)) (lf 100617059360903) (lf 7047159881) (lf 7986896951)) (node (node (lf 43431850270727) (lf 12214829110) (lf 43431850270727) (lf 43431850270727)) (lf 26941189349391) (lf 113813011087502) (lf 3522833)) (node (lf 954862087519248530) (lf 12148170901) (lf 1777817) (lf 3359055)) (node (lf 18144022454287) (lf 68723839311931) (lf 109412288176133265261609034) (lf 3391869))) (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 11342766217) (lf 50033081278475) (lf 8389615675)) (node (node (lf 113811198697607) (lf 827456) (lf 113811198697607) (lf 113811198697607)) (lf 96768768688270) (lf 114912858284177) (lf 3260709)) (node (lf 48932092846103) (lf 93694038668630720082395158) (lf 53332555767837) (lf 3539291)) (node (lf 53328528793617) (lf 4362592287) (lf 110016382146554406048989228) (lf 95667175669776))) (node (node (node (lf 92919001391241) (lf 15704342563) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 6241755211) (lf 14020088509751603462204)) (node (node (lf 7674638256168252850316) (lf 13825253454) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409704) (lf 7852433491) (lf 3162419)) (node (lf 32437673631771) (lf 35737953558553) (lf 12986944728738332016672) (lf 3342697)) (node (lf 417827) (lf 614467) (lf 62129722499121) (lf 95667712540696))) (node (node (node (lf 11476787339) (lf 15369355310) (lf 11476787339) (lf 11476787339)) (lf 7315234859) (lf 15906480269) (lf 3293443)) (node (node (lf 12013723795) (lf 917600) (lf 12013723795) (lf 12013723795)) (lf 102816619585683) (lf 14564352151) (lf 3473729)) (node (lf 102264984453258) (lf 94905178124558541550600218) (lf 15638225095) (lf 3391859)) (node (lf 1876137) (lf 43435608825863) (lf 134706483716307) (lf 95667980976156)))) (node (node (node (node (lf 1335431) (lf 548894) (lf 1335431) (lf 1335431)) (lf 6715398561535624495238) (lf 14027399367) (lf 2007225)) (node (node (lf 25840603750411) (lf 12482986042) (lf 25840603750411) (lf 25840603750411)) (lf 25841409253391) (lf 53331750412361) (lf 3244315)) (node (lf 30238650343447) (lf 16443220149) (lf 50033349713947) (lf 3490127)) (node (lf 86441664369572614550798350) (lf 68723839311925) (lf 129207851638955) (lf 3539325))) (node (node (node (lf 13355786375) (lf 524323) (lf 13355786375) (lf 13355786375)) (lf 15637815465) (lf 99740291179273090748661770) (lf 8255266907)) (node (node (lf 927837190414786694) (lf 16241279040) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416622125) (lf 114912656949392) (lf 3211559)) (node (lf 88520954929301) (lf 101717107957927) (lf 14832795804) (lf 3440993)) (node (lf 35736342732817) (lf 4228309039) (lf 130307833233580) (lf 9664225296))) (node (node (node (lf 1138699) (lf 16241279011) (lf 1138699) (lf 1138699)) (lf 129205167038635) (lf 5436448781) (lf 974959)) (node (node (lf 1812127763) (lf 133054732320846) (lf 1812127763) (lf 1812127763)) (lf 63225610018867) (lf 7852499029) (lf 3522871)) (node (lf 50029859659795) (lf 12416639157) (lf 13060808269526108487714) (lf 3506539)) (node (lf 1466531) (lf 630851) (lf 13577312605488242360368) (lf 10201096216))) (node (node (node (lf 13624500363) (lf 11677958190) (lf 13624500363) (lf 13624500363)) (lf 7315365933) (lf 44535523139599) (lf 3482023)) (node (node (lf 14161436819) (lf 917605) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 14497235094) (lf 3178821)) (node (lf 121506840682651) (lf 103916399583387) (lf 15571108038) (lf 3309941)) (node (lf 1026919682631073954) (lf 113812943986823) (lf 134156727894226) (lf 10469531676)))) (node (node (node (node (lf 89070240874630) (lf 827422) (lf 89070240874630) (lf 89070240874630)) (lf 2751782921) (lf 15638077641) (lf 1908953)) (node (node (lf 43433863667727) (lf 128655343566906) (lf 43433863667727) (lf 43433863667727)) (lf 91277957943850287122137102) (lf 62127843434513) (lf 3408159)) (node (lf 10268893319) (lf 65424767508531) (lf 104576584825607806998102042) (lf 3277139)) (node (lf 18144022470681) (lf 95509714816837451367415836) (lf 129207784521898) (lf 3441023))) (node (node (node (lf 11208417415) (lf 13825064995) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 129206375243915) (lf 68727732019293)) (node (node (lf 82209907429036952849072140) (lf 786499) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 12470512450370236071954) (lf 3309867)) (node (lf 6789122479188201341064) (lf 101167352135846) (lf 6510338079) (lf 3539297)) (node (lf 53328528744465) (lf 35738222010401) (lf 7584210991) (lf 128652524994576))) (node (node (node (lf 5033287691) (lf 100067235512366) (lf 5033287691) (lf 5033287691)) (lf 129204361715851) (lf 14832738507) (lf 909375)) (node (node (lf 5570256915) (lf 1876058) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 14295916693) (lf 3440955)) (node (lf 85231410240267290920763402) (lf 12416622745) (lf 827491) (lf 3285391)) (node (lf 368681) (lf 696397) (lf 64329148555347) (lf 10201374744))) (node (node (node (lf 86321394720907) (lf 113261912113206) (lf 86321394720907) (lf 86321394720907)) (lf 15906218155) (lf 100949364644900102929465414) (lf 3424519)) (node (node (lf 86321931657363) (lf 1015909) (lf 86321931657363) (lf 86321931657363)) (lf 3825639475) (lf 1777753) (lf 3293509)) (node (lf 121508719730837) (lf 103366643826842) (lf 15168225446) (lf 3252619)) (node (lf 10846892702916925472774) (lf 13893165191) (lf 2007157) (lf 10469810204)))) (node (node (node (node (lf 1543626759) (lf 16241279006) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 8560262142083443769480) (lf 134155989614776)) (node (node (lf 96216999387271) (lf 548928) (lf 96216999387271) (lf 96216999387271)) (lf 96218744414351) (lf 53331750363153) (lf 3522847)) (node (lf 819738705199775878) (lf 30239992635415) (lf 68725987057755) (lf 3359067)) (node (lf 18144022437905) (lf 103915929829532) (lf 68726792478797) (lf 83572547584016))) (node (node (node (lf 40133852209159) (lf 786467) (lf 40133852209159) (lf 40133852209159)) (lf 58827831894059) (lf 128656552321162) (lf 14020088513050675347548)) (node (node (lf 114910844559497) (lf 16241279043) (lf 114910844559497) (lf 114910844559497)) (lf 62126769446929) (lf 16309182611) (lf 3457327)) (node (lf 7969822190145161560200) (lf 100617260679318) (lf 53332555800657) (lf 3342691)) (node (lf 10805805208) (lf 11806208975238779502624) (lf 62129856946257) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 113261375242286) (lf 10403029131) (lf 10403029131)) (lf 8633913990596238000266) (lf 15906513101) (lf 3187075)) (node (node (lf 10403094675) (lf 1015898) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 14832803989) (lf 3326269)) (node (lf 837755303000948874) (lf 33539064487963) (lf 1876195) (lf 3457393)) (node (lf 1417379) (lf 1745101) (lf 111830139851395719213367378) (lf 10201563160))) (node (node (node (lf 112710479126669) (lf 15369420854) (lf 112710479126669) (lf 112710479126669)) (lf 15906349229) (lf 114363102478534) (lf 3178765)) (node (node (lf 117108525670547) (lf 15704490090) (lf 117108525670547) (lf 117108525670547)) (lf 7852204085) (lf 1777877) (lf 3342663)) (node (lf 8117414157133615939732) (lf 1548349) (lf 1908937) (lf 3449251)) (node (lf 11745435815) (lf 7047028807) (lf 13724936101521842143284) (lf 133051376877596))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12282355879) (lf 5973286921) (lf 205616661282870)) (node (node (lf 25840603766799) (lf 12482773050) (lf 25840603766799) (lf 25840603766799)) (lf 61026184060971) (lf 1712209) (lf 3424531)) (node (lf 1237015) (lf 16443154611) (lf 51133398278171) (lf 3408207)) (node (lf 17044242358287) (lf 68723570860085) (lf 109412288176133265261609002) (lf 3416479))) (node (node (node (lf 79187223900077411688054791) (lf 12215148598) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15637749927) (lf 58829174300683) (lf 8255332459)) (node (node (lf 783705509597364358) (lf 1876032) (lf 783705509597364358) (lf 783705509597364358)) (lf 96768768655502) (lf 114912791199944) (lf 3309861)) (node (lf 48932092846089) (lf 93696104730989123407855654) (lf 68725987057741) (lf 3318163)) (node (lf 53330676293663) (lf 4228341815) (lf 110016824868412175078228012) (lf 100065222246416))) (node (node (node (lf 110511187435657) (lf 15704809578) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664843) (lf 7315497035) (lf 1007735)) (node (node (lf 7674638256168252850312) (lf 15369617486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318323159184) (lf 6241853525) (lf 3309875)) (node (lf 50029859676187) (lf 35737953542169) (lf 12986944727638820388896) (lf 3359083)) (node (lf 811043) (lf 680003) (lf 13577312605488510992464) (lf 100065759117336))) (node (node (node (lf 13624270987) (lf 128654538260526) (lf 13624270987) (lf 13624270987)) (lf 4094042157) (lf 8707854109071898132620) (lf 3326211)) (node (node (lf 14161207443) (lf 16241279072) (lf 14161207443) (lf 14161207443)) (lf 133603213631667) (lf 14564253847) (lf 3506497)) (node (lf 1286173) (lf 94905178124557991190806554) (lf 15638225063) (lf 3424627)) (node (lf 1482925) (lf 1468213065706651654) (lf 134706483716275) (lf 100066027552796)))) (node (node (node (node (lf 1204363) (lf 13825064990) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 14564270279) (lf 16443580633)) (node (node (lf 43432789794827) (lf 12483035194) (lf 43432789794827) (lf 43432789794827)) (lf 61026049810447) (lf 62127843434569) (lf 3391773)) (node (lf 30238650327059) (lf 9002857885867424759956) (lf 104576584825608357357961290) (lf 3539279)) (node (lf 86441664369572614550765582) (lf 35738221912093) (lf 129758144512202) (lf 3359103))) (node (node (node (lf 10134610055) (lf 1335360) (lf 10134610055) (lf 10134610055)) (lf 15637881001) (lf 99740291233316286277107722) (lf 8255266875)) (node (node (lf 927837190347636870) (lf 1015872) (lf 927837190347636870) (lf 927837190347636870)) (lf 35737416622121) (lf 1728595) (lf 3162411)) (node (lf 84122774184073) (lf 101717107957911) (lf 14832730268) (lf 3473761)) (node (lf 53328528777233) (lf 4228309023) (lf 130307430383788) (lf 113259361976336))) (node (node (node (lf 1812045835) (lf 16241680498) (lf 1812045835) (lf 1812045835)) (lf 129204227498123) (lf 7315628109) (lf 974943)) (node (node (lf 3422740499) (lf 13825441870) (lf 3422740499) (lf 3422740499)) (lf 32439284424723) (lf 14564368595) (lf 3277113)) (node (lf 32437673615371) (lf 101717107875993) (lf 16309379299) (lf 3539307)) (node (lf 1859747) (lf 696387) (lf 1990771) (lf 113259898847256))) (node (node (node (lf 7453250302387237781643) (lf 102266795671606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234829) (lf 61028331806735) (lf 3514795)) (node (node (lf 7748434236364146507923) (lf 1876080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929043885775664726162) (lf 118761350283414) (lf 3195205)) (node (lf 121506572230805) (lf 102816351084699) (lf 15571108006) (lf 3342709)) (node (lf 1368103) (lf 1646791) (lf 134156727894194) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 1875998) (lf 1105927) (lf 1105927)) (lf 7046766631) (lf 14027399305) (lf 1908921)) (node (node (lf 81605370723237347941498886) (lf 12483166266) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 91277957943849737030778894) (lf 62128917192781) (lf 3440927)) (node (lf 12282175639) (lf 31339772698647) (lf 1810525) (lf 3342675)) (node (lf 18144022470673) (lf 103916399665309) (lf 1941613) (lf 3473791))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 32438747504683) (lf 129206509461643) (lf 68727329366109)) (node (node (lf 82209907429036952849072136) (lf 1876035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446957) (lf 16309199059) (lf 3326251)) (node (lf 7969714099905612644488) (lf 101167352135830) (lf 6376087631) (lf 3162467)) (node (lf 53330676293657) (lf 35738221944865) (lf 7449960527) (lf 9664593936))) (node (node (node (lf 2885902347) (lf 102266258800686) (lf 2885902347) (lf 2885902347)) (lf 129205167022219) (lf 15906480331) (lf 778303)) (node (node (lf 5570453523) (lf 15704342618) (lf 5570453523) (lf 5570453523)) (lf 92487031319405306755432466) (lf 14832836821) (lf 3506491)) (node (lf 85232590957988797898440714) (lf 12416524441) (lf 860261) (lf 3375473)) (node (lf 434217) (lf 11953940565911115726914) (lf 64329148424243) (lf 128653061865496))) (node (node (node (lf 95117487743115) (lf 12214550582) (lf 95117487743115) (lf 95117487743115)) (lf 12685025453) (lf 100949364644900102929465358) (lf 3178761)) (node (node (lf 99516071190675) (lf 1876092) (lf 99516071190675) (lf 99516071190675)) (lf 4094074931) (lf 53332287332377) (lf 3342661)) (node (lf 121508719730829) (lf 103366643761306) (lf 1908841) (lf 3277175)) (node (lf 10846928731713944436742) (lf 1630343) (lf 68727329415253) (lf 15369207836)))) (node (node (node (node (lf 2617368583) (lf 1015838) (lf 2617368583) (lf 2617368583)) (lf 7046766601) (lf 1663051) (lf 8389615731)) (node (node (lf 113809185431687) (lf 13825065024) (lf 113809185431687) (lf 113809185431687)) (lf 792729753094504590) (lf 62128917192721) (lf 3178789)) (node (lf 1253401) (lf 65424633258023) (lf 53332555816989) (lf 3391835)) (node (lf 35736342749209) (lf 4362592315) (lf 68726792478765) (lf 85771570872336))) (node (node (node (lf 9740205152083657170950) (lf 1335392) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90067113590792198824411146) (lf 128656686538890) (lf 14020088513050675347516)) (node (node (lf 6493974569610265067656) (lf 1015875) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 91882494582086001678942224) (lf 133055135768722) (lf 3506479)) (node (lf 1269787) (lf 1515577) (lf 12986944728738600517712) (lf 3178857)) (node (lf 10805772432) (lf 11806208975238511067168) (lf 62129856946225) (lf 10200793112))) (node (node (node (lf 11476770955) (lf 11677679662) (lf 11476770955) (lf 11476770955)) (lf 1417261) (lf 14027432077) (lf 3195139)) (node (node (lf 12013707411) (lf 827488) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 16443416725) (lf 3350935)) (node (lf 85772310036618) (lf 33539064422427) (lf 1908965) (lf 3482023)) (node (lf 1482915) (lf 1876173) (lf 111830139851395719213367346) (lf 10469228572))) (node (node (node (lf 1171471) (lf 128655075131446) (lf 1171471) (lf 1171471)) (lf 15906218125) (lf 936862535504150670) (lf 3244303)) (node (node (lf 99516339658901) (lf 16241279088) (lf 99516339658901) (lf 99516339658901)) (lf 7852236853) (lf 14564368537) (lf 3424585)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 1908905) (lf 3187075)) (node (lf 100616656707719) (lf 4899528713) (lf 16443662549) (lf 10469998620))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2162482c5590b4d 0x1eaa483c2b5057a 0x241e48387a50566 0x12442d9853308e9) (w 0x242e20983e09213 0x1a4a486c0870525 0x2446370890f8f22 0x1e4437049138316)) (q (w 0x245e03280a6922b 0x28448cc4a30901 0x1ba633886e89237 0x1a6c1df866f0dcd) (w 0x247e0a9888e923b 0xf82490c54f0ad9 0x1e4435c49238a06 0xe8c1d08854924b))) (q (q (w 0x69c29a8544924f 0x24ae48787289253 0x1e3c32c492d831e 0x1e44394492f8ce6) (w 0x1ca43c8878e9263 0x151449ac6591267 0x1b463c886d0926f 0x24e640d849f0f41)) (q (w 0x120a49dc9150d71 0x114c485493d805e 0x1d5a4a0c483127f 0x25163c789438f22) (w 0x129625184a507c1 0x1a724a3c46707c1 0x1dd43a849498ce2 0x169e1eb85a70de2)))) (q (q (q (w 0x1d84341c7330d05 0x253612982a89297 0x1d5a4a7c2e7066d 0xacc1df4951924a) (w 0x236428f87fa92a7 0x1e663cc865892ab 0x1a7432c86710f35 0x1af43af86988d3b)) (q (w 0x2566083833692af 0x6d624f81b50a89 0x256e43883af1015 0x2576316862f1119) (w 0x69c4afc1530319 0x25064a0848492c3 0x258e29885351021 0x258c46885391025))) (q (q (w 0x259611e829292c7 0x259e0d381a30f65 0x25a61d1839f10ad 0x524b5c2090ae5) (w 0x1b124b6c1cd05d6 0x76416a869f0efe 0x1b161c283b885ab 0x63a4b7c9570319)) (q (w 0x25c61d781a1021a 0x1b824b9c30105d9 0xeec1b089758da2 0x24fa4bbc1a7070a) (w 0x81c2b74979899e 0xef4488818e92f7 0x1e1c395497d874a 0x19cc3c1497f8f0a))))) (q (q (q (q (w 0x260e1cf83bc9303 0x1b9c4c2c7330e61 0x1c2a4c4c543130f 0x1ccc386470b8ebe) (w 0x1b2a4c5c6bf0e1b 0x2604349466b8cd6 0x263649585428d97 0x263e3c287870dc5)) (q (w 0x1ca44c8c7910e39 0x2234311889a9327 0x265e33786d6932b 0x1a544ccc7870da5) (w 0x265e4cb87229337 0x56c41dc83b0029 0x1e0a4cec88d02b2 0x26241de499f9322))) (q (q (w 0x268e42980149343 0x52417c82f0029 0x20ac00a483f907e 0xf5c33486f69057) (w 0xfc423e49a58d52 0x1e563ca8658934f 0x1af2491c4ff1245 0x1b9414a86bd8cda)) (q (w 0x19cc35c82949353 0x58c00781608d73 0x58e3c886c882c3 0xb241b146c98dc2) (w 0x1a4e4a186929357 0x1d8a335c66b0d2d 0x202a4d6c5cd0ce2 0x524d7c39f0756)))) (q (q (q (w 0x19c43604827904e 0x26ce103833c9363 0x1a6a4dac7870f09 0x1cc42a1469b8cde) (w 0x187c320466f8cde 0x26e637683d6936f 0x214e47b885303d9 0x26ee40d85b3101d)) (q (w 0x26f645585b3113d 0x19a60ec86690d51 0xbee1eb82fb0dee 0x944354c0a30551) (w 0x5403182a8937f 0xddc1b980e9065a 0xe8440349c1848a 0x27162b185ee9387))) (q (q (w 0x1a41b949c78aba 0x261c1de49c986ea 0x7240e6833c9397 0x273e12982a0939b) (w 0x164a4e8c3ad10b1 0x260438249d384a6 0x27562a785909303 0x1c124ebc9a90779)) (q (w 0x276e39489d98f22 0x1e1c38f49dd88f2 0x27862a785f293bf 0x1a624f1c3f10905) (w 0x19c05349e58e16 0x235a4f3c48308fa 0x25764ae88950c62 0x27a640283ab10ad)))))) (q (q (q (q (q (w 0x27a41d883a91011 0x206c2d8881893d7 0x27be103857293db 0x20624f8c2070551) (w 0x1ffa4f9c80f0b6e 0x1e3a4fac3850706 0x27de32c83bd122a 0x27e63fe83831131)) (q (w 0x26fe40489bf0029 0x27ee3f2839310d9 0x27f63fc839311f9 0x27fe40583a31009) (w 0x27fc1d283b110b1 0xe9448e818e93ff 0x280e41180149403 0x524e6c9cd0029))) (q (q (w 0xc140824837906e 0x1fcc0a388d0940b 0x15742b185ec940f 0x282e12882a49413) (w 0x255c0c74a0d8146 0x13b2507c3b1052a 0x284e27f8a118972 0x1d7250ac69d031d)) (q (w 0x16e44344a178cda 0x16c44334a1991f2 0x154250cca190b6a 0x234250dc06b0b26) (w 0x28763f988e90a42 0x287e139827d0b25 0x28862b0845d0b5d 0xf6c511c3dd0959)))) (q (q (q (w 0x289e3c88746944b 0xd92514c3f50905 0xefa515c38b047a 0x26a41df4a2d8562) (w 0x1d9e3be8766945f 0x28c602f8065017d 0xdd2519c9150e8d 0x263c1dd4a3585ca)) (q (w 0x28e65138782946f 0x28ee180830906e9 0x28f61dd897506c5 0x1a7c51fc77f0cb5) (w 0x1d92520c1d9000e 0x8f414b47658f0e 0xa4c49d83bc9487 0x197432d8006948b))) (q (q (w 0x19cc3a385868cb7 0x1d1e4da87588cbb 0x972523c0370905 0x1e1c35d425d84e2) (w 0x25d41b246d38da6 0x292e1a2886e9493 0x227a338c6710db1 0x1b443c146d9870a)) (q (w 0x1a40358594949b 0x1940338594949f 0x1c164a1870494a3 0x19b437249438b9a) (w 0x294e12982a48cdb 0x178a336c66d0eb9 0x1d7c3a5475d85a2 0x9cc13b82a494ab))))) (q (q (q (q (w 0x296611082a494af 0x1d2252dc2d106c5 0x19c41b047498f0e 0x25464a8829294bb) (w 0x1c4e376877f0e25 0x1bb4380c77f0e01 0x1eda215c3d70856 0xacc52fc8690562)) (q (w 0x241c52f4a618502 0x298e2cc864294bf 0x172a532c3f109e5 0xfc42424a678b32) (w 0x29ae1c587ea94d3 0x29b601a803909e5 0xb1a537c4d707c1 0x25e42784a7183ce))) (q (q (w 0x29ce1f984f292f3 0xf8253ac5931151 0x29542c44a7789a2 0x29ee4a885ca94f3) (w 0x52360c9ad0d81 0x1e0c32147c38f86 0x1bb2339c673135b 0x1bb61eb8007147e)) (q (w 0x28fe16582cf1481 0xcf20edc1db0029 0xb9c1bd4a7d85ce 0x26964d281d894ff) (w 0x2a0642a83450f89 0x14ba541c9cb0a81 0x1512296c52d07ba 0x1ac242452f893e)))) (q (q (q (w 0x2a1e3998760950b 0x30a544c4db0bd9 0x2692545c45b08c6 0x24ac2a0426f84de) (w 0xb9c2f94a8d8316 0x2a463c38694951f 0x1e4a49ac9350a81 0x19642878a9393be)) (q (w 0x2a5e298851d152b 0x1bb621084250dd9 0x2a6620a840d0ae5 0x2a6e194866b031d) (w 0x196254ec3930775 0x19cc38e4a9f924e 0x139c27046738a1e 0x16642c244e189d2))) (q (q (w 0x12a550c6210b62 0x62a016c02d0822 0x2212208c1530756 0x1c7a551c871070a) (w 0x144c208871f9522 0x51c2894a9182a6 0x1c82552c62d0846 0x162c287874b0ebe)) (q (w 0x91c0f6474b8846 0x2a9e10481fd002a 0x2aa6183830d06e5 0x62a555c92b0a89) (w 0x12a556c3ab028a 0xa606480c50052 0x2abe311851d0a25 0x120252cca590551))))))) (q (q (q (q (q (q (w 0x1502558c06b00c6 0x2ad62888ab39326 0x17ba543ca870e61 0xd1c27d4ab785ce) (w 0x1e143c386e30776 0x1c6c0ec838d0c86 0x1bbc39387810d4e 0x190a55cc3d70dea)) (q (w 0x201255dc543076e 0x188c42f4abd834e 0x2b061be8376957f 0x171a555caab0315) (w 0x1d40374ac38922 0x2b1e2488868958b 0x1962564c1a10f89 0x17fc2f64acb8f26))) (q (q (w 0x2b3e28e8934959b 0x18fa37bc6f707ad 0x153c5664ad18f06 0x2b3e3118ace95a7) (w 0x172a56ac98f0c85 0x1ca43ab87831576 0x1e3c498853e9577 0x2b5e12b896c9263)) (q (w 0x2b66176800f04b1 0xd9c56dc6710f35 0x29343214add8cb2 0x1b3637586cc949b) (w 0x2b7e32c83290f36 0x2b86275803709d9 0x2b8e240803308f9 0x14fa572c38b06c5)))) (q (q (q (w 0xcaa573c5c7150e 0x3143d24ae98d9a 0x1fc05981930556 0x150c495818c8167) (w 0x2bb624885ca95d7 0xe41008ad715b1 0x7b42bf856d0ade 0x17b42f98595060e)) (q (w 0xf8422b85a90a9e 0x2b4e432882315a6 0x29361c28a4d06c1 0x25a256cc9930a85) (w 0x251432c496985ce 0x2bbe114833a928b 0x17bc30e832d12e5 0x5431e82570bea))) (q (q (w 0x1ccc1fb84e30f16 0x15dc398856d0ade 0x21742488ae70a7e 0x165443689a70a3a) (w 0xf8442f845708ba 0x219441184b7097a 0x19342a78ad30b2e 0xcda573c64f0c8e)) (q (w 0x2b9c4344af181ce 0x86c2648ab895cf 0x172c31e8405056e 0x1ccc3b0878b0b8e) (w 0x193432885430e62 0x216455e864f0c8e 0x11744d3885d0922 0x12dc1f0844108ae))))) (q (q (q (q (w 0x2194431882110b6 0x1cc628e8ad30b2e 0x18041f085a903d9 0x1cc443645a989a6) (w 0x218442f886915ce 0x2ae6100856e8e63 0xb742f74ae78afe 0x1bc41eb4af38c02)) (q (w 0x16cc1f8885c8de3 0x1e1c42c8793153e 0x15fc57387850ada 0x165c2fa85a90c7a) (w 0x147429886230a9e 0x208c4328ad310da 0x2a7c4b486588b53 0x216455d87910f1e))) (q (q (w 0x269c42e85b30922 0x165c1f0845708ba 0x21b428e85310c46 0x16a42f784b710ca) (w 0x2b4c39888690a9e 0x18f22d4c85f10c2 0x15d2398c5c70e8e 0x15dc2e3478587ea)) (q (w 0x1e460a988048f1f 0x44c3c9cac91009 0xcda4b4c823002a 0x54c1b346138c26) (w 0x2aee0a98512953f 0x196237ac6f507ad 0x17b2564c6230a72 0x18042f84ad38a92)))) (q (q (q (w 0x24c6498865895eb 0x22423b89db0a85 0x1c4e38983d695ef 0x1c8a57cc9dd0a89) (w 0x2b6c32c47238e66 0x1c7648a871c8e67 0x16442c7806d0875 0x1cce39983628877)) (q (w 0x147456489330a85 0x19645498510922b 0x2a4e07280149267 0x13b2564c3f109d5) (w 0x18242b78a6d1526 0x208c2f985ed0c16 0x27542a7858f00da 0x2240c648238b52))) (q (q (w 0x2b6e1a283be9527 0xbc2502c0df1409 0x72410642f1839a 0x180e2b18602841b) (w 0xbba2a8c1cf0aa1 0x72c12c42ef839a 0x96e0e5825a84b3 0x16ba176c1cd05d9)) (q (w 0x15842d545af8ac2 0x16b62b085ac8b57 0x9724b9c1cd12e5 0x70c120425d8396) (w 0xf9e1e183e68483 0x10b2217c3c5085d 0x70c121442d878a 0x15ee2ab857a8487)))))) (q (q (q (q (q (w 0x17ea2fec55b0bf9 0x71416b45fb8ab6 0x16962ac85a485af 0x8fa25ac3c70969) (w 0x7040fb423f8386 0x7d60e081f483ef 0x152a2a6c1c70a99 0x14d44b8454b838e)) (q (w 0x284e0898a1292e3 0x2aba208c5390821 0xe7c3624aaf8a62 0x258629a89608d8b) (w 0x28aa16ac1c505a9 0x188c54b4a2b8c4a 0x2a9e0e58aa6952f 0x25da548c6311521))) (q (q (w 0x200c4df4977874a 0x286e0e78a1a937f 0x1bb254dc3af1535 0x188c33946ed878a) (w 0x2b3e2988ace8ce7 0x2ad2555c5351555 0x7744e04ab58a62 0x245629a89149383)) (q (w 0x1a332c665000d 0x197c00346678cce 0x198633080068cbf 0x9a003c663000d) (w 0x1a1c06c40278cea 0x198e34f81d881b3 0x76233ac6a103b1 0x1a940ec46878d46)))) (q (q (q (w 0x76635381d88d3f 0xf5a350c6ef07ad 0x1bfc20543d78de6 0x1a8e3bb86068817) (w 0x181a352c7730c0d 0x1dec30346a78ef2 0x181e3b886068ddf 0x1962379c79b0cb1)) (q (w 0x1e1c34746598f2e 0x9e3be80268d1f 0x102a06cc77d01b1 0x1d7c340440b8efa) (w 0x1a1637586848d03 0x1a42345c6eb0d15 0x1dfc39b46918dd6 0x1be63bf86f88dd7))) (q (q (w 0x1aba355c77f0d55 0x1dfc30346af8efe 0x1bfe3c087388c0f 0x1c0a358c7810d61) (w 0x1e0432f47038f02 0x19d63c086748cbf 0x1982350c7810d41 0x1dd434346618eea)) (q (w 0x1bc63ba86f08d0f 0x1a7a003c755000d 0x1d541eb469f8eaa 0x1996393866487af) (w 0x19ea37ac7270de9 0x1b7c35b467b8dbe 0x1b7636f86dc8d6f 0x52333c6df0ccd))))) (q (q (q (q (w 0x77c00a41c98392 0x73e0e7801483bf 0x520e5c1cb0029 0x77400a41cd839a) (w 0x1b7e419801483bb 0x52393c8430029 0x213c00a47379006 0x1d5642580148e73)) (q (w 0x523afc7e30029 0x340f64015908e 0x4600881ec801b 0x1532009c01303d9) (w 0xf242a541ed8792 0x7b62aa81ec8a97 0x15422a5c5550a95 0xeac4b0454d8aba))) (q (q (w 0xea61d48a2a8aa3 0x25da3b8c5391521 0x1a450d47738c4a 0x1dde10582ec8eeb) (w 0x2b923bcc9df0e0d 0xcbc4b941498292 0x4400681cc8ef7 0xdd4139825a8efb)) (q (w 0x24bc370477f86f6 0x1e1e4a285ca8f03 0x172a3cbc35f0b11 0x1994363479b8cda) (w 0x1f8e2688a888d8f 0x200e2f784d30be5 0x11ec419c9e50319 0x11f4033843c9087)))) (q (q (q (w 0x295432c48478906 0x219c4348a191542 0x213e1c886689097 0x260a4b0c99f0a25) (w 0x2a924b9c3850cda 0x12bc56949778a42 0x28ae50b85ca9437 0x190a544cad50779)) (q (w 0x19412d4a9186fa 0x1e6e3cd83bc954b 0x2b4e2e587470c7d 0x280a56ac781077d) (w 0x2b960088013001a 0x11da57dc4af0be1 0x20ce04484951066 0x280a3c3c5990f0d))) (q (q (w 0x13ca57ec1190236 0x1a6c0c54aff87ee 0x1d9c3844b018f32 0x1bb625986ec8e13) (w 0x14dc31485110a26 0x177c38484769607 0x2c1637483ba8e13 0x11d2583c7830c81)) (q (w 0x1664211863d1302 0x108c33949818b66 0x1c2c23d46738b32 0x2c2e2eb86409613) (w 0x13c2586c18b1009 0xc40e44b0f820e 0x256616489589623 0x2c4e2d286f50ea5)))))))) (q (q (q (q (q (q (q (w 0x269258ac0671405 0x171a4d2c5a30b42 0x16642e34945928a 0x5263388148962f) (w 0x173258cc4af09d9 0x144258dc3bf0cda 0x40a58ec1470a42 0x2c7e0c1817f01ba)) (q (w 0x2012590c03309e5 0xf4c25a4b238342 0x2b964328ae4964b 0x2a52389c7130969) (w 0xf9a54ac5b70846 0x261429f4b278042 0x16cc24889309653 0x163c20f850e9263))) (q (q (w 0x2cae411854f095e 0x18f2596c1b70775 0x12bc2754b2f8b32 0x24242878b3187c6) (w 0x13ac07384be9667 0x745814b3589e2 0x1d442d24b03831a 0x54c58184108b4b)) (q (w 0x2c0e1f7856c8ea3 0x11d259bc3d90875 0x2caa593c477164e 0x2c9a59bc54f166e) (w 0x1c5437d84b507a6 0x8406a80070cbe 0x11dc289850f00a2 0x1ca44ec899108ea)))) (q (q (q (w 0x153c2c7465f8a7e 0x2cee08b84f09673 0x1126224844508e9 0x11e423a8055085d) (w 0x25a408a8792885f 0x25a608d8afe8f27 0x150259ec6690e89 0x2d063208b3f92fe)) (q (w 0x16ba5a1c9870a81 0x16542d4827507b2 0x10ea5a2c54f1672 0x2d1e2a78b3908aa) (w 0xbba5a4c3f709e1 0xdec1bb8b4b8606 0x2d3e4c6818a969b 0xdda5a8c6e1077d))) (q (q (w 0x2d5612b8b5382b6 0x1e061c287811305 0x2d5e24585a10b8d 0x2d661ed840d1669) (w 0x2d6e1ed83ef1669 0xcd258cc1071631 0x279423b4b5d85ce 0x2d8658c851096bf)) (q (w 0x9025b1c6690edd 0x15ca5b2c6870d66 0x19bc3cc4b678c2a 0x2da638285ca8cdf) (w 0x8325b5c97f0c85 0x2db62b7856d0072 0xcf419d830105e1 0x140427e83e096df))))) (q (q (q (q (w 0x2dce2be856c96e3 0x2d22581c57d1605 0x116c4854b758236 0x48c0c744d789ae) (w 0xe141dd490b816e 0x2de61c2898296ef 0xdcc1bb80e905dd 0x21644838b7896f7)) (q (w 0x2dfe2e2864296fb 0x2e0633186af047d 0x17763ca87670bb9 0x18725c1c5770ad9) (w 0x13c419d84d30ad2 0x2e1608b835309da 0x30c42b8b55015d 0x241c1c289fb0096))) (q (q (w 0x78413e827904fe 0x165c2d785cb0c86 0x2e1e42c886910da 0x48423884f90815) (w 0x2abc1dd86430b86 0x2de420885510ea2 0x1cb43148153070a 0x264439a89490dd2)) (q (w 0x150c39589b50e52 0x280a090c51d0922 0x14445aa813f146a 0x190c2e9837d13f6) (w 0x215443686290c7a 0x2d840c545c38c0a 0x13ac1f189088ea3 0x3ba4fdc4af0a1a)))) (q (q (q (w 0x12e407e811905ca 0x215c2c982571406 0x2e143e28b870242 0x21941f084a70982) (w 0x285c234882110c6 0x2d6c39589b50e5e 0x51c3f2813f16ea 0x1d444fd850f083e)) (q (w 0x24bc3028855100a 0x276439a89490b66 0x1ca44c8886b0c52 0x147443484910a86) (w 0x216455e885f10da 0xb9419e40fd90c2 0x95c50181190243 0x165c2c785930ad6))) (q (q (w 0xf7442b8b350b86 0x143c20f80fd02a6 0x2dd4402875113f6 0x24bc4da860510aa) (w 0x1cac4a489d91322 0x2af42a187350e52 0x21a442c85b30922 0x21b428e886b0c52)) (q (w 0x180a07ec86110be 0x11409d45c3861a 0x1f962d988688ea3 0x16424b9c9730b99) (w 0x175439849fb8a92 0x21a442584910b32 0x147454a84230b6e 0x219c435885f0c52)))))) (q (q (q (q (q (w 0x289c55045d58aee 0x171c39887570ba2 0x175443484910b32 0x16dc43586290aee) (w 0x217c28e88670846 0x19642e885848bab 0x2424383870b0e92 0x16642b683e31302)) (q (w 0x14742ea88690922 0x1534435862910da 0x3f443384230b6e 0x1bb207ec86110be) (w 0x24c443445d58962 0x3f427a886b0c52 0x3ca376c85f0a3a 0x614095812905f2))) (q (q (w 0x3ce0838805028e 0xcea094c1071619 0xffc079412b8ace 0x13cc4db86891372) (w 0x12c425980070cb6 0x8402884af0ba6 0x11dc557850f07c6 0x27644c889b508ea)) (q (w 0x1cd4394872b0d16 0x208442d88630a7e 0x21ac326851d0c52 0x15e4205400789ea) (w 0x1bc4343803d07ca 0xe1c12086b30cc2 0x18f44db83670b46 0x12c425985d90a1a)))) (q (q (q (w 0x208442d88630ba6 0xf621284230c52 0x1442079c3851505 0x1104314803d0f22) (w 0x14143e2886516e2 0x1cd4338872d10d6 0x1cac4da87291322 0x13d442f851d0a7e)) (q (w 0x15ac2c7403d81fa 0x4a42cb833b09e6 0x12bc2e9850d0c7a 0x107c30288550c52) (w 0x80416c8ae48253 0x93457e833b066e 0x165c548418584ae 0x4fc0c2859306ee))) (q (q (w 0x6dc42b81290a22 0x18644348859007a 0x264439a89490c52 0x14fc39589b50e52) (w 0x108c433841f09ea 0x181442a8ac7000e 0x110428287c50a3a 0x1bb4432886b16e2)) (q (w 0x4aa003c85f01fa 0x1c436403d8c36 0x184c2f7400790c2 0x1734059854281fb) (w 0x1c2c50b872b08ee 0x1c844ef845908a6 0x2cac248841f0876 0x15f44348b450b52))))) (q (q (q (q (w 0x191c32684690a9e 0x1c2bb886d0a3a 0x4a651b86408167 0x24841f785a9166d) (w 0x2af42a187291322 0x1244323800708d2 0x1474059886910b2 0x2ce430885f10da)) (q (w 0x208442d8ac70cbd 0x1c2e786470c9a 0x219c27a851d0846 0x4ae0db80f2800f) (w 0x2cc430800710d9 0x27644c88b32800f 0x2af42a1872907cb 0x191c43488590922))) (q (q (w 0x21b428e88670846 0x1e0598861000e 0x2ce2fd83d30af5 0x15121e9c10d0315) (w 0xb9c1ba43ff930a 0x1e003885e8817 0x17c2212c491162d 0x150a286c60105c2)) (q (w 0x21a442c8491157a 0x188c003892f0e52 0x21b43f288610a3a 0x153c581400790be) (w 0x2dc421889a68af3 0xfc42b6461390ca 0x1a26003885d0cbf 0x164c095818510ad)))) (q (q (q (w 0x128c22e87c5120e 0x2dc428286130862 0x181434488550a9a 0x21ac003885d10ca) (w 0x2a02095c85909ea 0x164c1df8857030a 0x128c22e890716fa 0xfc421886e908fa)) (q (w 0x2b3c2a08a190e6a 0x21945b88505157a 0x21a427a800710ba 0x217c434812b10b2) (w 0x218430a861910da 0x61613a82588257 0xafe15f86750d85 0x184e1f9893d09e1))) (q (q (w 0x280a344c09b0909 0x2b62345c09f0136 0x107c21b850f0f26 0x12e4512868b090a) (w 0xfc42578b3509e2 0x21ac31488611592 0x1c0421646b3890e 0x2c54241442d9372)) (q (w 0x1b0e1f889a70c26 0x166432f8a170f1d 0x219c2a68a190e5e 0x1b0c24386b30a86) (w 0x2b241f88b350972 0x217455e885f10c2 0x21a40958861000e 0xdd2095c86d10b2))))))) (q (q (q (q (q (q (w 0x2a1c2e546b3861a 0x17e416685de8ddb 0x1b0c07384f0859b 0x2cd2361cac907e2) (w 0x1202380c3db07d2 0x10dc2ca872d80ca 0x3e607c80ee8e63 0x1e3e15b82bb0cd1)) (q (w 0x217c2bc85a91655 0x1ca44c8812b0b53 0x12023c8c86d157e 0x12ec1f04793883e) (w 0xfac50184bb9046 0x1a2a3f2c86507ea 0x2484241857d0976 0x2d1439884310fca))) (q (q (w 0x127c3d288650a9e 0x21743c8853f090e 0x21a40958861000e 0x2a8450d850e8977) (w 0x1dbc05947318c42 0x86c13386690e8a 0x2ce17f85c70b96 0x269c20f873110bd)) (q (w 0x208443180b3090e 0x1ca451389910b9e 0x17d4321872f142e 0x166439589b50c7a) (w 0x217443380b38c42 0x1f12398c86d000e 0x1e4659186c30a0a 0x1db637a876d0bf5)))) (q (q (q (w 0x121c003879110b9 0x286439885410a7e 0x21a409588610976 0x219c55f85a88977) (w 0x2ce39489910166 0x21a22d4cabf10d9 0x1c42e886d0166 0x12bc2be88228167)) (q (w 0x217c3f2850f1242 0x2d1420f8431086e 0x1ca44c880b31432 0x2ce003885d0b52) (w 0x121c2a18abd10b1 0x1c42e80b30d86 0x2d8c2fd400789ea 0xbfc264876c8167))) (q (q (w 0x16a621b848085ff 0x1b0e25e811909d9 0x18f2398c4b71599 0x218217fc64305fe) (w 0x1e25d812b000e 0x11f2095c4311231 0x12f427644bb8862 0x1e9618182ec8f23)) (q (w 0x15123e2c45514ed 0x20862e387e5950e 0x217a411c20b0f09 0x1c430886d0a3a) (w 0x212e26784be800f 0xfc427880e71591 0x3ac0718a6490af 0xfae1f58b7290c3))))) (q (q (q (q (w 0x14bc431ca870b99 0x25b41ba4865893e 0x21a64cb836490cf 0xd92436c10d1535) (w 0x2dac2a049198ce2 0x1bb4297493d8a52 0x192c56946ed893e 0x8d42c349818caa)) (q (w 0x280e2bb85cc932f 0x286e01a80e70391 0x13c251ac209054d 0x1abc1214a3787e6) (w 0xdf41bb886e94ef 0x3ce28e80f29503 0x2a0a548c2550b25 0x2a6e55188850a3a))) (q (q (w 0xbea551c25106ed 0x864134844d0996 0x201a0b4c16b02d2 0x2de45404269834e) (w 0x14a454142fb877a 0xf8c57c444d8726 0x14cc27684f309ea 0x2a06129837a8997)) (q (w 0x262628e898916f1 0x10f255ec54f0b29 0x190a55fc4850946 0x133c4a04ac78716) (w 0x2b3653983f309e2 0x298a533c5b114cd 0x19b45334a638c42 0x130c2e9871295a7)))) (q (q (q (w 0x2abc2878641029a 0x1b8c4c8892f136a 0xe941de8a830dc2 0x199a572c51d0a6a) (w 0x190257cc14b029e 0x2bf61c683bb05fa 0x2c3615682af0cc5 0xe143128a4916f1)) (q (w 0x190c2de8ae49493 0xddc371837d136a 0x188c43d887305f6 0x126c1348807074a) (w 0x42c27d4ae5892e 0x94c42a8091031e 0x1a8432d871b15ca 0x534261886f1372))) (q (q (w 0x144c287815102a6 0x2094439869b0e46 0xe94311853510f6 0x125c24d8269100e) (w 0x1b3c27b834a95cb 0x84c0ec869f0dea 0x94c42a85b50522 0x2bf41c8886f046a)) (q (w 0xef45bc83bf05f6 0x2b9437386bf0f16 0x188c43d882510e6 0x126c1348807074a) (w 0x244520434b892e 0x16d414882930426 0x144c42a8151029a 0x264411a8253077e)))))) (q (q (q (q (q (w 0x21bc1bb86e91362 0xe341c887350e52 0x2a0c2a08a9b06fa 0x14d443d882510e6) (w 0x9a440383a50c46 0x84c20289a48d9f 0x16d414885cd0b96 0x8d412984c310aa)) (q (w 0xefc17d8afd0a1e 0x26c44c88a17136a 0x1cbc395886f0dd2 0x150c4c487350e52) (w 0x209443986cf0696 0xe94311853510f6 0x2aea17dc269100e 0x284152434b8c62))) (q (q (w 0x1e9c0508a528d9f 0xaac15982bd10aa 0x2214557813f05f6 0xd2c437888110e2) (w 0x201c29a87291322 0x199217dc877083e 0x7624d2c14d02a2 0x246a54dc2ad055e)) (q (w 0xc0c1bd491b8862 0x444134abb86ee 0x2dc2572c87d0026 0xbec29f4b1590fa) (w 0x21fc2d888809647 0x2b960068ae49657 0x17b2599c5491705 0xbea26cc4d9099e)))) (q (q (q (w 0x21e4442852f0a3a 0x21dc23e865309ea 0x21e217dc8811656 0xbee40382fb034a) (w 0x11f642a85b51101 0x120c17d87a70142 0x2cde2d9888085f7 0xbee17d8b4590ea)) (q (w 0xdda5adc09d054d 0xac44c44b6184a6 0x153c26c4b638372 0x257c03f894096d7) (w 0x1cd44e9894910de 0x16d40d2852f10aa 0x117425188810f4e 0x13d443e83e1127e))) (q (q (w 0xbec28086530caa 0x24fe4038b3710ea 0x121423e80a10959 0x13d428e8b2288fb) (w 0xf7423e88850ca6 0x121c2808879127e 0x21dc59b887505f6 0x28c24242fb9656)) (q (w 0xbee1f882fa88fb 0x976153825d0551 0x15ba17dc2fb1689 0x114c21e465383fa) (w 0x15044c9850e887b 0x2c8e4ed8476927f 0x2b923c0c6250f01 0xbac1ba4ae590fa))))) (q (q (q (q (w 0x2cde0ac817c9657 0xb25b9c3a50f31 0xb606080c50456 0x60a07dc0fb166d) (w 0xa206ec17f01ba 0xa606482310836 0x2cde17086010bdd 0xdca5bac1fd0541)) (q (w 0x6325bec37701d2 0x13c25c1c1470a72 0x1f4a5c2c33b0c32 0x1f7a5c3c3450a0a) (w 0x27c24141af835e 0x7bc14a4b8987e6 0x13ac50d84f09717 0x1b063608294971b))) (q (q (w 0x2546533823d12a1 0x9dc5c7c3030739 0x2e4e42584f09723 0xbb25cac0e50399) (w 0x2e5e2f985ed060e 0x120a21ec43d0905 0x98c520497992f2 0x2e661288b4c9483)) (q (w 0x2b4e15e8ad316f1 0xaa25cdc2070675 0x8325cec1cb0392 0x2e7e2b68575044e) (w 0x260a5d0c1b70fa1 0x21e20d6c383035a 0x133c2784b87970e 0x23921f9c3f314e6)))) (q (q (q (w 0x1b4c1b044cf8566 0x16540c2858e8da7 0x2e8e1f88574830b 0x2e7a5d2c3ef07c1) (w 0x2a1c2a34ba787e2 0xad43d4454794ce 0x107c2cb85929753 0x1abe35786629757)) (q (w 0xa422f0c7650bc1 0xb441934bad9362 0x15742af865e975f 0x2b6e1598ada9763) (w 0xfc4534897914c9 0x24ee49d829092f3 0x16ba5d9c3f10ae5 0xcc2ba4bb584fa))) (q (q (w 0xfbc2784bb78062 0x2eee01b85749773 0x17c23c9c4870f25 0xe1c1b04bbd81ce) (w 0x16521d3c3a70596 0x1e8222bc59108ae 0x1eba5dfc08b012a 0x2f065df880f010e)) (q (w 0x21c25e1c4950b99 0x2082493c92713a2 0x25450a48218922 0x1244591854493a3) (w 0x2f1e1c987f2978b 0x228c40581a50f55 0x20862d988209793 0x28025e5c5290a81))))))))) (q (q (q (q (q (q (q (q (w 0x1cc41f04bcd821a 0x2f462488476979f 0xdda5e9c2b3113d 0x2ed622b8591176a) (w 0xe1452eca5d0de5 0x2544054bd58c4a 0x2da44844bd7913e 0x16542c8841f0b2e)) (q (w 0x3439c4b698922 0xa825ecc8f30022 0x4400681cb0392 0xa840318b1097b7) (w 0x2f765be8b11854a 0xdda5edc01317b5 0x2f7e1228bdd97ba 0x270a5f0c81717b6))) (q (q (w 0x1cda4adc95b074a 0x270e40b800d0022 0x108c533870508ed 0x4c4e14be3892a) (w 0x258453149c3902e 0x258632b864b0846 0x340088013105d 0x19545f14be5914e)) (q (w 0xd4c4ad4be38cae 0x2fa621188a097cf 0x164c2a4841f0e11 0x1954328864b0b22) (w 0x153c2ba47098cae 0x2fb62a7856e97d7 0xa825f7c30906e5 0x15d25f8c2290446)))) (q (q (q (w 0x295c1bb4bf387c6 0xc045f74bf5848a 0x124c24f88ca97df 0x147428f87fe97ef) (w 0x223c28f87e897f3 0x2ff64ec847697f7 0x11da5ffc42308e9 0x2c243904c018846)) (q (w 0xcf2584c50f07c6 0x14a446e4c03840a 0xa9a5fccbf90fe2 0x17d457d4c058446) (w 0x301e2cb89d295f7 0x206a50ecbf91439 0x17c2604c881075e 0x2062605cb2b01d6))) (q (q (w 0x166440c4c07980e 0x13b4570811c981b 0x30465db8a34981f 0x270c609c1fb16b5) (w 0x305612282510396 0xa8404e80990391 0x15ba60acc15054a 0x301c2e54c178a9a)) (q (w 0xd41534c0794ce 0x79c5f04c19805e 0x306e13e827903c2 0x163a60ec51d1021) (w 0x173260fc59100da 0x6401f4c218b6a 0xf642554019880e 0x27c39b44a98952))))) (q (q (q (q (w 0x298c40f409f8136 0x30543d044ab86fa 0x308e15982bd100a 0x2042612c4910a85) (w 0x11c09b4c278c46 0x101c00d803e9853 0x124c05b854508f2 0xfe111856e8037)) (q (w 0x2512615c4230a25 0x258c07949458b32 0xa4c028836481e7 0x16e431789250da2) (w 0x8f42c34c2d847a 0x10642078920985f 0xbb400781848833 0x2b5c4e1820103fa))) (q (q (w 0x153c2f685f30c02 0x30c62bf856e830b 0x30ce1fb84bd0e6d 0x204c40582b316d1) (w 0x2f0415580c296d3 0x206a61ac2970522 0x1e845df8479092a 0x19625dfc5bb0186)) (q (w 0xe40c24c378c4a 0x9d44e1857f0ade 0x9620c2c54f1672 0x15bc01c81fd15ae) (w 0x30e62a789c30afe 0x2db401c82e90e6d 0x5243874c3b8ade 0x204c0c089090fbe)))) (q (q (q (w 0xf8c39b80e901be 0x37e31182c9101e 0x2c01b833b05d9 0x30ec2b4861101be) (w 0x934124880913d6 0x206c61c81e104e6 0x107c22a84591022 0x205c1f08457030a)) (q (w 0x17cc30085ff07e2 0x207c61983ef0a9e 0x52630b833a81bf 0x153c06f8c330bd9) (w 0xa945b4880481bf 0x9e4528880f07c6 0x93c4dd881b0b22 0x6161f8854f01be))) (q (q (w 0x153c16e8ae71386 0x2da60358bb48c23 0x2b5c40486251499 0x165c22b8c1d046a) (w 0x16bc409880b12b6 0xb243088185183e 0x37c004881f0a9e 0x2efc4c58c34830b)) (q (w 0x20144f58221044a 0x95c02f89c31442 0x203c11a827504aa 0x2e92308c1ef1376) (w 0x614401881708ae 0x258c30848038a9e 0x2ce452883f107c6 0x270c2bf856f00da)))))) (q (q (q (q (q (w 0x180406f8803049e 0x37e2a781850bde 0x93c5cf8af31385 0x15d4113800904aa) (w 0x61606f89210a9e 0x96407682090e6d 0x180459b85ed0bde 0x37c2a7857503ce)) (q (w 0x1ddc39b4611830a 0x2e32401c0ed0eef 0x61440185ef0c1e 0x89c30889c3049a) (w 0x37c490854f0aea 0x2c1748b9e8c1f 0x17ca3bbc5750eee 0x92412687770c1e))) (q (q (w 0x89c0c286111386 0x37c490854f0aea 0x205c2be8bce830b 0x61422b80df1242) (w 0x1ac0b240df8a9e 0x2024312881e830b 0x6dc1a28ad48c1f 0x1dde21188fc8c23)) (q (w 0xa82401c1190e6d 0x394178480580ca 0xcea4f5c33b066a 0x20141534a4d822e) (w 0x2b5606f881c900b 0x89e1168227054d 0x2e521e9c19507a5 0x2b5e1ba837704a2)))) (q (q (q (w 0x1aac350800503ed 0x85c2bd873f0e82 0x6e440940058aae 0x21d24b3c9670f42) (w 0x4f25d2c8810922 0x25443a4bbf81fe 0x25962dc8964979f 0xe0e1c181b11341)) (q (w 0x1a2a2e1c4db0b85 0x259c5e4468b8142 0x6610a80189343 0x2b0a10ac5390695) (w 0xe5c07d434b8b66 0x1df6009877c81f7 0x300a1d3c625074d 0x15743ba4ac38236))) (q (q (w 0x2c7629c8b1c8eeb 0x25da549c53b1525 0x16cc5ab49778a6e 0x104e2098b5896af) (w 0x2dca29cc53912bd 0x16cc5e8495f8a6a 0x2086299882096b3 0x30ba5b9c5b31785)) (q (w 0xf1c3894bc38c5e 0x1db62ad876c8e27 0x2922216c3c50859 0x16cc5e24a49873e) (w 0x2b6e1d08ada978b 0x2d8a226c1b10899 0x14dc3a54b638a62 0x2a563168a948e97))))) (q (q (q (q (w 0x2622419c53b1065 0xe8c52249898a62 0x1e061cf8780948b 0x25121cfc39f17a9) (w 0xe8430849458b62 0x25462dc89508c23 0x2b200dc5330035 0x2c72055c0ab0012)) (q (w 0xeac29c40ad8c46 0x140628087008757 0x309229cc53316b1 0xbac60547018a66) (w 0x2d662dc8bc2963b 0x2f12212c5b70849 0x3c5cc4bc38a66 0x1d2e2db874a9733))) (q (q (w 0x2a52498c5331261 0x16cc4194a958a6e 0x251631089449067 0x25e330867f012d) (w 0x57233fc02f1641 0x24f20aec0090016 0xcea49ec6570c96 0x81c19a4b21805e)) (q (w 0x1cac4da8a62978b 0x2f9412381dc9793 0x2c42123c2dd05d2 0x1b412c4bd180d2) (w 0x15ea12cc5910b1e 0x12544614b3d967a 0x28c39b4bd58f66 0xb6c19a4c03814a)))) (q (q (q (w 0x164422b85ae9817 0x30960098b9c983f 0x29d620f842314e9 0x162a617c5990dd9) (w 0x38c08e4c338846 0x6242118b5e986b 0x106e20d804a96bf 0xdd261cc0630151)) (q (w 0x45c19b4c3b81c6 0x252e4a580b6987b 0x340088013039d 0xb643be4c3f8aba) (w 0x4400981c89883 0x311626986029887 0x311e3fe852111b5 0x207440784950e11))) (q (q (w 0x274c43f47098f42 0x2f72624c5970b32 0x313643f8c4b84a6 0x2886510856b08fd) (w 0x199a5e4cbc90e01 0xb044e14c4f8216 0xcec16c81f9182a 0x81c4ff4c15866e)) (q (w 0x314e1008c4098a3 0x3082628cc5112b5 0x315e3978c55942e 0x2f9c4ad8c511499) (w 0x27743804a4d8f7e 0x298c3a38a6693bb 0xddc1cc8c408e8f 0xb641b84be786f6))))))) (q (q (q (q (q (q (w 0x2741544c51872e 0x316e20f859298b3 0xdca62ec11b0675 0x46419b4c5f85ce) (w 0x2d7401a833698c3 0x310419b4c6385ce 0x270a632c03503fe 0x9141a8895b069a)) (q (w 0x27fc4d7880912b6 0x20245f78be098cf 0x2a1c5334be1935e 0xb043d0849f0a86) (w 0xf02634c6570556 0x12ac3c686e91846 0x202c6348be106fa 0x26bc4048bef1386))) (q (q (w 0x20646338bf1067e 0x1c021e0c9ff1026 0x300c40784911646 0x274c20f89f100fe) (w 0x2fbc5f889c31836 0x195c32a83c104a6 0x204c4d7880912b6 0x19c39b43c193fe)) (q (w 0x274c5cd89f1005e 0x26bc40482531836 0x205c6208bc48957 0x26bc404895b0956) (w 0x127c4ee4b2393fe 0x15cc3d0880f07c6 0x8b4161807f1806 0x2c8c0fc82a10552)))) (q (q (q (w 0x256c32b865504a6 0x27fc40989af1012 0xd3419a43c18782 0x277640b89c31882) (w 0x107c2ba89d30a99 0x1fc23c847707c6 0x91415082a904f2 0x204a591c6570caa)) (q (w 0x27025f0c81b0922 0x9144f885730066 0x1c145914c1b840e 0x1e841558be116e6) (w 0xa8413b8c5f0582 0x26bc4048245040e 0x48407183709647 0x2c8c4078c0305ca))) (q (q (w 0x9dc40d8c1b0aee 0x91410389f10542 0x20241a8834d1386 0x18c39b4b23935e) (w 0x27fa5f0c02f01c6 0x103c5374c1b97e2 0x2582207c4ed09e6 0x2c8c4ff49618a42)) (q (w 0x200e561880294df 0x256a591c3f70ae5 0xc45904a6f94de 0x1d844b383fe8063) (w 0x19c2488c070132 0x203c40282a90556 0x202432b8655137e 0x27fc4098737135e))))) (q (q (q (q (w 0x13d440f881b1016 0xb9c16c860287ff 0xdec0318a56937f 0xf04606893c9643) (w 0x1f7c50e8a4d0356 0x27241bd837d02b6 0x204c40f89af1012 0xaf461743c19036)) (q (w 0x12ac3d089671032 0xf041998c41182a 0x7e4409881b1016 0x205c39b83ff13fe) (w 0x26bc40486570caa 0x13d440f895b14de 0xffe10282a88783 0x29bc1e0803113fe))) (q (q (w 0x56c62843c192b6 0x29bc01883fe8caf 0x2c841b9493d92b6 0x1e841558be292cf) (w 0x300c04c8805101e 0x20444f8820700fe 0x24f439b881b103e 0x256c53784ab1032)) (q (w 0x12ac10389dc8957 0x12ae4ad89af1012 0x16bc4c087091819 0x12541bb83dd06fa) (w 0x1e8403185f50c06 0xb0c40787370c3a 0x300c01782ab045a 0x207c15482a100fe)))) (q (q (q (w 0x20245ae81e10782 0xcd4164833b135e 0x256c0fc881b14de 0xf064ff84ab03c6) (w 0xf04255c2e518c1 0x256c53789af1012 0x307c13c85908783 0x1c2615a87a08c07)) (q (w 0xc419a82271881 0x200c19b493d840a 0x205c49e873705ca 0x944122895b14de) (w 0xf044d7880913fe 0x94c2a6895b12f6 0xf044d7880913fe 0x200e1038b5c8783))) (q (q (w 0x26bc40489ff0782 0xcea1e0c95b14de 0x190249ec33718a6 0x1e0c4c0c51115f6) (w 0x188c3cc892f0e46 0x188c4978b0693bb 0x207406f8818949b 0x29be168832881bf)) (q (w 0x2bee5f78bf1187d 0x2c1e1a68351187d 0x2df2359c6b3156d 0x340e54b21848a) (w 0x3441b4be38026 0x301e46380130022 0x1fc24f4c9e9000d 0x6341d58c15828a)))))) (q (q (q (q (q (w 0x230c21188d09847 0x31463178364985f 0xa8260ac1531829 0x189c44a4c53846a) (w 0x3441f4c678c56 0x2eba634c0110026 0x16dc5ff4baf935e 0x31ae0a387e897ff)) (q (w 0x300643f8c0110e9 0x2f62634c8e118d1 0x262c23b4bd98026 0x2eb4379498b8526) (w 0x1c0404a892c975b 0x210e29d8842925b 0x290261bc9af186d 0x31b614a829100a6))) (q (q (w 0x2ada399c9af0e65 0xacc1de4c6f8c1a 0xd140cf83ba98e3 0xba45de833698e7) (w 0x2ef65ca8bbc98eb 0x15ea63bc4650b5d 0xd3408e4c79842e 0x31ee007800906aa)) (q (w 0x283a63ec0951185 0x2b263fc5bb012a 0x21c5004c818e3e 0xe941e04c838562) (w 0x321e1d883c0990b 0x241e53089071155 0x29862dd85b91191 0x314060822b0589)))) (q (q (q (w 0xd541ab8c068457 0x322e17385f09913 0x3b4646c0e509d9 0x18c44348512991f) (w 0x9fc13c80c490d3 0x7ee0fd82a69923 0x1bd2649c09b0901 0xe344274c958a46)) (q (w 0x325e3c7876e909f 0x19ba64cc0530485 0x148c37b4b7f96fe 0x325c2fd4c9b8a4e) (w 0x326414a4c9785fa 0x149c64a4c998522 0x1b4e3698290992b 0x1e1264ec5cf13d5))) (q (q (w 0x7c0fb47858412 0xdd200fc2910526 0x151264fc15905be 0x193424d85c7080a) (w 0x8c0fa4ca18c9e 0x148c248842a83eb 0x259a215c51d0a4e 0x3284215496784a2)) (q (w 0x285c4c28a6314ce 0x1b8c37286e7136a 0xdd2215c599077a 0x1aac00f4ca382b2) (w 0x954354401f8cc6 0x169e22785a68d53 0x2944652c2550549 0x282e04c8a0a994f))))) (q (q (q (q (w 0x150a654ca550b0d 0x16c43c34cab8a3a 0x1bf41f347878c42 0x121c5714cad8cce) (w 0x32be0a7865a95c7 0x1692618c1fd1861 0x32a461b45a58d0e 0x1a1e31285b10b32)) (q (w 0xa9248cc9190de5 0x277c4c04ca98556 0x1ca43804981936a 0x32ae24f8caa9963) (w 0x196a659c1110cb5 0x14745a74cb58126 0x32de29a89af02a6 0x198a2fec4c50bf9))) (q (q (w 0x18ac52d46ab8d56 0xc541b14a5b935e 0x1b4452d4cb98776 0x1a745494cbb8dc2) (w 0xc7c1b0469d8b66 0x249436889af0522 0xc5418c86d2997b 0x26bc65e86e10d8a)) (q (w 0xcaa369c3850c4a 0x32ba65ec297030e 0x32be331814b8296 0x32f41c481f303e2) (w 0x26c456e8361074e 0x189437986710d9a 0x43c65941f1935e 0x16e411e8a5c83e7)))) (q (q (q (w 0x17f42f143a7935e 0x17f63b7854b0bbe 0x1bae33186690dd6 0x2976048808d0cc9) (w 0x17f2659c0ed05d9 0x100c2bd45fd8e7a 0x99c13685cb0b92 0x32fe52e81d8997b)) (q (w 0x2602660c9570525 0x26ac312851d02a6 0x26ae31289af02a6 0x1a8a661c4230429) (w 0x1c6c27d43d787ae 0x9e42c946a38d42 0x10ac2c4471b84e2 0x26bc11e8599185a))) (q (q (w 0x260c3708a270c4a 0x2e52215c3850566 0x2e6c19a88051832 0x25641b14c2d840e) (w 0x1b8448786d10822 0x25660a989af1306 0x5fa55cc22f1571 0x8c0a54cc58376)) (q (w 0x16d41598780998f 0x332e04a83aa9993 0x1c6a666c1f913d5 0x188c46b4ccf80ce) (w 0x2b3c4504cd18c42 0x187c46d4cd3915e 0xb5e36382d699ab 0x1b1e1cb839915c9)))))))) (q (q (q (q (q (q (q (w 0xe725a9c25116a5 0x335e1ba837b04e6 0x55e330868d02ad 0x190c322861f0bf5) (w 0x19a437a876f0896 0xab41a183411536 0x191631189808897 0x1a4c0c0a5054d)) (q (w 0x1fc0f78289054e 0x34c16b42898556 0x28c52c40d3838a 0x1474311864085af) (w 0x3366043897c94b3 0x1fba66ac62319a9 0xd043314cdb8726 0x31661298c5899bb))) (q (q (w 0x336266fc0a50551 0x16ec4e84cd98562 0x33862d888d893a3 0x338e2db85b11195) (w 0x2fdc3d784910f6d 0x2374314890297ef 0x51c5464cd599aa 0x33962bf8572951b)) (q (w 0x26fa673c0911349 0x147452644db89b6 0x33a616082a4949b 0x2f3c4034ceb848a) (w 0x33b604a818e979f 0x2f8a677c2b313ed 0x440af4be38022 0x18b447d4cf18026)))) (q (q (q (w 0x147c5464cf38c52 0x282650488f2951b 0x29125ecc8f317b1 0x232a67ac2b10116) (w 0x1a6267bc5bb0b6a 0xacc5764a2b9456 0x33e60e4833495db 0x2bb467dca870e01)) (q (w 0x1c04543834a99fb 0x34061598bd699ff 0x218e24888630e01 0x1ec2681c423155d) (w 0x207a682c7bb0a3a 0xe4c4804c1d983a 0x51c46c4d078ff6 0x261c4a94d098ff6))) (q (q (w 0x2f8c1bd4d0b8e02 0x25245c14d0d8efa 0x54c3188b009a1f 0xd9414389829a23) (w 0x1a5448789990dc2 0xb2439942878c92 0x345631288dc9a27 0xeac145828f1491)) (q (w 0xa1e1c28153050e 0x246434d82850755 0xe1414387990f02 0xcea142c63102a6) (w 0xa541df81ef067e 0x6e33c801a850f 0x144a147c38d01a5 0x2b2c33789df0886))))) (q (q (q (q (w 0x189c46d46798a36 0x341a313ccf311ae 0x326a679c3bb12a6 0x1f40bd4d17909e) (w 0x119c06e81849a33 0x6160e68cf881bb 0x31fa67cc6311a29 0x1ae268ac3190636)) (q (w 0x1d4235cc6e10646 0x1b8465c434f869e 0x1d4634a890f1332 0x32e60ad8159107d) (w 0x302142c3a50509 0x3740bf4d1b80ea 0x1814168873281bb 0x198434681549a3b))) (q (q (w 0x109440d415581aa 0x175428846618aee 0x18b447e45d58a26 0x2362346ccd111ba) (w 0x232a668c9010c46 0x1c0268fc8c90b32 0xe5c6034d21930e 0x4c3af4d238fde)) (q (w 0x275a692c011001a 0x4c3aa49d78746 0x1fba693c011001a 0x147446b4d298362) (w 0x66c3f54d2b91fa 0x2a7e11e8a9e9a5b 0x20ba697c99f0c79 0x9c45f14d3182b6)))) (q (q (q (w 0x4c30287389a67 0x2b96572800d0022 0x207469ac605100d 0x226431788fa9a6f) (w 0x343c3924d3998ce 0x108c0a388329a1f 0x147c4c68b829067 0x66c0d2879e9a77)) (q (w 0x1c26384881a9a7b 0x34fe44b823d11f1 0x350644d83ab103d 0x198640c8661103d) (w 0x1e82687cd0f12ed 0x20220d7cd3d035e 0x206a69ec88b012a 0x2546404881f12a2))) (q (q (w 0x34725d4cba9112d 0x33e44ca4d1d8c56 0x8d42cb8a7a932b 0x33e60cb87f294f7) (w 0x350e3ec81b71155 0x35160d381a10f95 0x351e0d381b70f7d 0x4c008800d1075)) (q (w 0x6840cd87bc9a93 0x1efc0d587de9a97 0x23bc69341ab9a96 0x30ae3168c2a9a4f) (w 0x242a6a4c8d51a91 0x2ce2485c9490d0a 0x233a6a5cabd04ea 0x347c3214d4d9a3e)))))) (q (q (q (q (q (w 0x352c4544d4f919e 0x40a6a5c41f0846 0x13760bc817f09ba 0x1ba6a8c491126d) (w 0x350446e4d5388aa 0x226c0a988dc9a83 0x1ec40a987a89aab 0x355e0c7818b010e)) (q (w 0x356608c811b039d 0x356e46684930f71 0x23f25e1c0951785 0x1a226aec89b047a) (w 0x124c5fe4689886e 0xfc42784bfd8e52 0x358612b85949abf 0x22326b1c3f11281))) (q (q (w 0x51c4464bfb97f6 0x127c5334d658fd2 0x219615a88649acf 0x35a655684110fe1) (w 0x35ae100822d0add 0x34924b7c96f0525 0x127c3fd4d258fee 0x298c46c4d6d8f3e)) (q (w 0x16ac22e8c909adf 0x105c02545ab8b5a 0x106a20bc0bf018a 0x9fc63b441b8462) (w 0x241e140890684ff 0xd8a63bc397193d 0x26bc1b24363935e 0xd9e4d7836686cb)))) (q (q (q (w 0x25921b0c9af06c1 0x18145d74965935e 0x31464d78c50975f 0x1d2a5ffc53717fd) (w 0x39461d474b8c5a 0xf4e1d783d29877 0x31fa537c60514dd 0xb643594c7f8a76)) (q (w 0x31ce1d08c728d67 0x32aa5dec00b1779 0xe8c5164c918a62 0x2b1e3128ac6945b) (w 0x2cf2079c9af01e5 0x70c5c04b3d8aae 0x2c4e2ac8b129703 0x21a2611c9af1845))) (q (q (w 0x18bc1d34869935e 0x16962ac85a4874f 0x1b4a2d3c5590b4d 0x16cc43146d38c9a) (w 0x2bb62dd8aec90c7 0x33d2327c64f1a29 0x68c66c4c9f8b76 0x320e0d18c829957)) (q (w 0x20ca54fc62d153d 0x26bc56e4833832e 0x14d629a8b4e95bb 0x24b24c5c5bb1315) (w 0x75465e45338a66 0x28fe0e28a3e925b 0x2a325a7c5b319f9 0x14ec4e84a8d8a62))))) (q (q (q (q (w 0x24664d7891893a3 0x1a7265ec5311a75 0x674485453b8a76 0x242e1e089508d3b) (w 0x1752215c5b90855 0x14c44d545d58c52 0x25462a785ec8c53 0x254a4d5c9af14dd)) (q (w 0x14dc61549538746 0x2a7e4d78a9e94df 0x14ca1c1c9af0705 0x14c452645338762) (w 0x29361d18d0a8a63 0x2742546c19b1519 0x66c65e49d18762 0x14de29b85d49857))) (q (q (w 0x175633f80331725 0x238a13ac27517c5 0xb241b14b938b32 0x34fc15a87b4997b) (w 0x65c5c14cd9847a 0x23743ff8cf5810e 0x33f6643881f0f76 0x1ee446d8cf50ff9)) (q (w 0x307a67acc87103a 0x7e44e74d0b84fa 0x345617281cc939f 0x6bc3d98cf91025) (w 0x33e60ca87f2835f 0x2c3a5afc14716bd 0x127c6824b0f87c6 0x33360f18ccc9a77)))) (q (q (q (w 0xb54356800103ed 0x2d62000c1c50cea 0x84400085550ab2 0x314414b826705ee) (w 0x1af411e8965153e 0x1a5434c89990e92 0x225a000c1530b72 0x466541c58c56)) (q (w 0x2f8a0fbc095135e 0x16a45fb4267848a 0xba463042f7890e 0x1ab604c8ca48b53) (w 0x202a5acc1cb183d 0xa5a628cd451a8e 0xdc2652c2911a02 0x6dc3e44d018732))) (q (q (w 0x1d46624d45910e 0x147459f8a58998b 0xcf40768b6e9ae3 0x35d628e8a629ae7) (w 0x34c26bbc49117fd 0x202c0cd87eb02b2 0x8d41be8a449a63 0x72a6bcc37b06ea)) (q (w 0x35ee1bb837505ca 0xef26bec15b0fbd 0x1f94610493b9276 0x35fe33689528fcb) (w 0x360607a81bb0269 0x10b2696cd2d1015 0x10b62898511098a 0x360e44386311141))))))) (q (q (q (q (q (q (w 0x34b40d881a70fbd 0x227c0d3880e8363 0x36160d387369a5b 0x34c60d88d3102b2) (w 0x360a6c2cd85105d 0x11c0604d83834e 0xe1428e8b7e9b0f 0x26bc49787830f02)) (q (w 0x3626182818096ff 0x1cb23bcc77917fd 0x180c653472d80da 0x2a8c6bd4ca784aa) (w 0x2bc60768af09547 0x17ca6c5c2ab1621 0x203a6c6c0e901d6 0x34c26c7c81914de))) (q (q (w 0x183a698c1b102b6 0x1f8c2954d839b06 0x205c0d388a69b23 0x26641c286289b27) (w 0x814052825c9b2b 0xaa411482669b2f 0x12fc5394267854e 0x17521f9c00b07e6)) (q (w 0x186c19c45d58016 0xce65d185eb0ae6 0x26a2539c97506c1 0x2e8a4d4c9530566) (w 0xfc442b8b8d039e 0x366e15985c89b33 0x2bfa629c2ab18a5 0x8f42c54aff820e)))) (q (q (q (w 0x269c21b8d989b3b 0x6cc3ec4d9f8c26 0x7745ac4da18f6e 0xaf43d44b59839e) (w 0xee633683b89b47 0x29ba6d2c2570395 0x29bc46e47798ef2 0x10e26d3c8fd119e)) (q (w 0x16cc47c4da988aa 0x35bc46b4dab99c6 0x277c6d385111adf 0x1a7a6d6c963136a) (w 0x9842ad87150432 0x131425a8b7915fa 0x13c225ac3bb0c82 0x12d234fc033005e))) (q (q (w 0x54c28840d781ae 0x2243dd471592c6 0x104438f87149b5f 0x34b669688c29b63) (w 0x36ce47181a71151 0x1de26dac1a71141 0x33c16a477982a6 0xadc17a831b05ab)) (q (w 0xeec20883630432 0x1ba44a4867116f2 0x54c1c28d4f0f1a 0x230444f8ce316fe) (w 0x203c46288c91196 0xbd64b189af1186 0xe1410a899f14c5 0x23444718c2f1026))))) (q (q (q (q (w 0x2dda5bfc8a311ca 0x36d44084b77935e 0x36ce6d98818985f 0x202a6dac99114dd) (w 0x6563f587cb032a 0x298a6dbc19f0f79 0x1e0c2c48a6f06be 0x1e644978a550e46)) (q (w 0x258c2cc89af186e 0x2e865d088a086bf 0x30de45481b70fad 0x3cc45584910a8d) (w 0x13142cf80b28a8f 0x190c10c884911da 0x2bf45bb8a6314b2 0x1e5a262c9af070a))) (q (q (w 0x13144558a630b32 0x29bc211850f0a8e 0x289c4c887350dd2 0x150439589b50e52) (w 0xe146b744c592c6 0x2ca43c545479142 0x23642a384911653 0x34b417a4db992c6)) (q (w 0x34425a42f5919e 0x104438a838506ca 0x206442288a902a6 0x19c44c889b5098a) (w 0x1ca439586e91292 0x258c4d785410e6a 0x12445948a62896b 0x258c1c281a71036)))) (q (q (q (w 0x8544c9853e9653 0x2ca4455880b0922 0x12d46d989630846 0x22c4c544b59b72) (w 0x2364661881a9653 0x108c3cb8a6e9987 0x27723cbca271322 0x27764b189af1a26)) (q (w 0x258c639810d1225 0x32f665e86449227 0x124c0458bfd0a85 0x16dc454408b92c6) (w 0x1c7c5374bfd913e 0x36e661788d09a27 0x2d1c2a784611b21 0x1b8c3688cbc968f))) (q (q (w 0x243c6654cbd8dc2 0x26345494d918dc2 0x353a4c6c9630926 0x22a26ddc89f070a) (w 0x277c4ee8a6f070a 0x36f64b189af1596 0x19ca1afc42306bd 0x36f436c467392c6)) (q (w 0x36ac46446d993ba 0xf8c5ff49dd99c6 0x1e0c27589d919c7 0x12443398a63095e) (w 0xd7e1af8cc29b7b 0x206265ec9631979 0x277c4da8dbb06be 0x277436c8acb02a6)))))) (q (q (q (q (q (w 0xd6c4ca89af0a2e 0x2cf21afcb4712c6 0x35c1b146d9880a 0x1cac3388dad06ca) (w 0x26544d787010e6a 0x35e380897f06b6 0x150c6dfc48d0e25 0x1b9c4c889850a1e)) (q (w 0x2ca6e0c9630dc2 0x2ddc5bc8afd0432 0x26bc26284c91b82 0x19042ce859f0846) (w 0x12246df40b38c86 0x143c2a1859d8986 0x1e0c3c58991130a 0x258c21184c50166))) (q (q (w 0x109410d86d88167 0x1ca43ab8a670a7e 0x228c2cc87970922 0x20b444f88ab1152) (w 0x258c1c283870712 0x19c406783628713 0x1c9434a84110166 0x330c0a98d95034e)) (q (w 0x173c42488ed1036 0x35a059cdbd1156 0x20640a981a7197a 0x173c42288f91152) (w 0x2cca067c35b132a 0x2ffc2c2842507c6 0x1e244ec8a27142e 0x298c2cc84910f06)))) (q (q (q (w 0x2cc06740d78846 0x2d1c1c48b7f05ea 0xd6c4ca85cf0a2e 0x1dea059c35f0c9a) (w 0x34bc53740cf81ca 0xd4c61e42f58b32 0x298c4cf8a6e86bf 0x13164cc86288713)) (q (w 0x43429946298d2a 0x303440d46d98342 0x261461787008ef7 0x23445a385470f16) (w 0x2cc46c88c10a2e 0x69c56c82148167 0x258c1f2478992c6 0x108c3c4881e87cb))) (q (q (w 0x23a45a3849111fa 0x22bc46e88cf0a2e 0x36da059c0b31202 0x12d45bf47898332) (w 0x36ec0db8b3e896b 0x258c461889f0f9e 0x1e5e5c988e48f17 0x14143c589dd0969)) (q (w 0x26542e78517168e 0x12d605984f506b6 0x1e2e460849111b1 0x258c49a89311a85) (w 0x2b662118aa0933f 0x258c0d38ab30429 0x369c0a9881e9567 0x1504394899111ba))))) (q (q (q (q (w 0x13d428287dd036e 0x22bc5a389630a2e 0x2ce05984b511d2 0x1ca225acc3711c5) (w 0x204a599c70107ca 0x6c445187f30332 0x2e5c07285f28363 0x16dc4714b3f89da)) (q (w 0x44c09b4b7f9186 0x124440d4b9381ea 0x18c438a4c0d901e 0x32f63188db0986f) (w 0x227a658c9911961 0x6a43ef4cc39a52 0x6560ca87890f7e 0x31c20d4ccdb119d))) (q (q (w 0x125459447898746 0x22a445587ab0846 0x1e22638c963120e 0x347c31e4cdb931e) (w 0x22e211808a9a53 0x34be17082450ef9 0x303a57bc49315ed 0x30645a44c8d991a)) (q (w 0x219e5a988669b2b 0x5526d8c1151691 0x143c5378051010a 0x1ca44ec899108ee) (w 0x108c2db84930a86 0x258c57b408592c6 0x124e0d3880882ab 0x203440080850f41)))) (q (q (q (w 0x34bc1ba40859032 0x8245ad4af786ee 0x63468987b496b7 0x1eaa4c6c963131a) (w 0x298444f88a90116 0x344e4b6877e8117 0x143c23b859d0a81 0x243c4ef870b0e52)) (q (w 0x16764b186950d32 0x13b427884af1611 0x46c53e4b0992c6 0x5640e54d2f8416) (w 0x36de62f840b00d2 0x2b6207ec4e501f9 0x73a6ddc72114aa 0x2d4c4338dbf82b2))) (q (q (w 0x370e24888f89b83 0x1d5c38083b714cd 0x12443a68a27130a 0x15c6da8756876f) (w 0x1adc3c7823f14ce 0x2a842c481ed0e7a 0x12441c8838d076e 0x223c21180d70b32)) (q (w 0x224444d8887112e 0x2774414888b112a 0x5445c04db58502 0x62c2c38341056e) (w 0x252451383bb077a 0x1e343c1820f0dd2 0xdf41cc8d4f187e 0x13b457081071b82)))))))))) (q (q (q (q (q (q (w 0x152414089dd0a1a 0x233c68f88c9118a 0x37164b183a11196 0x185c2bf830f180d) (w 0xfdc4b5816f048a 0x371e6e0837506e6 0xdec3c182350cb9 0x371c1be81711a9e)) (q (w 0x203c6e285eb0bca 0x232468f88751a5a 0x15244ee88cf113e 0x197628b85cf1b6a) (w 0x239456c8a3914c5 0x63a51cc8e911c6 0x73c03f80cb0b3a 0x1edc1618a0b054e))) (q (q (w 0x258c476881b02aa 0x18722cec5cf1666 0x296403f85f504ce 0x1cac4a489b5031e) (w 0x206447c87010e6a 0x15742ce842311fa 0x11409e459d92c6 0x26846288b3386ae)) (q (w 0x5cc61f8a390b3a 0x15941be81750732 0x13ac0838dc10ad6 0x145c28684ed15c2) (w 0xc3c61f459d8a92 0x5bc12286170afe 0xdd41b983f712d6 0x5be2f285eb1b82)))) (q (q (q (w 0x2a9c2bf8b23039d 0xe641bd8be304a2 0x17ac0b78171072e 0x16720b7c55d097a) (w 0x5bc4ee865d12b6 0x167628b85cf1b6a 0xe4415d84291701 0xeec1df8aa10b0e)) (q (w 0x1ba451389b515fa 0x150439a87290e56 0x1f3c1d081b7068a 0x232468f88cb10ea) (w 0x230c46288cf113e 0x25aa214c96313ba 0x2fdc265465d87ee 0x314403782c300fe))) (q (q (w 0x4451c8b75023a 0xdf41cc836902e2 0x10a432e8dc1039e 0x185423185f105d6) (w 0x13d42828b710c16 0x152414089dd0b3a 0x36d40b7850d0aba 0x2d72214c5170b9e)) (q (w 0x10a464582070c1a 0x145c2e78db502de 0x232468f858682df 0x212214c9dd119e) (w 0x7f46724587931a 0xfdc10485748b3b 0x5640e58372931b 0x2d4c4338aa792da))))) (q (q (q (q (w 0xe646188d0c90cf 0xf7c4c6886702e2 0x5bc3f18b370a56 0x2cc2e785171b6a) (w 0x5be2968da90d1a 0xacc24883b70e8d 0x225c44789e915b2 0x222c44a889b110e)) (q (w 0x56c4b643b792c6 0x303a5a9c37306ee 0x27242f3861d06ae 0x143461f8c3b04b6) (w 0x328c0e5425b89da 0x2d4c12d824b12da 0x13ac2b28ae11b6e 0x14b40b78549076e))) (q (q (w 0x2b6a12dc5170166 0x21d43e781b71686 0x258c461889f1196 0x2b6451989529687) (w 0x238c45188e5170e 0x2b6c3eb4a3391d2 0x30cc454887f11f2 0x1cd439486e9144e)) (q (w 0x8d40c98a330a82 0x73c0ad837709ba 0x2d4e4b184f50a92 0x2d4e5a981591655) (w 0x370a5c0c15b1b7d 0x258c23d84790846 0x1c5a98b429947 0x277428b8db7124e)))) (q (q (q (w 0x118c28284f50a1a 0x2d4e4b1855d16e2 0x26845e085871465 0x145c09f816d0182) (w 0x2b6440d458782ce 0x33b4672c81f1032 0x1cd43948949144e 0x13740c98a330a82)) (q (w 0xac0038b430b0e 0x19fc2798927020e 0x2d4c00583f71a5e 0x14145b884d708c6) (w 0x1a34286825b09ea 0x5bc2a483b70aba 0x258c28b80b30a5a 0x23e436c87d684b7))) (q (q (w 0x238c40c858790fe 0x27240e746d98e96 0x1b8c4da82fe9467 0x2d0c6968adb09f2) (w 0x347c46588750f9e 0x231445888cf113e 0x2144094b539186 0x26845e08949031a)) (q (w 0x5b428880c10e4a 0x258c0b38517027e 0x4540158b5306ea 0x1c28b8b490d3e) (w 0x1502015c963124e 0x5b64b188e3096a 0x150225ac79711d1 0x108c2c284b518a2)))))) (w 0x264452a872902da 0x258c09f85110e42 0x2db 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,47688366808425346987982027124308697102),(2,3874194599633979097127),(3,95663820357678),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(12,1188999232510689289),(13,35810715500424501075198903662073240451196542656526),(15,3367562265836176897715934208436229867554799650),(19,127242025229758921382625287),(20,70427603630808318149271692),(21,6460779437990340197013089934967772459014590822088920355641984963714842682),(22,62871485144761566481203340),(24,101167351849095),(30,1049463522311200918),(31,127558516940969),(66,318528224016616690109207570952259882958876),(69,4746593922075585044735062975045664),(75,1582191371073917348503010435743750),(79,932325396946477086),(85,113261375783055),(86,12765709898993713274909),(89,133605495521339),(103,102266997989527),(105,282270278373146871828672757766),(107,20771662167918654304489182832385187900),(108,127242468005662085500534803),(110,4787193422950786419182440184782988),(111,7651278878),(121,309514329630174497402702397472),(124,64383048328715367900954771),(125,8117409665079062012051),(126,8966135552649800900786),(144,842273746773524627),(148,2535603292888287698282355087573024),(149,1058459725644046478),(164,128105386918038),(165,117570471193471488694116358),(170,272376128488466049852491685905),(171,1825580289944514897476308764278790),(174,102265051635847),(176,12483526811),(177,3383607),(180,212523165492200682788326650029407069528578917757329434),(182,318530052313645084920471696666934339321935),(183,8966171583645507510363),(194,828762946549137542),(202,10470228001),(212,927827290380312637),(213,85772108308513),(214,11806208973588706598929),(215,10470162465),(216,1277985),(218,106389641527148872540037137),(226,102262836715632),(228,91819019944070),(229,94018043199622),(230,98416089710726),(231,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(246,23757471843),(248,11419297435355251057101802397398068619661736689695),(249,117570471175457090184601610),(250,1324083581899038743),(251,2312459641490674747247342876098591),(253,792729753027199111),(262,819750800968704134),(266,12765561280205473407007),(275,128104850071694),(277,62870562861605474578579596),(287,10994520702001000833034),(288,10994736874783114616842),(289,10994736881380184383498),(291,601694174053664785228046057536),(300,8707921672960638042284),(301,601709589628959489852026880091),(302,8633913992245169733770),(307,68915671633582329186009230),(308,819708462857895969),(311,18112759891526742782501742838389424141),(314,1067478468093370536),(319,1941645),(322,2535593382718844513869897874538527),(323,435611611727694486535221313275458492825614),(324,423372453121941519),(327,20771499792261859285553263124611678214),(351,2271877479334687806636249575604240),(358,916113412504581402556717522997),(362,282280554095039643588122443799),(363,932341341543014539),(374,837769598330101906),(375,1089971177462849682),(376,1089973376486105234),(378,2535603292889062650701129993281562),(379,8670618311064485109841),(381,119309226336310),(383,517249969381996858393991276495674932789314),(412,601704451103867260325932089494),(421,13577312604388730871887),(423,65288746528717261354746001),(431,12282380441),(432,11585104750433446281258),(433,11585104750433446281242),(434,11585104750433446215706),(435,11585104749883086422042),(449,240188780772685950386870550557),(452,309519165923766794971609792538),(463,309520677191730770604596805674),(467,35667259705234688779370543),(468,94905289007684416478355482),(469,10551947470165694996494),(475,579418204928240597692647694394),(476,13613989894462315626544),(480,516126),(489,86441664338046867269173273),(491,294664187425506681254354370614),(498,8377169993281518068675566887362634),(499,179225227747334),(501,15168299209),(505,133054799724679),(511,824254950485901447),(517,1094478076094898330),(519,1026942225169875094),(520,10551947470165694996502),(521,16242057417),(523,435805674616520401644369838214),(524,133606435135689),(525,128103306305670),(530,111225787599529900205940815),(532,109416420679159036405989418),(533,170160958019083766963067033120116098588704),(534,31606333412007647992583390123683747338577172971530),(535,55501962291568291390370549320192196678),(541,1062978719843991756),(542,8634008583232654786698),(548,100949364644907249755070534),(549,2329486767356351424437063343924869841002446768916767563810),(550,309514329740854961845161033757),(555,129207784546474),(574,932356186829086859),(585,837722861367410721),(594,1026937277300465809),(596,14027440272),(597,102816686727315),(602,15704367200),(605,1058460275534569670),(610,1032515439619671655611281924127),(613,519980155276815853417406922766),(615,52780920610863),(619,125359158403281),(620,133605831155925),(621,1103503417291497651),(622,465519862336850895076083253388),(624,9003002016999626956948),(640,16242041033),(646,133604757168309),(662,1810588),(663,106389641527148872540094481),(664,309520677413163774677482979388),(665,279803768724178316658479456278),(666,240188175866973202366140203030),(667,57491443542417847953778846112267059206),(668,12322934001327489499150),(669,2474746159649844410384132308418577),(675,14020579407057715413051),(677,23757406307),(678,16242262243),(680,86441775180659589822799886),(700,16309379273),(701,197919140020264),(707,4746534503371883049623001837723679),(718,13288988841),(722,277331515939561726010775109666),(723,307042076882487431396084695084),(724,133603012305043),(725,1067481765285863566),(726,15906717868),(727,15906472108),(737,134706416558269),(746,133050974462087),(750,2474746160557867156877481502982206),(752,126035018231867612016033842),(765,1675403390463148084),(766,8276139231400154659469378485387314),(769,129207784317098),(771,213862998491190),(775,12483256350),(776,2474746158743814272593145599754265),(777,118761216139399),(787,16242262139),(788,710651029405472784137509625887),(802,8458366497383650343857979038072858),(807,294653607738034443126019719199),(809,127558516859049),(811,6899906541816393212043),(812,15643388478538807754814),(813,14351864145614343323654),(814,15570690183),(815,15571108047),(816,13577857608662649528350),(817,14315123789751604543522),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,2547999),(822,3023169),(823,2474746158743814272607990684565536),(824,3547451),(825,309519165923766794971811274812),(826,14499591230488700059682),(828,20273120532429326521200154439066058778),(829,3350793),(831,14094033031),(832,3481873),(833,3514641),(834,3547409),(835,309520677302469799986300674090),(836,1058459725174284427),(837,932325396946477102),(838,1917051),(839,3416349),(840,3547421),(841,3023135),(845,3514655),(846,71946372038738822674740844661039046670),(847,14496686215),(848,14499591248083033849922),(849,30226429389155004641198104),(850,215512265932854),(851,222109335699510),(852,1058459723630952587),(853,10884029392041627942946),(854,1058442681200550027),(855,11031603344631304355874),(856,3219755),(857,8966135536155247419546),(859,3350827),(860,6510948145749283809984306881945614),(862,3481903),(864,2292184663456304609848237603733518),(865,133605159788691),(866,11806479192865622130736),(867,6973711533059362496566),(868,2629943),(869,3121439),(870,3547447),(871,932341891634380945),(872,3383611),(873,309520977762821076142776508458),(876,38883610651620047906400459110975135786),(878,3350845),(879,80273610948675),(884,3547457),(885,4125806662055278611473432932578596793771950114),(886,2292184664665857762898551278665745),(887,224308358955062),(888,14647165200672710262850),(889,15938536383718160580670),(890,14942313105852063088706),(891,15052993570294320398402),(892,3187015),(895,3219811),(896,12987016787981905813536),(897,3219787),(898,3023183),(900,79168125919262),(901,3481935),(902,3514703),(905,34458075586179676921987090),(906,104576584816600607743238175),(909,129206173704365),(910,2842945),(911,2842911),(913,3514715),(915,80273610948709),(918,114363102224523),(920,16309305557),(921,302093036956018486206422990874),(923,80273610948638),(924,1089951383434608754),(931,37783101309053563100954672),(932,3416427),(933,32342381650910976496230442),(936,47688529097404879126371556559205695514),(938,80273610948720),(942,916112505662629218849355423799),(943,702641815480746012),(946,3416435),(947,3449203),(950,35365286459720864111280180),(952,27808651491856696322809878),(953,309514328670813196232205615135),(954,1090000867430719627),(955,1053910488633172043),(956,264946977058590268120166260767),(957,128651249950750),(958,1026919683100868776),(959,8633918497494601515146),(960,309520677191730770604596789280),(962,124258706907271),(963,309520677302469797786337919024),(964,11806425149670160719904),(965,113256207958097),(967,123616834470152191827386402),(968,133605159518355),(969,113808983597131),(970,15495814525949131341886),(972,15790962431128484167742),(973,2292184664665230442981363114442784),(978,851282596369686674),(993,684627416971264024),(994,1026942225236975816),(1009,133605831188693),(1010,2292169806060729626904584190812192),(1025,1094477526137757871),(1026,96768768655499),(1040,34156139369260888915304480),(1041,124258706972807),(1043,819735405792378934),(1045,837749804301860922),(1047,80273610948672),(1049,279806791001833873330267201553),(1051,927821796849270862),(1053,80273610948698),(1055,80273610948704),(1057,2231260673295601322999361935982606),(1059,1053956675907190982),(1061,133055471313042),(1063,123617277192009961460531234),(1065,98967590600828),(1067,14497210515),(1072,13892804755),(1073,34155991763780352463994912),(1074,2292184663456931943283922036850705),(1075,8965964399368870273158),(1076,232760536037143348928926007322),(1078,2393557082885273603167948818817038),(1154,13429788191944845393964),(1155,9664077871),(1156,12322934001327489499206),(1157,56218998575626392090951694),(1158,747749031476021552104815714321),(1159,3383583),(1160,2629919),(1161,160950945671160466908012298265),(1162,2535593387554769270362435278340127),(1163,783720353071489158),(1164,302093036956018486206422925338),(1165,1058459725644292241),(1166,10588723866373680660512),(1167,837722313356206107),(1168,133606435258566),(1169,125358889861273),(1170,3383599),(1171,12215238719),(1172,12986944725439260139551),(1173,2892063),(1174,13578424996245872812077),(1175,15237560108917197619262),(1176,302093037066712479041694851134),(1177,2474746158743703583135799550918682),(1178,2474746158743814272607991221436448),(1179,2474746158743814272605791661309984),(1180,79171347423262),(1181,2231226007347354875584155337670688),(1182,8412557571909225906326),(1183,2474694160426276527224193355956256),(1184,8412692695292820635790),(1185,12359827496623411953712),(1186,309520677302469803284835729470),(1187,584376615431939793531317059724),(1188,3547423),(1189,111526358554691710335696904),(1190,1058448728514674830),(1191,1094477526137757846),(1192,134156727967954),(1193,11806425149669892284448),(1194,85769423954013),(1195,2482463),(1196,30575955886095408378851142621242589215),(1197,1491007),(1198,15704998011),(1199,129359564235804542503493663),(1200,2535581007247460636867288379924506),(1201,95),(1202,11142315338119512449038),(1203,842270998598623371),(1204,14094360711),(1205,127556637810823),(1206,1094477525801844870),(1207,18278791642064410224852839465377546254),(1208,10551974489564368805902),(1209,2535581008154634621428875781341216),(1210,2629947),(1211,104576695564619044209549341),(1212,125358218330254),(1213,127558516924591),(1214,232752374644045708626650906638),(1215,3121505),(1216,932341891634348167),(1217,11806208974139200765984),(1218,3514721),(1219,2892097),(1220,309514329630138468605683433504),(1221,1906744597028558015456429025345550),(1222,15168036999),(1223,3121473),(1224,3383643),(1225,2892123),(1226,1523835),(1227,109414096011096783904923746),(1228,3416379),(1229,2580767),(1230,707150362641645626),(1231,3083228352792009936454581633015870),(1232,1179681),(1233,80273610948732),(1234,122407096840658888262115334),(1235,13960339658),(1236,2292184651668613758796801482424334),(1237,11437499272096421175318),(1238,15200680133767549648956),(1239,516155),(1240,3547439),(1241,100617260753046),(1242,3416445),(1243,14020088509752073224252),(1244,14315123807345938333762),(1245,13825335326),(1246,13825335360),(1247,1103498469489172659),(1248,56826413437437686706446470),(1249,98967590600734),(1250,133606032556210),(1251,16309330098),(1252,103366643826827),(1253,13023694084103609909280),(1254,824241204979908742),(1255,8670811988390934077609),(1256,36876591285657796515979286),(1257,1062978718233223343),(1258,133606502391978),(1259,272366455901177885670229934094),(1260,3383631),(1261,2892111),(1262,15705161839),(1263,3416411),(1264,133606435078322),(1265,13960339598),(1266,2744607),(1267,7674777888649368436870),(1268,102266259095598),(1269,8929061902373466046630),(1270,15704383518),(1271,127556637876399),(1272,100617059385486),(1273,128656685785118),(1274,85766269542459),(1275,2474746158743703461522665216802848),(1276,8929061886975671803965),(1277,129758144053347),(1278,1053928081825734717),(1279,1425471),(1280,232752374496471756036974493710),(1281,13577853039093196914736),(1282,116560246309013),(1283,85768349671451),(1284,15369650290),(1285,842269899086766219),(1286,932347939015483531),(1287,2231297803637913398598737577820174),(1288,118761551216787),(1289,14295441555),(1290,2474746158743703447995371713904654),(1291,3481969),(1292,15704899695),(1293,116009685147786),(1294,1278045),(1295,129206173802669),(1296,71637230566332427821965454),(1297,117112015749264),(1298,14295900304),(1299,3383659),(1300,114363101986951),(1301,10588940065547563434032),(1302,11806208971939372072977),(1303,2231226007347207301631565392773134),(1304,6494024117452704669832),(1305,8375668589010365857926),(1306,96768768458887),(1307,118761148563591),(1308,70725776441690401662427196),(1309,102816753819802),(1310,2474614922591174970216066593325082),(1311,2028404386284037923462673126735878),(1312,16616688737389691836617105506075492358),(1313,747749033136291575730863915022),(1314,272366455901177885670498369550),(1315,936862532081139847),(1316,37781330205425513064038426),(1317,6863008486290155315225),(1318,279803768724178326555694850080),(1319,129207784136843),(1320,129207784038539),(1321,1058448728581857422),(1322,3481963),(1323,103915594293390),(1324,14020088509750865256508),(1325,11585073225236054728730),(1326,122406174417886809864421391),(1327,95667175825457),(1328,128656685785135),(1329,14020088508102268911676),(1330,14094557334),(1331,13577366650333239574576),(1332,13893189774),(1333,702630265642000443),(1334,14094229639),(1335,12765628834750780792858),(1336,99517681959056),(1337,11843359167465380003882),(1338,8707628864760642625600),(1339,14352044302795322777610),(1340,128452869835063674763034666),(1341,4807354485715094538661062613786638),(1342,1094477526070509718),(1343,1094477526070542490),(1344,1058448728716075162),(1345,1967626492090138453476072975892512),(1346,932353984919879819),(1347,3023201),(1348,2535603290470436059053096738095136),(1349,8154384215269987958920),(1350,29319808829427026774695958),(1351,1094498968359362743),(1352,1062978718233125003),(1353,86441110967250403264249873),(1354,35667259696244533498601534),(1355,309520677191744295698673778750),(1356,14027399334),(1357,122105197422654854925770786),(1358,96718677547956825762299933),(1359,94904624852840169098043423),(1360,13356005721448725102666),(1361,6936818045462168944774),(1362,1053937981860438159),(1363,73449180359619889538875526),(1364,134702725243050),(1365,240186966941153587736965496854),(1366,86441664356061815668711446),(1367,12765709902292852490266),(1368,114363102093451),(1369,240188176272918688670088126495),(1370,302086689431369227345535959066),(1371,1099011914909311159),(1372,124257230577833),(1373,102816485294234),(1374,133606435012778),(1375,70729872118832601561677962),(1376,102815746965565),(1377,100617260753031),(1378,61057026490673648194666635),(1379,14020088505352482938909),(1380,14497235151),(1381,15348240573359454928958),(1382,1026934524561440903),(1383,309520677191744295699076333600),(1384,15200680133768086650940),(1385,309519165923712737481087778833),(1386,15771516958),(1387,6936818041062713122950),(1388,109412398870107956041179215),(1389,96718234826095207838384153),(1390,302093036956018485656063131674),(1391,2474746158743703448008567464280086),(1392,14497235079),(1393,113813010571345),(1394,73148424621736776397291639),(1395,15168102569),(1396,130870573684138420438614038),(1397,1967626492089843292043600120201230),(1398,111225344855148633803726895),(1399,824256049930616982),(1400,116010826260627),(1401,133605830877365),(1402,133604757119154),(1403,73450656103665879947215002),(1404,123615100291544634567647238),(1405,8375664084311025746090),(1406,7708107968796210687353941775523872),(1407,14093967383),(1408,2474746158743703447995371713937430),(1409,1851593),(1410,15975173135897138233376),(1411,124806986391724),(1412,4381371893276842621978680744296462),(1413,940872213290275484610427584563),(1414,117269494144196338226946082),(1415,14496096279),(1416,792729753094414482),(1417,277331515939597768003812868140),(1418,119310703312950),(1419,111225787599531549674766416),(1420,14496194583),(1421,2292184663456304623366733671301152),(1422,1099011912359174291),(1423,544757697290793403921059741836),(1424,846779546028318867),(1425,15570616455),(1426,1522279351784644626),(1427,827042477755639694477195034696),(1428,1906744597028558015456429025345553),(1429,1094478076094660755),(1430,96717644530288698296041497),(1431,114852565098911132782780508),(1432,14496194631),(1433,7969754636150751002769),(1434,133055404212422),(1435,133605830910133),(1436,133606502392010),(1437,118760544854169),(1438,3874140543242431954978),(1439,8966135552099978002614),(1440,2535603292888472296343975930331168),(1441,62266395009593959575568431),(1442,113261912383542),(1443,133606435168462),(1444,14496743559),(1445,1089975025887764626),(1446,8929066404872709161106),(1447,279807093454708262015361998880),(1448,15200409884801068564512),(1449,38884097503743259509086480544305872943),(1450,1058449279075721355),(1451,13577366650333038239821),(1452,129202415288454),(1453,96768768483463),(1454,1094477526137757862),(1455,149742021776428379185522996738944579846158),(1456,1058449279075868826),(1457,309514329630138468605683425297),(1458,2150183021712667094620374800023562),(1459,14564245670),(1460,8670987639772255961227),(1461,133606435135701),(1462,1044959370579132584),(1463,8929061901822569136274),(1464,15302598860),(1465,13577312602188029493265),(1466,96768768688297),(1467,11806479192865622130720),(1468,11806479192865622065184),(1469,8929070911221921120426),(1470,103366643761299),(1471,128656685785184),(1472,1022419930287661190),(1473,86441553689108172293513230),(1474,108863933431958),(1475,977381181140508729),(1476,114363102011527),(1477,91280061088855168773382158),(1478,118760544723082),(1479,103915862720668),(1480,103915862761628),(1481,7969714102104837218440),(1482,98416425255046),(1483,8966135548799832473746),(1484,8929066404873044705419),(1485,101167352111254),(1486,788210208669253766),(1487,1017922379652120710),(1488,83569394008097),(1489,15168299174),(1490,927841585306673206),(1491,1017927327454445702),(1492,837748699420827695),(1493,129204025663563),(1494,2474746158743703448004168880832550),(1495,11437499272096421175334),(1496,1876175),(1497,15570952358),(1498,1058470169796755610),(1499,15167774855),(1500,14497161366),(1501,124255955247239),(1502,1099011909875818634),(1503,65288783476248604570755208),(1504,113259361722383),(1505,279803768576604378913216659487),(1506,101167352135855),(1507,702630267789516861),(1508,309519165923789313519502458912),(1509,106390084249006641569333277),(1510,1906707451875354951930071384006670),(1511,927841582420713487),(1512,792729752087707787),(1513,927803650880184367),(1514,927820695659610193),(1515,113253993013263),(1516,1089970077414260850),(1517,8412526042313250930856),(1518,846779546095444138),(1519,846779546095444141),(1520,85222285762590),(1521,1026919682631098536),(1522,98967590600768),(1523,68915671624569631903293594),(1524,58829174300736),(1525,133606434980006),(1526,133606435258534),(1527,102816753819818),(1528,101716571013289),(1529,15167963207),(1530,842269349196808334),(1531,113259362132049),(1532,10469777501),(1533,102265051127866),(1534,128656685785152),(1535,12322906976431257542726),(1536,55500015417953798553689371923616022542),(1537,932341339932188702),(1538,833262699832221838),(1539,927840490828922958),(1540,12214730815),(1541,828762948898177171),(1542,113256207884318),(1543,972892980448002194),(1544,124256626532487),(1545,792729753027223687),(1546,85765866643483),(1547,133056612335782),(1548,96768768532615),(1549,101716235460671),(1550,6510321694),(1551,129207784276138),(1552,13577312602188096602159),(1553,86443951909967786085179406),(1554,564555066033151200969620537478),(1555,8389615646),(1556,65289410570967669760229521),(1557,29319808793398229755731982),(1558,101167352119471),(1559,6510297121),(1560,15168037033),(1561,896305464738879200475201789994),(1562,819740354534367366),(1563,12765561280206010277919),(1564,927826745054322822),(1565,103366643605651),(1566,101167352135833),(1567,124806650757288),(1568,8412557571359201657000),(1569,8412526040113757872262),(1570,134706416476340),(1571,1089956880120168541),(1572,500184299868763656465291255862),(1573,1058449279075877039),(1574,56826413423923039533088822),(1575,1012654900665982928595003260938),(1576,10201341985),(1577,96218407903275),(1578,15680241426590985486383),(1579,13023910279976810053679),(1580,8670811983992216232071),(1581,129758144053323),(1582,101167352037511),(1583,1094478076094898346),(1584,101167352135827),(1585,1094477526137757831),(1586,68915671629080378624761991),(1587,128655343706227),(1588,98967590600800),(1589,6862891406993494630427),(1590,225993278109537287556041821817481411195216556070158342),(1591,1094498966815842487),(1592,579399463072727336277313445930),(1593,11806208974138932191257),(1594,1099011912090706067),(1595,102816485187731),(1596,197919140020263),(1597,101716973510795),(1598,927794302950825999),(1599,23878056036510077672480790),(1600,10588994098295986184221),(1601,28412155089900787583860753),(1602,532543),(1603,516143),(1604,927843239607869518),(1605,1099011913835569335),(1606,972892980448223384),(1607,14496981139),(1608,106390084321065885076029457),(1609,936862535503716491),(1610,122408351372412926619615298),(1611,2373324208112046637570628149190690),(1612,50184401271321309864566001267208716326),(1613,123315045737123898500644930),(1614,6863017558368784269427),(1615,23878683284360327426474001),(1616,911230258777000025374033780768),(1617,827014672461802074852372824078),(1618,747778047577539430146952740902),(1619,129207784300683),(1620,96218677100593),(1621,28412155107915186093342737),(1622,21763284487978060213207046),(1623,16616688732437931716369072554770653190),(1624,12802549347244810297376),(1625,950361788171845811),(1626,963141229284086599958348816394),(1627,309514329630138465305336471574),(1628,842259452384034912),(1629,11843327642267988451354),(1630,27808651527885493341773846),(1631,16616688715105260009099230419714457615),(1632,86744486120295427717021710),(1633,927827291655487521),(1634,66497856761726133561598091),(1635,963137300016940955029874106391),(1636,309520677302411235046854090784),(1637,86441553765684210439553055),(1638,8929061902373466005673),(1639,1058443230822129803),(1640,1007728),(1641,35667370399225323417223200),(1642,1982587),(1643,842272098311438490),(1644,70729023284802011896602667),(1645,14056927926662726017056),(1646,960671696029278924051612762146),(1647,932341341542989959),(1648,7449960538),(1649,12323321316393806856271),(1650,13356496605560697380894),(1651,1002758937318736161087940681743),(1652,788225053955334286),(1653,842269349196734606),(1654,708130115142863273691581767702),(1655,20273120539860895765709081796495663136),(1656,8412526040113757782171),(1657,96719821246089395754623008),(1658,10552627567043258761263),(1659,13825335343),(1660,702614320642777113),(1661,13614206086488030568480),(1662,1288115264999620655),(1663,34156139369260889183739936),(1664,6899884019420209848474),(1665,104576695564622343550132250),(1666,79171347521552),(1667,85769423691837),(1668,85769423413275),(1669,1067482319471222954),(1671,2535566147130843135409465820684302),(1672,2393596708452654241307068840796182),(1673,73450877460084016599351430),(1674,842273747645841542),(1675,20771215915288153484462613428554760226),(1676,66498483964537087903039633),(1677,62870046285209169762017416),(1678,34760676020988159155691546),(1680,11843318655411913613344),(1681,62266653421680964301078556),(1682,810742502202245148),(1683,98967590600816),(1684,940905159617958040129805975630),(1685,128649974784093),(1686,13825064993),(1687,133603213631623),(1688,842258351462817825),(1689,1026919682966642856),(1690,100063545024542),(1691,133053121749022),(1692,133056611958907),(1693,648580475258642513),(1694,927843781712404495),(1695,1053944574902657067),(1696,1288131756331106318),(1697,83570400698401),(1698,837753100084658209),(1699,83569393803297),(1700,98967590600794),(1701,8965896792591458459712),(1702,128656685768782),(1703,114856586867424867289514044),(1704,20273120539860895876520164922873069600),(1705,66800715464475091397607563),(1706,102262903136283),(1707,5801229703863789675972701595099158),(1708,124806851911818),(1709,8929151952371149709393),(1710,1053944575707963435),(1711,14497210518),(1712,1058470170803527819),(1713,1026940026280861838),(1714,837755296490446875),(1715,111225787599529899735777297),(1716,86443951909967786085179414),(1717,124257096310953),(1718,702640713217220636),(1719,14020579407057715413052),(1720,309520072249205631669158510624),(1721,8929174493463661822102),(1722,114852565058373787260248124),(1723,100949475383920686996774982),(1724,3793251349084550596275806618779662),(1725,6936818045460759527558),(1726,842258351797813276),(1727,13614206068893428342816),(1728,55616380669045303061651592),(1729,102262836568097),(1730,657601420891791393),(1731,62871558931738411075223692),(1732,66497856869826268782346380),(1733,788223403681267761),(1734,133605830647955),(1735,104580717400684026562592794),(1736,97019654687312215718232095),(1737,15368724513),(1738,118759068393607),(1739,70729798237272470224715911),(1740,118761148465286),(1741,111225344864161882050142255),(1742,896305464738879200474060775471),(1743,129207113482447),(1744,684626315714240545),(1745,6862837375893064073265),(1746,1058448728246075526),(1747,12766200854577834328090),(1748,128657693196491),(1749,128656685785167),(1750,1032512722525062653178502676506),(1751,648586521364127759),(1752,14496768135),(1753,15704342561),(1755,8965964399369407144070),(1756,737313),(1757,104878927046553096636031055),(1758,4381309993554684600886126585700412)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561499,get4 s2561499 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561499 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5b41bc82350db1 0xac27a85051686 0x28cc6978927000e 0x14ac220845b08c6) (w 0x12bc25e84d10bd6 0x277434685cf04b6 0x14b40b78549076e 0xae4b185170166)) (q (w 0x5b653785871b1d 0x1e343748d2d0f11 0x227c465885d1a9e 0x3234007877e84b7) (w 0x2f045224585981e 0x1d2c11588a9120e 0xdec22d823500ca 0x13442f581cf0a56))) (q (q (w 0x27742c284af097a 0x249c00380b3076e 0x145c2a48a3918a2 0x35e4045458792c6) (w 0x11448389a11782 0xd5c30e813d0bce 0x277449380070b0e 0xedc12d8a390afe)) (q (w 0x145c2a4868d0166 0x80419a408b92c6 0x22c2c3c2e7160e 0x145c0598549076e) (w 0x30cc5a088fc8117 0xdec2f882350bea 0x258c2a08729144e 0x1fc1f18ca28db3)))) (q (q (q (w 0xda408e806f09e6 0xdf436c82eb12da 0x258c2a0872913b2 0x22a43c488f88db3) (w 0x1b64257893f0846 0x31442a087350dd2 0x258c1be854913ba 0x22bc3c489008db3)) (q (w 0x2d0c36c8a388f2f 0x1a3404584f50a0a 0x5dc0b8837d1b52 0x249c003817302ea) (w 0xe641cb8c3f0b0e 0x14b42a483b70056 0x258c0b785170166 0xfdc10185728117))) (q (q (w 0xe6461f857f0116 0x15241db802b072e 0x5bc29680b30a2e 0x351428283e48057) (w 0x16645338b4f0eae 0x27a421182b30922 0x226c4438897111e 0x22e4b1888b112a)) (q (w 0x5de0ad8159106d 0x18743c185f51a51 0x2f8c6448a270afe 0x20dc11a824b0852) (w 0xede4678b2b06ee 0x213a1f2ccdb14c5 0x92c39e8be3041e 0xddc1db883703da))))) (q (q (q (q (w 0x23142e781771656 0xf946d888cf106a 0x2cdc2e78b531a5a 0x232c464889f119e) (w 0x34bc6db43b790ba 0x96a1dbc3b70b0f 0xede28b83b706fa 0x1ecc2118bd51651)) (q (w 0x1b664b188e311ca 0x92c36c81bb0455 0x20fc08e823500ca 0xacc65c8b2b06ee) (w 0x228c493800711ca 0x108c04a8b0912c6 0x1c4ee88e31026 0x2a9a36cc963124e))) (q (q (w 0xfc30e473d82b6 0xfe2bf8c0f0bd2 0x241c4d08c7f0109 0x8942768a8b020e) (w 0x15bc2f481ef0442 0x15fc01f83570c3a 0x25b4032824b17c6 0x1cf4595837506ee)) (q (w 0x2cdc1ef81670a2e 0x59e1598862810b 0x118c22d80850db1 0x110428b808b076e) (w 0x258c493800707be 0x17a65c68574810b 0x161c042800907ee 0x1612042c5170116)))) (q (q (q (w 0xf9425789a11666 0x228c4728c690ce6 0x249c00388e911c6 0x36f43dd458592c6) (w 0x327c11587b70f6a 0x2aa2c3c23500ca 0xdec037803f1666 0x26842c3403f801e)) (q (w 0x8d4032822b18e2 0x16146898011007e 0x258c4938007166e 0x4201fc39906fa) (w 0x2cdc01f8d1315ce 0x15fc2b8403f8732 0x241fb800d171a 0x5d41cc8173007e))) (q (q (w 0xf7c1db808502e2 0x2cdc231845b0882 0x344a01fc5170116 0x2545e640858e7a) (w 0x2e1c40987d30566 0x258c451887911ca 0x1f640868cec8157 0x5c64b188811036)) (q (w 0xbe41368319003d 0x29345a787890aae 0x5ce0e082b310c6 0x5cc2b88ce31151) (w 0x5c42488ca503de 0x1ba44d8894913b2 0x267c2a087350e52 0x2f8c107857f0156)))))) (q (q (q (q (q (w 0x137411a824b0326 0x21439e800f06ee 0x1c5a18b3713ba 0x14146db84f5124e) (w 0x67c055408592c6 0x2ae45188130fa6 0x31442a0899302d9 0x13d45a1813f0156)) (q (w 0xc8c600416d92c6 0x15c433080950a66 0x5ce4b1849103de 0x5cc652823506ed) (w 0x25244ec8a1702e2 0x1cd4394872f1362 0x64c055899f0a82 0x1c5a1816d09ba))) (q (q (w 0x2c1fb8d2f124e 0xf7c4ee8517010a 0x141427a8b3708c6 0x298c454408592c6) (w 0x26d43cb81710f12 0x1cd439586e91292 0x1c0558c510a82 0x96c28284f5124e)) (q (w 0x2a3a055c9630d1a 0xdf405582e701fa 0x14ac045803f010a 0x145c0b7802b0fc6) (w 0x36a4346852d0166 0xfe4c287008057 0x15dc1a58c2f19f5 0x219c1fb82090ae6)))) (q (q (q (w 0xa842a48996810b 0xaac0fe8c31144e 0x35bc3a38d490f06 0x2141be83970732) (w 0x236424888d70b32 0x217c6178b4e810b 0x23642cc88d1010a 0x237444688a111ae)) (q (w 0x2cc28b802b1182 0xae4ee868d0a5a 0x72a042c1a502a9 0xdf45ee408b84a2) (w 0x2932055c3bb0556 0xa4a059c1b7068a 0x356207ec2b31a7a 0x2d1c015415584aa))) (q (q (w 0x22415e8a008057 0x2ac1df416d92c6 0x5be66188c28157 0x24ca0b9c26910f1) (w 0x20cc409417592c6 0x1fcc47188e50f66 0x1a462f41a591a2 0x11ac575420f8816)) (q (w 0x150a12dc96308e6 0x2524394818d08de 0x96c28987251322 0x4640e5425b92c6) (w 0x28f2134c33d1586 0x2e6c19e833f0592 0x258c0c543b7840e 0x63e4b1818e8317))))) (q (q (q (q (w 0x15021efc9630a89 0x258c0c6446b92c6 0x6264b18188831b 0x6d20c8c9630321) (w 0x258c28941b592c6 0x13764b1851088df 0x150a287c9630a1d 0x258c29f451192c6)) (q (w 0x14564b185148a27 0x11e223bc96308ed 0x258c23a447992c6 0x11ee4b1847a88eb) (w 0x2852296c96312f9 0x258c507453f92c6 0x150e4b18a008a83 0x2a0a2a2c9631269))) (q (q (w 0x258c297457192c6 0x16164b18aac8a5f 0x24ba2c3c96315bd 0x258c379466192c6) (w 0x1bce4b187948db3 0x1e6239ec9631595 0x258c32c479592c6 0x10be4b1842e8cb3)) (q (w 0x2b723cbc963164d 0x258c580479992c6 0x11264b184488f6b 0x1bb2003c963000d) (w 0x258c3c046ed92c6 0x1f8e4b189368f03 0x11321cfc963073d 0x258c4a2444d92c6)))) (q (q (q (w 0x17764b185dc90bb 0xe0a308c9630c21 0x258c337438392c6 0xf4e4b183d28cdf) (w 0x308a42fc9631315 0x258c4f4492792c6 0x1cce4b18732925f 0x1a1a434c96310d1)) (q (w 0x258c1d3468792c6 0x1e1e4b18786874f 0x27da499c9631991 0x258c322493592c6) (w 0x7c64b181f08c8b 0xa2249bc9631759 0x258c33c428992c6 0x24664b189188cf3))) (q (q (w 0x320a4a2c9631955 0x258c34e497d92c6 0xa164b182848d3b 0x33ba436c96310d9) (w 0x258c68e498b92c6 0x25be4b1896e932f 0x2d7a432c96310c9 0x258c6b4499f92c6)) (q (w 0x27de4b18d5693d3 0x1f92500c9631795 0x258c6b847e592c6 0x28564b18b40941f) (w 0x10b2519c9631aa1 0x258c688442d92c6 0x29164b18cec9473 0xaa249fc963127d))))))) (q (q (q (q (q (q (w 0xb9419981cd005e 0xffe01783fe92c7 0x1a541c7230f29 0xa9c0034a8b854a) (w 0x1a544ef84dc954f 0x62c2088c6a955b 0x2b76044818e9597 0x26c56fcb711b31)) (q (w 0x2bae53489a70946 0x1a2eac02f0ba9 0x2c6c15582b30546 0x15342c6857711fe) (w 0x15cc0cf8345090e 0x34dc3ed84830aea 0x4540178035115a 0xfc4326865107e6))) (q (q (w 0xaf42a142a38622 0x34dc3dc810d0b1b 0x23fc2a68b9f0142 0x10c403f81b7068a) (w 0x2dc44738d630fb6 0xfc447984fd0a0a 0x2262580c2a30622 0xef4208837d15ae)) (q (w 0x17343b186e91292 0x41c32686511952 0x1ac033806d09e2 0x153432f8577173e) (w 0x211c24388ff11b6 0xf741518d99086e 0xc441f88b01166a 0x6640bd87fc964f)))) (q (q (q (w 0x1840358b270326 0x23cc3e282a31b32 0xfc459a84d50a02 0x22b440e8b011592) (w 0x12fc08e8a648547 0x2cd23e2c4fd0a0a 0x3c04d87c51446 0x29a44d383f10012)) (q (w 0x1f1628083110546 0x2072511c69f1b31 0x6d439a894912e2 0x1f6c25188ff0f72) (w 0x13d42828b7111ce 0x29a403f89a711e6 0x1f1451141b58546 0x6d61518a69036a))) (q (q (w 0xacc4a986b90a85 0xacc327864d0ca2 0xe4c32042a3812a 0x50465a46b98c8e) (w 0x62c0c786630286 0x506328831b0682 0x50e32386510ea1 0x1614190831b1479)) (q (w 0x1ff44fc81450286 0x161644c86470ca2 0x5b43a8cb0f08f1 0x1ff40dd87b90112) (w 0x27644c285110a52 0x141432686e10dce 0x12444818193115a 0x6d446688ff11ce))))) (q (q (q (q (w 0x1ff40dd87b88f8b 0x1f141df8a9d057a 0x23fc0c988ad0ca2 0x24ac28847c59206) (w 0xd0c294814113f3 0x1ca433a801a8283 0x243c1c886810e16 0xaf456e852d0d32)) (q (w 0x6e32686510112 0x50428882b71395 0x6ec3fe83930a52 0xd041a1801b0f72) (w 0x22f447887c50636 0x22b408f8651109a 0x239c24889030326 0x20740da88cd11fe))) (q (q (w 0x1fc67587b88283 0x2ddc23c82bd1132 0x1ca437489d9077e 0x19d632686510e6a) (w 0x14443e2c51d11b5 0xcfc1ab8ae50cea 0x1c24883e311e6 0x34dc45688ff0546)) (q (w 0x19440da88cd0622 0x1ce416088048ceb 0x3842b48ae50092 0x4ec09c861d0462) (w 0x5044798c450cea 0x1c27883ef1692 0x141427688ff0546 0x23341888d37115a)))) (q (q (q (w 0x1612024c651036a 0x3fc18587391392 0xd5409c830501ee 0x22b42828b490092) (w 0x1261888d370282 0x19441dd8d2111fd 0x2b5a07bc1b5119a 0xe143fe889902b6)) (q (w 0x5ea0a0c37d0726 0x1f1429a430580ea 0xaac35688fa8b0b 0x26d43dc83bd14c6) (w 0x1cd4395801b0dd2 0x3dc38083410686 0x41c08f884d11e2 0x23fc15180070282))) (q (q (w 0x19440da88cd1a6e 0x12408a81130e72 0x14b200dc311115a 0x6a024c089057a) (w 0x6e48188e70f8a 0x6c69b81a711cd 0x1bda00dc311115a 0x11e207bc4f709f2)) (q (w 0x111407b414187c6 0x31cc1ef8701109e 0x1c2c370872908ee 0x150c34c890f0576) (w 0x4343268651031e 0x3da33ac3450922 0xf7c380884f0892 0x1934370872918e6)))))) (q (q (q (q (q (w 0xbcc57244498922 0x28fc44c80d319d6 0x243c0b1818b064a 0xa2415381fd0892) (w 0x23cc15582b70576 0x1ee432882a3000e 0x1fc086834502da 0x314433a8093011e)) (q (w 0x239c47f8903115a 0x22f4426801b0fb6 0x34dc0da88cd11e2 0x2be407b41638622) (w 0x111c47d89d31132 0x23c42e58a670b2e 0x107c326884d117a 0x26140c583df0ec6))) (q (q (w 0x1b8437386e9121e 0xc92223c651077e 0x31cc5bb818b051e 0x1c3c37489490d9a) (w 0x11c4223828902c6 0x1c1a28491021a 0x24c04786510546 0x240c4568c510cea)) (q (w 0x6c3ed88e711fe 0x233447888bd109a 0x58e1888d37036a 0xe3414480d30649) (w 0x31cc5bb83bf0316 0x194437489490d9a 0x1e5a069c345021a 0x13e429386a10df6)))) (q (q (q (w 0x1cd41ef870109ee 0x24c0b180d30e1e 0x31442488675011e 0x239c47f8903115a) (w 0x213445e88f11a6e 0x6d446683110c9a 0x1a00dc01b0fb6 0xcfc15580d3985a)) (q (w 0xaac15a80d282c7 0x1e240b183ba81a7 0x24440c64163877a 0x28ba0d6c145035a) (w 0x120a0dac64d0ca2 0x1d440c742898136 0x1934328890f13b2 0x2544f188cc851f))) (q (q (w 0xb6c630432580fe 0x112608c8a10888f 0x240a238c2b31159 0x239c32885350a3a) (w 0x144422785ca8ceb 0x113e24b87290eae 0x47c27d86070e31 0x46c51b44fb8036)) (q (w 0x1fc47989788d5b 0x1bee40e8095119a 0x2614288851b11b5 0x1c6647384970ec2) (w 0x1c642e585a11205 0x1c66473864d092e 0x26e432d814d11b5 0x1bec083818b0e32))))) (q (q (q (q (w 0x213445e88f1121e 0x239c45681a70ca2 0x1bee40e808d0122 0x1bdc1a4884f1205) (w 0x1b8422789530f12 0x193442688bd11e2 0x315238cc8e7115a 0x26e43728c79092e)) (q (w 0x15c32d83bf0e7e 0xa4c084810b024a 0x1bec0c78295031a 0x1f6c38c890f124a) (w 0x213445e88f109f6 0x22b40d3864d0ca2 0x11e227dc8e7103a 0x146c28846fb812a))) (q (q (w 0x13ec47f47198912 0x1cfe24f80b689f7 0xcdc27683071889 0x272e12482a0860f) (w 0xf7a39cc1190e71 0x1a0439480b7024e 0x1a6448782bd02da 0x63c3dc8d5b119a)) (q (w 0x194403f80990146 0x129a05bc8ad11ce 0x30b4441412788a6 0x1b453449e38036) (w 0x28c00d888313e2 0x1ce608d87389423 0x284600d88831422 0x28be00d87391105)))) (q (q (q (w 0x15dc24889731205 0x95444c854d12f6 0x23fc05b89f104a2 0x69c4f182ab0c9a) (w 0x233447388ad103a 0x284451781170fb6 0x2e6c00d8883020e 0x27c205bc01b1106)) (q (w 0x28c4f849e380c6 0x28be0a2818c9423 0x25ea51bc1090ccd 0xd345ec82490a9a) (w 0x185c00d888306a2 0xb043674a3d816e 0x324438087b9119a 0x1b9c4c288db0a3a))) (q (q (w 0xcfc44c8b770d9f 0x6dc1a8834d17b2 0x6c44183530fb6 0x23fc05b88ad11ce) (w 0x2aa580ca3d1206 0x240c51e8b010d9e 0x2f643ed81b711fe 0xcfc1a6835106a6)) (q (w 0x22b44738651016e 0x333205bc01b1106 0x33040c746cf8452 0x2072580c087147b) (w 0x22b44738b27834e 0x243c39483de9653 0x2d0652284911667 0x19d25a1c2130521)))))))) (q (q (q (q (q (q (q (w 0x22f446d86a7134a 0x6c5948107109a 0x2dc435881d0122 0x13dc27d4675890e) (w 0x2dc43588e709f2 0x21ac33a8324968f 0x2d1a192c81d016e 0x121c1ef88ff08e2)) (q (w 0x239c04d83f10906 0x1f6c39c80b710d6 0x1ca400d8883022e 0x41c192818f121e) (w 0x19d6328881d1652 0x13e41ebc4f707ad 0x11dc1ef8511088a 0x6c35344458c9a))) (q (q (w 0x1ce628c88da8d4f 0xf5c23586a70dea 0x2334222848d0912 0x239c45e88f10cea) (w 0x6c44181170fb6 0x243c39486990e16 0x2ca40838325031e 0x1bda192c651103a)) (q (w 0xf7c235849d0e72 0x22f408b87db168e 0x19a4473801b1106 0x25f42a0821305f2) (w 0xac45808263109a 0x23c445689450c9a 0x21c0c7890f0e52 0x2dc43583250f72)))) (q (q (q (w 0x194440e8b29020e 0x126427d83de87af 0x1ca41eb83d107aa 0xac4043818f121e) (w 0x2ca440e83250f72 0x22b44738651020e 0x2902192c0b710d6 0x33402b80230426)) (q (w 0x63c0c682950526 0xf4617c89491362 0x33401180570ccd 0x29140c682950526) (w 0xf5604a890f124a 0x1c3a1ebc7c51205 0x1bec1df83bd07a2 0x13c414783e30dc2))) (q (q (w 0x194442688bd11e2 0x13d419288ad0c9a 0x207405b886b012a 0x11163038662851f) (w 0x172c17c821d04da 0x1ba450b83bf077a 0x1f941ef87350e5e 0x1934328884d11e2)) (q (w 0x11c445688e70036 0x13ee05b886b11fe 0x25e233ac21d1679 0x251614a86a780fe) (w 0x23cc19f833b03de 0x11c4192864d0ca2 0x124446680b710d6 0x220c47f88e709f6))))) (q (q (q (q (w 0xf5c473497d8036 0x23cc10b89449483 0x11c4192864d0ca2 0x23fc27d8491119a) (w 0x251647380b710d6 0x15ec3a087390d41 0x126c45e88f1128a 0x261423584fb092e)) (q (w 0x21ac47f89530dce 0x1ce647388ad016e 0x17224a2c63b1205 0x261423589450e72) (w 0x19344be89530dce 0x2dc4358471115a 0x11aa39cc8ff11ce 0x1ce43b089851482))) (q (q (w 0x97c59e473991ce 0xbe42e4893d043a 0x11ac1df8945067e 0x24944c286e10eae) (w 0x213447987390d7e 0x6c441864d0ca2 0x21ac2388325115a 0x239c27d849b016e)) (q (w 0x2d0c00f44fb91fe 0x22641c28902803f 0x15c227dc8ad09f6 0x239c32884fb07ae) (w 0x21ac47f8471115a 0x124414744fb816e 0x21ac47f847111ce 0x233205bc4fb016e)))) (q (q (q (w 0x13ec27a80b71abe 0xf441de40b7864a 0xa1a147c6e9077e 0x1872143c6e91362) (w 0x2c9c05b4307860e 0x4f205bc8e7115a 0x322192c17b09ae 0x1b6209bc13709ae)) (q (w 0x11c60c883d19292 0x164a27dc15311b5 0x26c68d473988ba 0x25164da873c8ec3) (w 0x262a4bec00f17a1 0x8f43cc498b8746 0xf7c4ed84789483 0xe4c3c449db8922))) (q (q (w 0x15c615985709603 0x24324c5c5b51315 0x243664385b5056a 0x732593c51d0a1d) (w 0x6225a1ccdf0146 0x38c1bd41899292 0x10f42424b4785ca 0x172c3828478887b)) (q (w 0x27bc2cb849507c6 0xaac11689d30f56 0x273c03f80670132 0x227c0fc8655129a) (w 0x221c12888ab05ae 0xb5e4ad89ff135e 0x9440fc8d6b0541 0x256c4ff89af110e)))))) (q (q (q (q (q (w 0x46c41782d70a9a 0x7e45ae84ab0676 0x256c4ff89af110e 0x25864b088aa85af) (w 0x22bc3f5837d028e 0x202c4538be71546 0x221c128800912b6 0x22ba4e7c9ff135e)) (q (w 0x267a4b0c37d12c2 0x22ac3d58089092a 0xccc620829f0582 0x1fac0ca896106e6) (w 0x273c09f806302b6 0x256c4058655114e 0x27fc4d7888704a2 0x256c08b88a1020e))) (q (q (w 0x624392429f85ae 0x6260a38977032e 0x195c0ad8d0117c9 0xaa20cbc9af110e) (w 0xccc62082a1199e 0x278c1bd465784a2 0x229c14f88a90cae 0x221c12882d712b6)) (q (w 0x25da14fc9ff135e 0xa7c5cd42d79b76 0x20ba14fc9ff12b6 0x221c25586578236) (w 0xa7c4b0c95b135e 0xa7e4ad89ff1736 0x221c4b082511421 0x227c4ad89ff135e)))) (q (q (q (w 0x256c4ff8b9b053e 0x256c4d989fe853f 0x52401989ee92c3 0xb9419681cd04ce) (w 0x221c453896105b2 0xa7c4ad89ff135e 0xcb45c888048293 0x241bd8aa317ce)) (q (w 0xa7c4ff825106a2 0x52403188a712b6 0x256a0e6c9af110e 0x52412881cd13e2) (w 0x5264ff89af110e 0xa840e6c27717c9 0x94c5f783731836 0xcc44ff89af110e))) (q (q (w 0xa7c4ad8149065e 0x227c0c487aa92c3 0x65c05180990fd6 0x1fc08389ff1016) (w 0x256c0a4832f115e 0xc240e64189853e 0x62441780e306e2 0x306c15482a11142)) (q (w 0x27fc4d7888707fe 0x256c0a4832f0662 0x6264b088a9053e 0x221c0c4825104d1) (w 0xcbc19889ff135e 0x52614f895b0292 0x143a0c4c60d0be1 0x1c1423b419793be))))) (q (q (q (q (w 0xa7e1a88336839b 0x3221b8c2070ae9 0x14524b0c27704f6 0x25240c649778e3e) (w 0x34612499f8e1e 0xd545f149cf8022 0x9941b249e386ae 0x25ec003426584da)) (q (w 0x28464a6800693ff 0x2d4e23b89e51525 0x228a4cfc99f08ed 0xeaa5afcc51033e) (w 0x2d425d6c15312ee 0x266c1b24b518cc2 0x2f2e64281489337 0x27a64f48acb1119))) (q (q (w 0x21e43e98a071225 0x114c21d4acb9146 0x67c489443b8b1e 0x33dc1598b1a9227) (w 0x2ae12980aa9637 0x19625e6c2bd0779 0xaf42e54bd1942e 0x303e29086449803)) (q (w 0x1cf260dc24919d1 0x51c1e945e18bc2 0x308e1048c5887a7 0x1a582cb050db1) (w 0x1962516ca2d0156 0x14742354a7994f2 0x30be488818a984b 0x21621185b70109)))) (q (q (q (w 0x77a62ac0f502f5 0xa42634c50d01d6 0x1ba44d883bf0632 0x6d2635c64d0ca2) (w 0x25432785430646 0x62c09f8af698e3 0xefc1de831b06fa 0x31fe32886e91292)) (q (w 0x2b42641ca550cb1 0x2b4631085990cc2 0x8b403f81410ae5 0x5060fe8b750552) (w 0x87c20484c704dd 0x1b042e58511016a 0x127c227873f0a5e 0x1d5c35f89850d06))) (q (q (w 0x16d415a8295124a 0x9be28e8700843f 0x1442177c0ed05dd 0x6439f4409893e) (w 0x322624883de990b 0x359a64fc20919bd 0x1c343ca4ca5857a 0x18b42118a789957)) (q (w 0xe5c5ed4cb58b6e 0x108c28a4bdb8732 0x33064a286429973 0xa5414b8cd91751) (w 0x2d4e0448b529753 0x19ba661c06d0909 0x18ac3304cc98a52 0x16cc5194ccf935e))))))) (q (q (q (q (q (q (w 0xe143128cc09467 0xf7c340872e9983 0x12744dc4681816a 0x2c3c23d449d8932) (w 0x1fec0cc881a961f 0x2fc413b8d2699b7 0x81c671c3090542 0x2a8a674cb9b04a2)) (q (w 0x33a400482a900c6 0x27c2674c20704a2 0x29f42a68ced976e 0x2e6c1a88d27048a) (w 0x33a4172875505b2 0x24445494cef840e 0x368440d813f145a 0x31646718b610f6e))) (q (q (w 0x91466f88cb19de 0xcfc1a983511a4e 0xb643aa88ab1736 0x2f2c674820705ca) (w 0x2641634a2d9366 0x944549c8050552 0xd341a88d2699bf 0x33a661783ba99c7)) (q (w 0x2f2c1be813f033e 0x41c1b9837b1036 0x914516832f067e 0xd4c3ec88ab19c6) (w 0xaa4031896299c7 0x46c3aa49638666 0x33ee5168cef8232 0x2a8c0d3837d0a59)))) (q (q (q (w 0x2394455807f0556 0xcd415482a112c6 0x246718a2d020e 0x81c40d8cfb04a2) (w 0x21a61c2886892c7 0xb12516cc830b15 0x225a162c1dd03b6 0x1b62551c8d902a6)) (q (w 0xb443cc4ae995d2 0xacc14847998c0a 0x320664083d299c7 0x1b264d586c916ed) (w 0x17ea0d6c9af0359 0xe14660863f099a 0x2bb22fdc6610f06 0x8f449b49ab8cda))) (q (q (w 0x226405b88fb1a72 0x1a9e08386a699f7 0xd0c1c08caf0319 0x24d44a481110682) (w 0x32be36c853f16a2 0x23cc680c10712f1 0xd8c1bf86629a1b 0x3372688c18703e6)) (q (w 0x34443da85870296 0x337636c8671147e 0x1652686cd0d0315 0x3372688c43704aa) (w 0xe041a1808f0126 0x1b841de83bf195e 0x14143ed4caf8cc2 0xebe1d783c09a27))))) (q (q (q (q (w 0x21c24f8a2b0319 0x28ae37087888783 0x1e220e6c1cd0b95 0x6ec61449ab9356) (w 0x144428484769853 0x8d442f45098c92 0xd1408685429a37 0x347e0c6881c9a3b)) (q (w 0x94c15282211299 0x94c1618b749a4f 0xd140cf886c9a53 0x34de0ac817890db) (w 0x2a9a69cc09508f5 0x233a553c2ab0566 0x1226a2c8e90a72 0x139c2b940498346))) (q (q (w 0x26fc1ee85ae9a93 0x1534273861d0b26 0x784618859d0afe 0x19c128832f05ce) (w 0x337c13b8ad69aa3 0x3544031802f185a 0x1e1a66fc333065e 0x2d7c4094d518922)) (q (w 0x29625afcc510fa6 0x207a628c3bd131e 0x2064407881b084a 0x356e1598a669aaf) (w 0x345239cc4530e71 0x56c5f34d678236 0x35c664387949ad3 0x228c47284b51b35)))) (q (q (q (w 0x36a62bf877c9b43 0x203c44f81a90a59 0x22ac68383bc9b6b 0x233c580889e9b77) (w 0x22ba6dec8cb0fde 0x232a6dfc9010566 0x59c4054bd397a6 0x59e40d880f1026)) (q (w 0x23943fd8a8d11b1 0x243c51588a29b83 0x2302515ca451682 0x28ac3f788c3151a) (w 0x30740b34a2b9b82 0x15fc5f341679026 0x33f44db8cf4951b 0x1c3c3838949136a))) (q (q (w 0x241c5e08db508f6 0x12c0de841f12c2 0xf8c2a68117143e 0x2e3c0f085730ade) (w 0xccc08382e7143a 0x202a025c37d19ee 0x1ba44a483bd148a 0x307440949619796)) (q (w 0x29144f28d38936f 0x33d61598c5093cb 0x204c405881f1022 0x230267ecbcb1036) (w 0x233c461889f19ea 0x316c4f24cf59196 0x13ac57383e30a9a 0x2f9c2d78cfd19ea)))))) (q (q (q (q (q (w 0xdf41b5804b0732 0x17d45e58009020e 0x129c304860b0ac6 0x31144df83dd07b6) (w 0x33dc1738d6705b2 0xbdc5ea8dba8097 0xb42a686fb120e 0x13ac0de856f07c6)) (q (w 0x243c38586e1022e 0x2f2c083818b0d32 0xe4c67e402d99ee 0xbde40587df103e) (w 0xb444f81a919e9 0x18c02e815b05ee 0xdda016cbcb027e 0xf74253802d0096))) (q (q (w 0xb6462289bf07b6 0x359c2fa860b0c12 0x1df2016c2e70666 0x95c125854d15ce) (w 0x359c16c8563005a 0x56c182402d85ce 0x12e0c981b11342 0xccc1288cdf0551)) (q (w 0x157c54642f79ace 0x16be6a4861c86d7 0x15c4405460986d6 0x15c65e5881b1026) (w 0x23624f2c0630c11 0x353c6d087011946 0x26d450b870b0e52 0x1a5434c890f07c6)))) (q (q (q (w 0x2f2c0b3818f0aea 0x2a36313854d19ee 0x187427a8a2b0ae1 0x287c50e8a8d0aee) (w 0xb9c01689e5171e 0x1c199832f020e 0xbdc033807f1796 0x359c031837706fa)) (q (w 0x4c44df861c8ae3 0x1872098c32f0202 0x4c408184df09fa 0xdac19782d905ca) (w 0x6c46b380630096 0x170c30441038ae2 0xddc2b881b10206 0xccc19782e700c6))) (q (q (w 0x2f1c45141039ace 0x15c66c988e08263 0x26fc01684df0095 0xbdc0038d6709b6) (w 0x8b405f402d9796 0x56c5f380750462 0x157c0c981b11342 0x2fdc5ea88e48463)) (q (w 0x2584387847709b7 0x33dc4838bc11b6a 0x49e20a812689bf 0x31406181330379) (w 0x1bc20f84df024e 0xdac5c88b8f04f6 0x1c083837706fa 0x40c1188bcb05ee))))) (q (q (q (q (w 0x17346dd41279ace 0x2fc06082ab090e 0x1c045ea8c208267 0x6f409989071b76) (w 0x1ca46de81170836 0x1a644878a170dc2 0x56c50e81670316 0x8c4093813f00ba)) (q (w 0x359c00481070aee 0x2f2c17b800719ee 0xccc19785af0206 0x2fc4d0402d805a) (w 0x157c6d441038326 0xb41258257182e 0x359c19982d905ce 0xb641258da8805b))) (q (q (w 0x2e8a093c55f1ace 0xfc414441338a9a 0x8c60ad8a1c82cf 0x1df4031827d06ed) (w 0x35842b2857f090a 0x49c09984370b26 0xccc16c82e70abe 0x2eca093c02d1ace)) (q (w 0xb6093802d0666 0x2e8c53484370a99 0x2403b8416824f 0x4ce129859080ef) (w 0x234213dc3d10755 0x21216cc88f0c62 0x166445442f78a3a 0x30842e38dbf0566)))) (q (q (q (w 0xdae24a8478865f 0x1fea201c4030ce9 0x24ec5f182b3072e 0x8d41be81ef0402) (w 0x88c51d8be2882f 0x11c61d784708837 0x137e24284530905 0x5ea2d7ca1d14c5)) (q (w 0x175c52c45c3827e 0x26d41b187150baf 0x54c34a899913be 0x120a304c51d0756) (w 0xb419d47158142 0x12f408c84f29277 0x2ac41bd496187e2 0x106c19e472d8e5a))) (q (q (w 0x9cc1738bbd18ea 0x322c075840b14fe 0x2adc2b584f0937f 0x279619886190c1a) (w 0x28ae5a382731875 0x203c290819907c9 0x348c4678a8d9182 0x2f1e1be88c91196)) (q (w 0xe644678a8d0fdd 0x2324107837d178e 0x2adc645854f1436 0x1c100889f1196) (w 0x33d2546cbcb040e 0x83c1be839902de 0x18046218a2b106e 0x8040038a8d0bea))))))))) (q (q (q (q (q (q (q (q (w 0x231c6978bcb040e 0x5be17389e5066e 0x1e241de8d8b000d 0x6640c5890f0dc2) (w 0x4fc0bb87ef101e 0xb9c5e58b4706f6 0x20da4f2c107113e 0x301a515c9c91876)) (q (w 0xc244f2827306a2 0x29f45ae8a2b06fa 0x34bc17388cb02de 0x18345838ab682df) (w 0x27961078b5d04e6 0x62c34a8c0f115d 0x28ae40588a10fd6 0x204453ecc0f103d))) (q (q (w 0x1b8c487818b1afa 0x56c51589530dc2 0x41c09f820f06fa 0xdec03182a9000e) (w 0x2a365ae833f05ce 0x2a341dd8c2f1035 0x4fc0ad81b11456 0x2d7419f89e506f6)) (q (w 0x41c173820f06fa 0x1e244aa851093cb 0xaac4be8007099e 0x1ca43708487077a) (w 0x29f653e86e292ab 0x1e24155897d000d 0x204453e83bd151b 0x243c0c5881b1afa)))) (q (q (q (w 0xdf417381b112aa 0x25560ad813f041e 0x56c4aa81b11455 0x1cb4107837d027e) (w 0x310a396c10705ce 0x15ac2f786b30ac6 0x19403684850402 0x27943968a7f04e6)) (q (w 0x2712359c20f05ce 0x29fc139841b187e 0x106e184822305ce 0x18c242856b18dd) (w 0xcf419b841b00d6 0x1ace173820f0d66 0x1acc0e7860d137d 0x31bc17383370aba))) (q (q (w 0x72a396c2e7066e 0x2d724aacc5f1876 0x35645478c6f1436 0x34bc0b786b30e5a) (w 0x106c205416f9796 0x106e1738337067a 0xa3a359cbcd0f71 0x192e324864b012a)) (q (w 0xd44396c93b0669 0x83c4aa41ff83fe 0x9d62b08274841f 0x34fa49dc28913cd) (w 0x11a46d549558566 0x6e302801a937f 0x29124e2c00f1779 0x16ec37d49e58762))))) (q (q (q (q (w 0x279e2dd8d388df7 0xdaa515c9af145d 0xe84489436b8b66 0x244e1ad8cd88743) (w 0x2eb2517c62d1865 0x67c68e4a458c62 0x2c1e1d18ce294fb 0x25ba03bc1e100ed)) (q (w 0xec44fb496f8762 0x28e64d78a3893ef 0x28f24dfc9bf1945 0x16cc4ed4a3d8762) (w 0x2d1e0e18b6493b7 0x33020d6c1990359 0x16cc0e64b65935e 0x26a61d189a8839b))) (q (q (w 0x5c249dc0091275 0x18b417a41719812 0x1b062da86c085eb 0x18225d6c3a319e5) (w 0x10ac49946098c56 0xce619c8a648857 0x3f2000c9af0001 0x1a346d640fd8b6a)) (q (w 0xf562dd83d4977b 0xf02216c55b0859 0x18c44ac43c1856a 0xede4d783b692b3) (w 0xa3a06bc62d01ad 0xe8c143428f874a 0xe961d9844a850f 0x2c1a225c5b7145d)))) (q (q (q (w 0x16d44324a2f8b6a 0x5b60d1816c90cb 0x26a2568c5b115a1 0xec45a049a98b6a) (w 0xce61f88338960f 0x3f212dc65504b5 0xe8c58d40fd8746 0xf561d883d48747)) (q (w 0x322206bc51d01ad 0x2540034b1b89ea 0x7ee05281fa9683 0x18be45c862f1111) (w 0x2e325e3c4a51711 0x2edc1f880091ac6 0x358a5e6cba71746 0x7bc5c689a900fe))) (q (q (w 0x301e0f7872c97ef 0x207a604c207000d 0x114c21c4c0f9b5e 0x46c08c81dc8873) (w 0x6ac67c87d2982f 0x19240a3825a8357 0x137438f818c8c93 0x2de426286e28e3f)) (q (w 0x12bc26e4c2f870a 0xe1431485509867 0x1f4408688768c53 0x58402e81829877) (w 0x8b45ba405d82ca 0x264428741618ca6 0x194e67580068307 0x202a621ccb109b9)))))) (q (q (q (q (q (w 0x2044404881f1312 0x316e0a98cb8988b 0x266e60a899b124d 0x249e4938d650319) (w 0xbae25e82eb0be5 0x251a577c22115dd 0x18c0b24947883a 0x2c00780a882cb)) (q (w 0x1c12282a898eb 0x2372645c07f1782 0x25432947778eee 0x32d2329c07f1916) (w 0x234446188e3096a 0x24043bb8d449917 0x5fc0d84ca3919e 0x18c413d4cb18326))) (q (q (w 0x32e634d818c84f7 0x23943d98bd516a5 0x238c21188131186 0x25ba5eac8d11186) (w 0xe824b7cbc1120e 0xaf43d043a1870a 0x3114660c80b1036 0x2cce599818c988b)) (q (w 0x1fba66cc1131b01 0x248c5c94cdf8922 0x31f663e881299c7 0x232a679c51d119d) (w 0x25c267ac81b012a 0xe844514cf980fe 0x3be08980ee99fb 0x27d43f483931135)))) (q (q (q (w 0x17602e817c93eb 0x23aa0beccf31181 0xaa2679c8d50c5a 0xd241df4b439686) (w 0x1bd437b81d90f1e 0x12446a64d1d8d46 0x1652691c5cd0b92 0x290213ac58f04ea)) (q (w 0x311c4814a418b72 0x23543188892988f 0x22ac248889e9a73 0x352624888969a8b) (w 0x359e3f486250ffd 0x326a549c2551525 0x360623583df091a 0x190c57e826b0cc5))) (q (q (w 0x362e1de83bb0432 0x25cc6c9c4051935 0x12441ea87011912 0x1b9c4c286e10566) (w 0x2d1a6d0c3850f12 0xd8c1b0805704c2 0x5a620081689b53 0x21fa69bc0f51a6d)) (q (w 0x22043f387a71066 0x225c2d888949067 0x2a0e5418a6e9b57 0x35926d6c42308ed) (w 0x2ab40c54c15982a 0x1f441a288a0955b 0x36be03384669acb 0x30021dcc3b90b95))))) (q (q (q (q (w 0xacc2e54c01892a 0x36f60d382849b6b 0x269c24180671b31 0x18d428846138c26) (w 0x1b9c50b89850b96 0x18d61df8b510dca 0x228a6e0c4af0a1d 0x204c15a8087035a)) (q (w 0x24020d6c8e50fe6 0x243c24f87291402 0x21c0a28a2b1666 0x207c226880a9b87) (w 0x321c0588dc30e12 0x63c663867c9b87 0x25240278073052a 0x16843408b331362))) (q (q (w 0x1bb404387350b46 0x1fb43f0852f056a 0x1fec6b687df0ffe 0x6bc64381ad1b86) (w 0x24cc3f54cc78162 0x1e526e1c7fb0ffe 0x21c515869b132a 0x127c6644dc586b6)) (q (w 0x371440f860f1036 0x183e1ad8c871b86 0x1e54043869b1455 0x183c16c87f31026) (w 0xd6c05881af190e 0x12642008b128c1f 0x144411b88bb0992 0xd942048ac70c82)))) (q (q (q (w 0x5141c585290752 0x1ca434a89b51332 0xe2e0438a2b121e 0x99429284050b4d) (w 0xf0420485cd12ca 0x22fc480849f056a 0x285c35e87290716 0x1a5434c890f1332)) (q (w 0x51604381451456 0x14a424f83831015 0x514384881f1036 0x5163238c870162) (w 0x64011814b0ced 0xa540c7818d0e7e 0x26c44a486850d3a 0x15ea00cc087056a))) (q (q (w 0x1d0c63c821f03ae 0x10242e68405192a 0x21c00c87350ec6 0x1fb43fa87e1056a) (w 0x1fec6b687df0ffe 0x183c0d68cc7028a 0x6605881af190e 0x1a0c35181230e7d)) (q (w 0x150436086bf080a 0x8e04382b5052a 0x1d8c342869d1909 0x19ec3a18c790b9a) (w 0x1732091cc9b192a 0x51620284071296 0x102439a828f0fd5 0x1f843fa87ed0246))))))) (q (q (q (q (q (q (w 0x48e15a8087028a 0x113c20485230045 0xa5435f8925130a 0xad43fa87ed0246) (w 0x29dc33e4023810e 0x13c4d880730526 0x1cd42d185990b42 0x14bc37686811666)) (q (w 0x1ffc15a80870046 0x2c43fd8d6d0fbe 0x261c0b14023990e 0x1b12027c65108d6) (w 0xe9c49b86e10626 0xe1411e86d30cc2 0x1442598cac80e7 0x11d4537850f0042))) (q (q (w 0x108c4ec89911b5a 0x163c53d85948163 0x51621b847c8247 0x15b20d6cd9907e2) (w 0x10641f041d78c2a 0x54c28a421f96d6 0x16d45e88c2084cb 0xac4043828e8707)) (q (w 0xe9e30b872c8717 0xcec19e822f1881 0x2aac47343a98abe 0xe2c36c43c1903a) (w 0x239449988e88833 0xce41f94499911e 0x82c0048d591692 0x244420843399046)))) (q (q (q (w 0xbc52343f396ee 0x1eac29788aa8a4b 0x246cb45959146 0xfb4021841c8c1f) (w 0xfb615987e48087 0x158c66a8ab71a71 0x11a40b7441d8aba 0x2a42328c99519aa)) (q (w 0x18643614677886e 0xaac5ef45a98b52 0xefc1be89f5000e 0x63233dc3bb175a) (w 0x1cd44a48b9b1682 0x82c3af82310e02 0x2f2c3fd87f30fde 0x6c43ef802d0e5a))) (q (q (w 0x1ac534467d827e 0x19f419c875f00c6 0x1a062da8c088cfb 0x1fc04a89790fdd) (w 0xacc1bb837d13ae 0x24f43af80070496 0x1fac3fb820b1736 0x1a0433e802d03de)) (q (w 0x1f7c3fd8bcb0e5a 0x105a016c2e50362 0x79c12880070362 0x1fac3fb8cd706f6) (w 0x1fec5e5872d0d02 0x1fba20bc02d1392 0x14d424384911562 0x4fc6988d7d0462))))) (q (q (q (q (w 0x2f2c3fd87f3082e 0xb419b8035020e 0x12ac3af44178e5a 0xb419b8035082e) (w 0x17145b2402d8e5a 0x13a20bc7810cde 0x1a0420b8c8f09ea 0x1fcc6308b950676)) (q (w 0x27d45e587ff0ff6 0xb46b387e90fd6 0x28740d8800f0016 0x8144be8184809f) (w 0x260c3c482ab000e 0xd8c36886e10362 0x1fec19b833b0592 0x1fa43f589f51796))) (q (q (w 0x4fc027802d1ace 0x1a0654689828cfb 0x1b84487818b0fbd 0x2f2c3fd875f0d02) (w 0xb43f487eb13ea 0x19f4083813f009e 0x576016815d0362 0x35b415e89890fe1)) (q (w 0x1ffc3fd87f30f3e 0x16cc6d0467d8fd6 0x26c04c87ef000e 0x1fb43f087f50cfa) (w 0x1fac3ff87fb0fe6 0x256465480068cfb 0x1fe43f88a1d07ca 0x1fec037827f0b26)))) (q (q (q (w 0x1f7c33e89f50ffe 0x1fa40ae87eb0362 0x29ca0aecbcb005a 0x1fec5e281630592) (w 0x1fac0d88d6713ea 0x8d45e5802d0fd2 0xacc4ac87f084ff 0x57413f80070d03)) (q (w 0x6c43ef89f50ff6 0x2f2c01687e90fd6 0x27d434087fa82bb 0x1fac0d8802d0fd2) (w 0x27c4003427f8fbe 0x19f40ae806d04fe 0xb43f481b10fbe 0x81462e415d9796))) (q (q (w 0x1fbc2d98da1000e 0x1f7c0ae875f0672 0xb43f4804f0362 0x1fcc3f687e10fea) (w 0x2f2c3f587ff0ff6 0x30bc52d87fc805b 0x1b8436887f1182a 0xb43f387f316f2)) (q (w 0x1fac3ff838506b6 0x1b442df89ac809f 0x5763128a5b132e 0x144418d85c10e79) (w 0x1a543958b7713d2 0x5743fe84c50dc6 0x1fcc3f88a1d182a 0xb43f38bcb0ff6)))))) (q (q (q (q (q (w 0x1ffc1c2862506b6 0x13e027815d8fd6 0x1ff425e82e315e9 0x1f7a102c7e70c0a) (w 0x1a027c1b1009e 0x2df45b08235121a 0xef4533837d0ff2 0x1cbc37489b1142e)) (q (w 0x1fcc6b687ff0e6a 0x1fac3fd879f057a 0x19f65fc851084ff 0x2f2c3f98d6d04fe) (w 0x1fca13fc1b10fbe 0x2a043fc468197f2 0xdf43c48a63000e 0x1fac3ff87fb06ea))) (q (q (w 0x28460d8b8e8d07 0x1c3f787f916c2 0x19bc2da85b30b62 0x25b43fe801b0c3e) (w 0x1cac37489b50d06 0x1fcc34085110e6a 0x1f9c5e587ff0ff6 0x9fc0d8800b005a)) (q (w 0x2d82340c04f0fd2 0x2512341ca81171e 0xdf41ce8a63040a 0x1ffc310802d1796) (w 0x29e234ec7fb0b62 0x2df459582350036 0x18842d885990d3a 0x120420f86830ff2)))) (q (q (q (w 0x1ffc3fd80a117ea 0x9fc01687e71796 0xa3c1a18cbe84ff 0x1b645a88391071a) (w 0x1a0e2da82b31316 0x335a34ec6230fe1 0x1f9c00d820512da 0x2fe413f46ed8016)) (q (w 0x1f843fa8683000e 0x2f2c3f587ff0fda 0x1f7c065802d0fce 0x12443f784870362) (w 0x1bb434e87f30ff6 0x1fa401687ff0d02 0x15ac60f427f809e 0x2846758483129a))) (q (q (w 0x121c2488d6d0fde 0x1a0612987fb0fe6 0x24542d98a650fdd 0x1e54391846e8e7f) (w 0x1fe424085b1083e 0x35b434087ef0142 0x1c39f84870922 0x1fb43f087f50d06)) (q (w 0x2f2c3f587fb0fe6 0x1ffc311802d0fce 0x1a0e30584ec8d03 0x2874340801b0be2) (w 0x3a407180eb0fe2 0x1f7c0d8827f027e 0x1fa401687e70196 0x2d9c570401b809e))))) (q (q (q (q (w 0x1dfa074c3f714da 0x75c4b589210bd6 0x33fc3f7427f8c2a 0x15dc3fc843d0b32) (w 0x1a7c5c6857317d6 0x1fcc0d8815f04fe 0x28741fb87ff0ff6 0x1ff4074c75f01d2)) (q (w 0x18d213fc7e70c0a 0xacc2da8bf719be 0x1fdc4b58573000e 0x1fac3ff87fb0fe6) (w 0x138c3de8345036e 0x1fcc28284fd0c2a 0x1d7c3f38bcb0fd6 0x13c3f4801b04fe))) (q (q (w 0x2e243f74681805a 0x1fec24384911ada 0xacc60c80068e7f 0x1ef41a286350556) (w 0x1fec27881b1022a 0x1f9c5e587eb0ffe 0xb402787e904fe 0x1fcc00d875f0e7e)) (q (w 0x16d4508854c8eff 0x2e343bf80e90aea 0x1fec340869f07ee 0x1d7c02787e91796) (w 0x2b3c3f840e98036 0x13f44a087ef0b66 0x1fec3fb84f50cfe 0x1fa413f8bcb0ffe)))) (q (q (q (w 0x1d7c0d8802d009e 0x2b8407487f30036 0x19fe074801b0ebe 0x6c3af80e915c1) (w 0x18d41a287bd0a0a 0x1fe44a680070b6a 0xcc01c8aa70f0e 0x1fec3af81b10cfe)) (q (w 0x13c3f4801b04fe 0x1f9c5e587ff0fe6 0x1d7c39f87eb005a 0x298a00dc7f30036) (w 0x2d943c187e91582 0x16c431087eb0cc2 0x13e3ff87fb0b32 0x1fcc24381671ad9))) (q (q (w 0x287402740e98036 0x1ac03684370ff2 0x16ba027c01b1796 0x1e0c0038a0d13ea) (w 0x1e1c33082ab0566 0x1ffc3fd86210b62 0x3a400d8bcb0fd6 0x11f42b586a882cf)) (q (w 0x1fec2da8007194e 0x1fe4027801b1796 0x1a743ff404f82ce 0x6c45fc866e82cf) (w 0x1fcc027816782ce 0x8a027c0e91796 0x6bc3cf80070032 0x1fcc3fb8aeb08fa)))))))) (q (q (q (q (q (q (w 0x193400d80091796 0x60a00cc04f07e2 0x14445648729095e 0x6c43f88a1d16e2) (w 0x191c00c841f0866 0x1fcc3fb80e9009e 0x2c943cb40198036 0x35433386fd0e2e)) (q (w 0x1fc450e8aaf0a1e 0x264423a85390042 0x1ffc3f687e113b2 0x1fcc24885b3009a) (w 0x6c4380404f883e 0x1fcc027872917f2 0x643f7801b0ff6 0xb43f386050c8e))) (q (q (w 0xaac1618c7e809f 0x5741de40e99416 0x1c07489f50fd2 0x2f2c3fb87df0546) (w 0x1cd437486050ffa 0xb43f381b10e02 0x1fbc3fd87eb0036 0x1fe200dc7f30032)) (q (w 0x300465285971672 0x1cbc50b801b0f3e 0x1fbc2d987ff0e02 0x18143fe87fb0032) (w 0xb43f381b1009e 0x1fcc5fc87f30fd6 0x16cc5e581668037 0x1fec00c87ef0922)))) (q (q (q (w 0x2a2a00cc01b0fe6 0x1e7a00dc2ab0566 0xaf400387e91416 0xefc5d68b770556) (w 0xcfc3f587ff0ff6 0x324c6b6402d8032 0x1c0428887ef090e 0x6c401686e7130a)) (q (w 0x13e5e587fb0fe6 0x16c43da820504fd 0x1f9c3de87f9021a 0xd5409f82530d1a) (w 0x1fec51d8bef069a 0x1e7a074cbcb0032 0x7ec60987ef02da 0x1f9c1ac810d0452))) (q (q (w 0x6419f87eb0ff6 0x348433d415d8f7a 0xd4419c8d250fde 0xcfc3f587fb0fe6) (w 0x2b8c3f741678032 0x1b9c4c287010a22 0x5741ab8d250cf6 0x1fac3fd87f302ce)) (q (w 0x3a45e58019067e 0x57602787df0362 0x26d40b6ca630ff1 0x2c84371837d143e) (w 0x1fac3ff87fb0cf6 0x6c45e58019067e 0x60e027815d0ebe 0x43403f85b10a7d))))) (q (q (q (q (w 0x1ef413386050ff2 0x1ff466a82530fce 0x2df41a883570446 0x60c1ce8d25163a) (w 0x6c4074815d0ebe 0x18343fd87f70fbe 0x3a60278bcb0032 0xdf41ce8a1f02d9)) (q (w 0x1fc149823516fa 0x261428884870902 0x1b8c3738925136a 0x29344a987ef0dc2) (w 0x6419f87ff0fe6 0x1c2da87eb0566 0x6c43fd8bcb01d2 0x1fbc571863482bb))) (q (q (w 0x6c40b38a4d04fe 0x1ffc3f9815d0ebe 0x1fac1598019067e 0x2f2c07480070b6a) (w 0x2eca027c7fb009e 0x1fbc4928a2f03de 0x6dc56d80b30dc2 0xd5411a87e70f7a)) (q (w 0x1c0278bef069a 0x1fac3fd87f301d2 0x13e5e580190c2e 0x1fc0508293000d) (w 0x17142c98481046a 0x1fbc2438d6d0b7a 0x1c0428887f90b2e 0x26d44c28a630c86)))) (q (q (q (w 0x1b8437186e7124a 0x1ffc3fd87f30776 0x27d45e58019067e 0x6c40278d670fd6) (w 0x13b2027c7f317f2 0x186407180b381d6 0x13c035815f0032 0x349403f8c0481d3)) (q (w 0x19ec0c682ab000e 0x1ba44a483bf175a 0x57600c833f0fd6 0x5743928aaf0fe1) (w 0x1fcc3ef80e91476 0x13c20f80190ffe 0x57634e8b5081d3 0x59e15985b516a1))) (q (q (w 0x8346388bb30fdd 0x243ef86170fce 0xacc2da815d03c2 0xddc1ce8bf5000e) (w 0x4fc0338a3b00da 0x13c5e581b101d2 0x1ffc3f58019067e 0x6f403b415d8ff6)) (q (w 0x8c3cf815d06a6 0x9dc5fa80070b6a 0x1b40338377073a 0xd6c02787fb0fe6) (w 0x6c4074813f1476 0x14e2011c0191796 0x1b843f789d90ca6 0x34943af867b0672)))))) (q (q (q (q (w 0x1fcc1a882e5065a 0x107c19f87eb0ff6 0x4fc51d8cd7009e 0x645e581b101d2) (w 0x19f203bc0230fbe 0x323c3af815d8e7e 0x18643f986e7130a 0x3a409f8a3b19ae)) (q (w 0x8c00c8bcb0362 0x16243768c828307 0x1d7c31085b10b32 0x1e7c60987f9046a) (w 0xdf46928c4b17ba 0x19ec15582bd000e 0x60c1df8bad0776 0x4fc51d802300ee))) (q (q (w 0x1fec5e581b101d2 0x6419f87eb0ffe 0x1fca011c04f083e 0xeec373898502ba) (w 0x8c3f489af13ea 0x1de00c833f0fd6 0x1d7a074c9c50f21 0x18143fe80e900ee)) (q (w 0x1f9c00c86190c1a 0x190c2de851080ef 0x1dc36c87f10a3a 0x1b9c37489b5130a) (w 0x1fec3f983bb0dc6 0x27d400c833f0ffe 0x1fa44d78d670fd6 0x2e1203bc1b10046)))) (q (q (q (w 0x24241f18b8d182e 0x13c20f86190ff6 0x27641a683511a4a 0xd4c3de8b2d0dc2) (w 0x1fcc3f489af00ee 0x8c4fa8019067e 0x215c3af40e98fd6 0x1dc07487ef0672)) (q (w 0x5b200cc0190c32 0x1de3ff8437143a 0x1dc3f78bf90e01 0x1b8c37389b5130a) (w 0x26bc00c81b1005a 0x13c01189f50fd2 0x663f987fb0fd6 0x2eea011c1e314e1))) (q (w 0x342c2c8402d806a 0x190c4bf8510809f 0x206a03bc5bf0b82 0x202a074c81f10ba) (w 0x25420aec81b15a6 0xe140a1416d8c16 0x60e26f83e08287 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(2,3874194599633979097127),(3,11677450286),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1053922586415644778),(12,1277980),(13,6272532558335103713329),(15,3367562265836176905144179054636776670242357282),(17,12148154512),(19,127242025229758921382625287),(20,70427603630808318149271692),(21,16309264590),(22,15167840391),(24,101167351849095),(30,1049463522311200918),(31,15827815375333176762400),(33,70125667467950870095929479),(36,34155069282443883503075345),(37,990894732291956769),(39,129207784415402),(46,66497856892333821558685842),(57,20771662160490105824728043888191078447),(59,2535603291982294453977864919719968),(66,32342344757422828875407377),(69,842269349062525062),(75,1582191371073917348503010435743750),(79,932325396946477086),(85,792352656434416184639904743456),(86,12765709898993713274909),(88,4605269960401514866108840365439442163344097314),(89,118757658902675),(91,16241320050),(103,102266997989527),(105,6789226039983491915793),(107,309519166034514816707618005052),(108,127242468005662085500534803),(110,4787193422950786419182440184782988),(111,7651278878),(116,4353913543735556685854),(119,7748434236364347834515),(121,309514329630174497402702397472),(123,123314123386405014953541657),(124,64383048328715367900954771),(125,8117409665079062012051),(126,747778050270777577357435068458),(129,792711609139134497),(144,842273746773524627),(145,39050656700914261128406907082330464270),(147,1089984920418369675),(148,2535603292888287698282355087573024),(149,1058459725644046478),(152,85770296361021),(153,1062978719843836079),(155,37887480728195765903539943364824760456),(160,100951763063952187199193167),(161,710615365872289090911743508506),(162,1058459725174530187),(164,524351),(165,117570471193471488694116358),(170,8670992132375961755799),(171,1825580289944514897476308764278790),(174,37782879826509343484002321),(176,124256559382697),(177,96720817586443807854395424),(178,102264984453263),(179,302093037066568347358796832800),(180,25942769225122153660669548427196984680334556897306),(182,133606435135698),(183,133603213631566),(184,86444911401897537581735968),(185,100059920646177),(186,302093036956009496051142082586),(187,7600900817820719300686),(190,113256207982670),(193,8412670174545434951822),(194,828762946549137542),(196,133604757151922),(197,10551816850933027127318),(198,10551816850933027127310),(199,10551816850933027094542),(200,10551816850382935736334),(202,10470228001),(203,15385134047211947704394),(210,8633778867209220251710),(212,927827290380312637),(213,85772107784223),(214,1058464673580834950),(216,1277985),(218,294649376460740778028737757198),(226,102262836715632),(228,91819019944070),(229,94018043199622),(230,34156139261164601313984526),(231,124804368777350),(235,15168381126),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(246,23757471843),(248,1393957206464263975729614395201538190475542559),(249,117570471175457090184601610),(250,1324083581899038743),(251,2312459641490674747247342876098591),(255,102816619503751),(262,819750800968704134),(263,8965964399369407094918),(266,12765561280205473407007),(271,1094503917369893068),(275,128104850071694),(277,62870562861605474578579596),(280,102814740209757),(287,10994520702001000833034),(288,10994736874783114616842),(289,10994736881380184383498),(291,601694174053664785228046057536),(300,8707921672960638042284),(301,2474728823654070882577911254343706),(302,8633913992245169733770),(306,104576584812092059776671775),(308,6752310067930112245898),(311,106390084321065885076414496),(314,1058470170803470504),(317,292187098088975824208273858574),(322,309520676490623888115099762719),(323,8782736489774328554754950251675662),(324,936862535235281035),(327,589387338420411849408985627866589747732494),(335,100617260703894),(337,294663884419202946561789394975),(351,2271877479334687806636249575604240),(354,797232801355219078),(358,916113412504581402556717522997),(362,282280554095039643588122443799),(363,309519165923793816569373777949),(364,12483256416),(373,133605830910099),(374,837769598330101906),(375,1089987120515678387),(376,1089973376486105234),(378,309520072839559989372977274906),(379,37782879903088132489469969),(381,119309226336310),(383,517249969381996858393991276495674932789314),(386,66496823744058005491163275),(387,8929269085548578267286),(402,37887237359087562859652910133361606792),(407,111229808989739618155495471),(412,13893034119),(421,13577312604388730871887),(423,65288746528717261354746001),(431,12282380441),(432,11585104750433446281258),(433,11585104750433446281242),(434,11585104750433446215706),(435,11585104749883086422042),(437,12322933991431280402446),(440,124258102993071),(449,302093037066743997640271593519),(452,309519165923766794971609792538),(453,71946696584522930836053305155096141841),(463,37783285789990254262239274),(464,37781330205429360616488985),(465,510065452177263877572287389728),(466,284361177655804617240852458975203837999482091549876258),(467,128105655492774),(468,8597025012095827361942),(469,10551947470165694996494),(471,516151),(475,3712114281821225104548105948495898),(476,2292184664665230442981363114508336),(480,599197436646970349012734132246),(488,1292600171184373822),(489,10551947467966604615705),(490,8377647825138995449960361045000223),(491,133048558166109),(495,1585320401054597152),(498,309519165923766780676683456544),(499,179225227747334),(501,15168299209),(502,279805884528870633537433624608),(505,309512515282083774287235506198),(511,824254950485975175),(513,3874181078388394262562),(516,12987016787981905428497),(517,1094478076094898330),(519,1026942225169875094),(520,10551947470165694996502),(521,16242057417),(523,170161456581009092627563814860962199461920),(524,1360506088666468041019124464762886677533548561),(525,1094477526070411414),(526,15369429115),(530,111225787599529900205940815),(532,109416420679159036405989418),(533,20771479611373918284407259527203119136),(534,470971068918818948124597689843786860150794),(535,6775141881294957427093696311558214),(540,128656887890123),(541,1062978719844016334),(542,1053956125546889354),(546,294664187425371560069514461218),(547,101167352160403),(548,118761551487123),(549,13355924648408021327914),(550,37782510927659966860230685),(551,124523528879916753845878816),(555,129207784546474),(565,1585320401323098144),(567,12765696388745191309338),(568,302093036955842829875822116878),(570,12322920481182758551622),(571,12322920481182758551566),(572,12322920481182758518798),(573,12322920480632667160590),(574,932356186829086859),(585,837722861367410721),(588,6862720272956903514144),(590,117269494288329120636485649),(594,1026937277300465809),(596,14027440272),(597,102816686727315),(602,15704367200),(605,1058460275534569670),(610,1032515439619671655611281924127),(613,519980155276815853417406922766),(615,52780920610863),(619,125359158403281),(620,133605831155925),(621,13825605713),(622,12765696388745191374874),(623,113813212414094),(624,9003002016999626956948),(637,1089933785946120219),(640,16242041033),(644,7140235161609678654624763700576270),(646,133604757168309),(647,12765696388745191374922),(648,1585320401323032608),(649,1585320401323098192),(650,12765696388194831515674),(658,114363102060679),(662,19647258394216945615552526),(663,12987016787981636993041),(664,309520677413163774677482979388),(665,279803768724178316658479456278),(666,240188175866973202366140203030),(667,57491443542417847953778846112267059206),(668,12322934001327489499150),(669,2474746159649844410384132308418577),(671,302093036955874355623305068558),(672,272361317486784133336708333582),(673,19647110820264355939139598),(674,302093036956032014599437402144),(675,14020579407057715413051),(677,23757406307),(678,16242262243),(680,86441775180659589822799886),(696,1876001),(700,16309379273),(701,197919140020264),(706,40211682455973809974093806979069984790),(707,302093036955874368819055443990),(710,279794095989244148338743451662),(714,1585346239577718816),(718,13288988841),(722,277331515939561726010775109666),(723,307042076882487431396084695084),(724,16308953235),(725,1067481765285863566),(726,15906717868),(737,8117288054694178029595),(746,16241516679),(747,940872213031940002235445379123),(750,302093037177474018173520592958),(752,302093037177474018172446687282),(756,124259311075466),(765,506360933640536732897235308447874454872116),(766,8276139231400154659469378485387314),(769,129207784317098),(771,213862998491190),(772,2535585955985303143781221217329166),(775,8634008573885799587975),(776,302093036956031999753815719961),(777,118761216139462),(787,16242262139),(788,601676641603635984366515249166),(791,128655343706179),(802,1032515441575152628765896966170),(804,274852008567090856346597449757),(805,589389498415937186641159165153120086130719),(807,294653607738034443126019719199),(808,13893034107),(811,824241754735722560),(812,1909593320134131774),(813,14351864145614343323654),(814,15570690183),(815,15571108047),(816,1860053724233056318),(817,14315123789751604543522),(818,14942159955973048975366),(819,15089733908562725388294),(820,15089887040847405711394),(821,2547999),(822,3023169),(823,302093036956032014598900531232),(824,3547451),(825,309519165923766794971811274812),(826,3874140545991747928098),(827,1062978718568669323),(828,2474746158743814259088944257040410),(833,16443392150),(834,3547409),(835,37783285803524145505853482),(836,1058459725174284427),(837,932325396946477102),(838,1917051),(839,3416349),(840,3547421),(841,3023135),(845,3514655),(847,14496686215),(848,14499591248083033849922),(849,30226429389155004641198104),(850,215512265932854),(851,125358217289743),(853,10884029392041627942946),(854,118761148833927),(855,11031603344631304355874),(856,3219755),(857,6490970279673084532434123836850208),(859,3350827),(860,114852565085400332491038749),(862,3481903),(864,279805883901564223847603159054),(865,133605159788691),(866,11806479192865622130736),(867,6973711533059362496566),(868,309519768837001462063827255318),(869,3121439),(870,3547447),(871,8929061901823307538601),(872,3383611),(873,309520977762821076142776508458),(876,1945622117153095742),(878,3350845),(879,80273610948675),(884,3547457),(885,4125806662055278611473432932578596793771950114),(887,224308358955062),(888,14647165200672710262850),(889,1891578921624649790),(890,14942313105852063088706),(891,15052993570294320398402),(892,3187015),(893,12322785372643577421855),(895,3219811),(896,12987016787981905813536),(897,3219787),(898,3023183),(900,79168125919262),(901,3481935),(902,3514703),(905,34458075586179676921987090),(906,936862535235526801),(908,12986944727088460570656),(909,129206173704365),(910,2842945),(911,2474681780118820243193819350384654),(913,3514715),(915,80273610948709),(918,102816686727334),(920,16309305557),(921,36876591425276533602140186),(923,80273610948638),(924,129206643695786),(926,1873564523115167806),(931,37783101309053563100954672),(932,3416427),(933,32342381650910976496230442),(936,100953275426701323391918094),(938,80273610948720),(942,916112505662629218849355423799),(944,62871780292669494613074056),(946,3416435),(947,3449203),(950,35365286459720864111280180),(952,27808651491856696322809878),(953,309514328670813196232205615135),(954,1090000867430719627),(955,128651182596171),(956,264946977058590268120166260767),(957,128651249950750),(958,1026919683100868776),(960,37783285789990254262222880),(962,124258706907271),(963,37783285803524144297918512),(964,11806425149670160719904),(965,113256207958097),(967,123616834470152191827386402),(969,113808983597131),(970,1927607718643613758),(972,36876480744811541320515610),(973,2292184664665230442981363114442784),(978,851282596369686674),(986,302093036955874355623305101334),(993,684627416971264024),(994,1089939836951601245),(1009,302093036956032012399877275680),(1025,1094477526137757871),(1026,96768768655499),(1040,34156139369260888915304480),(1041,124258706972807),(1043,819735405792378934),(1045,837749804301860922),(1047,80273610948672),(1049,4746534504582210794758487207755807),(1051,927821796849270862),(1053,80273610948698),(1055,80273610948704),(1057,2231260673295601322999361935982606),(1059,1053956675907190982),(1061,133055471313042),(1063,123617277192009961460531234),(1065,98967590600828),(1071,198094285300995605387404460046),(1072,13892804755),(1073,34155991763780352463994912),(1074,34155991763778151293124625),(1075,8965964399368870273158),(1076,309512818472836928721450778650),(1078,35665710003086612272193550),(1154,13429788191944845393964),(1155,9664077871),(1156,12322934001327489499206),(1157,56218998575626392090951694),(1158,11142342353119804121105),(1159,3383583),(1161,8633724777281293246507),(1162,2535593387554769270362435278340127),(1163,783720353071489158),(1164,36876591425276533602074650),(1165,1058459725644292241),(1166,10588723866373680660512),(1167,837722313356206107),(1169,125358889861273),(1170,3383599),(1171,86445058993837034822688782),(1172,12986944725439260139551),(1173,2892063),(1174,13578424996245872812077),(1175,12483674158),(1176,302093037066712479041694851134),(1177,37783285803501053144326176),(1178,302093036955887882916807966752),(1180,79171347423262),(1181,936862535235518603),(1183,302086689431369227345536303136),(1184,8412692695292820635790),(1185,12359827496623411953712),(1186,1715938536157200446),(1187,321265106610177820609422879338280969666696),(1188,3547423),(1190,1058448728514674830),(1191,1094477526137757846),(1193,11806425149669892284448),(1194,8633913931764177690667),(1195,2482463),(1197,1491007),(1198,15704998011),(1199,129359564235804542503493663),(1200,133604555808915),(1201,102816619552880),(1203,842270998598623371),(1204,14094360711),(1205,127556637810823),(1206,1094477525801844870),(1207,510074821573578188399208292378),(1208,10551974489564368805902),(1209,2535581008154634621428875781341216),(1210,2629947),(1211,10588980587497104424986),(1212,125358218330254),(1213,127558516924591),(1214,96768768565387),(1215,3121505),(1216,932341891634348167),(1217,11806208974139200765984),(1218,3514721),(1219,2892097),(1220,309514329630138468605683433504),(1221,36876591438790081330405408),(1222,15168036999),(1223,3121473),(1224,3383643),(1225,2892123),(1226,1523835),(1227,4243246565901516333082),(1228,3416379),(1229,386274166708411916273408270350),(1230,707150362641645626),(1231,2231263150686984742230787879026702),(1232,1179681),(1233,80273610948732),(1234,122407096840658888262115334),(1235,13960339658),(1236,34154552733070276633559054),(1237,279807093454649707523289243680),(1239,516155),(1240,3547439),(1241,100617260753046),(1242,3416445),(1243,761886),(1244,14315123807345938333762),(1245,13825335326),(1246,13825335360),(1247,100953939450947229094297614),(1248,56826413437437686706446470),(1249,98967590600734),(1251,16309330098),(1252,103366643826827),(1253,1058442681200779430),(1254,824241204979908742),(1255,8412526041763293757582),(1256,36876591285657796515979286),(1257,1062978718233223343),(1258,133606502391978),(1259,272366455901177885670229934094),(1260,3383631),(1261,34155733468823776454246414),(1262,15705161839),(1263,3416411),(1264,133606435078322),(1265,1026922431410167961),(1266,10551893420373096783894),(1267,12322780866295170981919),(1269,8929061902373466046630),(1270,15704383518),(1271,127556637876399),(1272,100617059385486),(1273,128656685785118),(1274,102265050898493),(1275,86445058939785592957034518),(1276,1292586425543950368),(1277,129758144053347),(1278,1053928081825734717),(1279,1044959370645323822),(1280,12987070831177165439005),(1281,13577853039093196914736),(1282,116560246309013),(1283,85768349671451),(1284,15369650290),(1285,842269899086766219),(1286,932347939015483531),(1287,37783211944481459865616416),(1289,14295441555),(1290,309521886338924839762521456672),(1291,3481969),(1292,15704899695),(1293,116009685147786),(1294,1278045),(1296,71637230566332427821965454),(1297,118761148506250),(1298,14295900304),(1299,3383659),(1300,114363101986951),(1302,302093036956077053893306466346),(1303,11142342363015744405542),(1304,6494024117452704669832),(1305,302093037066712476842067476512),(1306,96768768458887),(1307,1012654900665982928595003195398),(1308,35667370372187780586659862),(1310,272361317486802147735217815566),(1311,2028404386284037923462673126735878),(1312,36876591411765184360210458),(1313,747749033136291575730863915022),(1314,27506087995559712257204238),(1316,37781330205425513064038426),(1317,6863008486290155315225),(1319,129207784136843),(1320,129207784038539),(1321,1058448728581857422),(1322,3481963),(1323,103915594293390),(1324,14020088509750865256508),(1325,11585073225236054728730),(1326,122406174417886809864421391),(1327,95667175825457),(1328,128656685785135),(1329,14020088508102268911676),(1330,14094557334),(1331,13577366650333239574576),(1332,13893189774),(1333,702630265642000443),(1335,12765628834750780792858),(1338,8707628864760642625600),(1342,2398324453952106733582),(1343,1094477526070542490),(1344,1058448728716075162),(1345,2474746158744183198481715797934106),(1346,932353984919879819),(1347,3023201),(1348,2535603290470436059053096738095136),(1351,1094498968359362743),(1353,8670757939147554734219),(1354,35667259696244533498601534),(1355,309520677191744295698673778750),(1356,14027399334),(1357,122105197422654854925770786),(1358,96718677547956825762299933),(1359,94904624852840169098043423),(1360,13356005721448725102666),(1361,102262097829915),(1362,1053937981860438159),(1363,6124958605745427300401),(1364,134702725243050),(1365,240186966941153587736965496854),(1366,2474681780118820243193819350384662),(1367,12765709902292852490266),(1369,240188176272918688670088126495),(1370,302086689431369227345535959066),(1371,1099011914909311159),(1372,124257230577833),(1373,102816485294234),(1374,133606435012778),(1375,70729872118832601561677962),(1377,100617260753031),(1378,61057026490673648194666635),(1380,14497235151),(1381,450657328015085968661913272351),(1382,1026934524561440903),(1383,309520677191744295699076333600),(1384,37783285817038243526852668),(1385,309519165923712737481087778833),(1386,15771516958),(1387,6936818041062713122950),(1388,109412398870107956041179215),(1389,96718234826095207838384153),(1390,86441110967250403264217105),(1391,1026934528185286790),(1392,14497235079),(1394,73148424621736776397291639),(1395,15168102569),(1396,302093036955874368268963987478),(1397,1026934528051126406),(1398,111225344855148633803726895),(1399,100617193595030),(1400,116010826260627),(1401,133605830877365),(1403,73450656103665879947215002),(1404,123615100291544634567647238),(1405,8375664084311025746090),(1406,7708107968796210687353941775523872),(1407,14093967383),(1408,96718677764131256539545629),(1409,1851593),(1410,302093036955887882916808032288),(1411,279803768576604364068803043350),(1412,4381371893276842621978680744296462),(1413,940872213290275484610427584563),(1414,117269494144196338226946082),(1415,100953275426700773300559886),(1416,792729753094414482),(1418,119310703312950),(1419,111225787599531549674766416),(1420,14496194583),(1421,12987485171139580911648),(1422,1099011912359174291),(1423,544757697290793403921059741836),(1424,846779546028318867),(1425,15570616455),(1427,104576695632176337960714314),(1428,16241279009),(1429,1094478076094660755),(1430,96717644530288698296041497),(1431,114852565098911132782780508),(1432,14496194631),(1433,240186966941153587736965496846),(1434,133055404212422),(1435,133605830910133),(1436,133606502392010),(1437,118760544854169),(1438,3874140543242431954978),(1439,8966135552099978002614),(1440,783669770032766991),(1441,7637758287067730985106),(1442,113261912383542),(1443,262473513392659557448776220682),(1444,14496743559),(1445,1089975025887764626),(1446,8929066404872709161106),(1447,279807093454708262015361998880),(1448,302093036955887882916539531296),(1449,2231263150686984742230787879026705),(1450,1058449279075721355),(1451,13577366650333038239821),(1452,129202415288454),(1453,96768768483463),(1454,1094477526137757862),(1455,1245217),(1456,1058449279075868826),(1457,309514329630138468605683425297),(1458,37783285790013895976951867),(1459,14564245670),(1460,8670987639772255961227),(1462,1044959370579132584),(1463,8929061901822569136274),(1464,15302598860),(1465,13577312602188029493265),(1466,96768768688297),(1467,11806479192865622130720),(1468,11806479192865622065184),(1469,8929070911221921120426),(1470,103366643761299),(1471,128656685785184),(1472,1022419930287661190),(1473,86441553689108172293513230),(1475,977381181140508729),(1476,114363102011527),(1477,91280061088855168773382158),(1478,118760544723082),(1480,103915862761628),(1481,7969714102104837218440),(1482,98416425255046),(1483,8966135548799832473746),(1484,8929066404873044705419),(1485,101167352111254),(1486,788210208669253766),(1487,1017922379652120710),(1488,83569394008097),(1489,15168299174),(1490,927841585306673206),(1491,1017927327454445702),(1492,6125867112461553795804254678859790),(1493,129204025663563),(1495,11437499272096421175334),(1496,1876175),(1497,15570952358),(1498,1058470169796755610),(1499,15167774855),(1500,14497161366),(1502,126039150698843693809893402),(1503,65288783476248604570755208),(1504,113259361722383),(1505,279803768576604378913216659487),(1506,101167352135855),(1507,1026937277165740167),(1508,309519165923789313519502458912),(1509,63),(1510,8412733227689466839214),(1511,927841582420713487),(1512,1661895340628754494),(1513,113254932553775),(1514,579418203378425864023368269850),(1515,113253993013263),(1516,1089970077414260850),(1517,68915745429563624255717533),(1520,85222285762590),(1521,1026919682631098536),(1522,98967590600768),(1523,68915671624569631903293594),(1524,58829174300736),(1525,133606434980006),(1526,133606435258534),(1527,102816753819818),(1528,101716571013289),(1529,15167963207),(1530,842269349196808334),(1533,102265051127866),(1534,128656685785152),(1535,12322906976431257542726),(1537,932341339932188702),(1539,102816686727207),(1541,828762948898177171),(1542,113256207884318),(1543,79173159346191),(1544,124256626532487),(1546,102265050619931),(1547,100616925012106),(1548,96768768532615),(1550,6510321694),(1551,129207784276138),(1553,1058448728514502791),(1554,12987070831177367224352),(1555,8389615646),(1556,65289410557456870878118033),(1557,29319808793398229755731982),(1558,101167352119471),(1560,15168037033),(1561,12766097225604768948250),(1562,819740354534367366),(1563,12765561280206010277919),(1564,927826745054322822),(1565,819738701105192983),(1566,101167352135833),(1567,124806650757288),(1568,8412557571359201657000),(1569,2474733775414228024100663272407066),(1570,6862837367097977471006),(1571,133051376877661),(1572,500184299868763656465291255862),(1573,1058449279075877039),(1574,56826413423923039533088822),(1575,1012654900665982928595003260938),(1576,2535588431865381737061420299059232),(1577,96218407903275),(1578,66496823744058005826723980),(1579,13023910279976810053679),(1580,8670811983992216232071),(1581,856691383370994500845236084767),(1583,1094478076094898346),(1585,1094477526137757831),(1586,68915671629080378624761991),(1587,128655343706227),(1588,8965959892469365686406),(1589,1072092041962597307233769701408),(1590,225993278109537287556041821817481411195216556070158342),(1591,1094498966815842487),(1593,11806208974138932191257),(1594,113259563843727),(1595,102816485187731),(1596,197919140020263),(1597,101716973510795),(1598,113256140496911),(1600,37782289539703984942719001),(1604,12987016787981637378080),(1605,8634004032896937476138),(1606,972892980448223384),(1607,14496981139),(1608,106390084321065885076029457),(1611,2373324208112046637570628149190690),(1612,50184401271321309864566001267208716326),(1613,123315045737123898500644930),(1614,6863017558368784269427),(1615,113811198918791),(1616,911230258777000025374033780768),(1617,1504330932227637262),(1618,111225787599529899735916561),(1621,1508772953298157630),(1622,21763284487978060213207046),(1623,91302018075489947285114628097111929405753518721335327),(1624,990895282450432033),(1625,950361788171845811),(1626,35667296657286675126796330),(1627,309514329630138465305336471574),(1628,15827585656013958889486),(1629,11843327642267988451354),(1630,27808651527885493341773846),(1632,9664077854),(1633,932353985993621643),(1634,66497856761726133561598091),(1637,86441553765684210439553055),(1638,8929061902373466005673),(1639,1860051525008474171),(1640,1007728),(1641,35667370399225323417223200),(1642,1982587),(1644,6789108968389117878408),(1645,85769423691809),(1646,50193815256707862206609173569057370394072913098017762190901198854),(1648,7449960538),(1649,68916298710278198766231688),(1650,13356496605560697380894),(1651,1002758937318736161087940681743),(1652,160950945671164970507639668758),(1653,842269349196734606),(1654,1017914132845117575),(1655,100615448510576),(1656,8412526040113757782171),(1657,15705350267),(1658,113257214238735),(1659,13825335343),(1660,10552181678238582693913),(1661,4908922536241346765722997095784486),(1662,37782473903561930608689177),(1663,34156139369260889183739936),(1664,125358218264599),(1665,104576695564622343550132250),(1666,79171347521552),(1667,85769423691837),(1668,85769423413275),(1670,5801368372190542419120402876063770),(1671,2535566147130843135409465820684302),(1672,1058470171138973835),(1673,133055470518296),(1674,842273747645841542),(1675,20771215915288153484462613428554760226),(1676,66498483964537087903039633),(1677,423399674866911210705611251726),(1678,239462751230767198027942144840955267598494532939038752),(1679,86447124840022105942867982),(1681,911194598675054863738823516208),(1683,1058448728514699406),(1684,1058448728514699409),(1685,128649974784093),(1686,13825064993),(1687,133603213631623),(1689,1026919682966642856),(1690,100063545024542),(1691,56826413324833400894414988),(1692,15369453691),(1693,648580475258642513),(1694,927843781712404495),(1695,1053944574902657067),(1696,1288131756331106318),(1697,83570400698401),(1698,113256207884352),(1699,83569393803297),(1700,837722862441324602),(1701,8965896792591458459712),(1702,128656685768782),(1703,114856586867424867289514044),(1704,309520677302469799435538251824),(1705,66800715464475091397607563),(1706,102262903136283),(1707,13577857593819712462878),(1708,124806851911818),(1709,111225787599529898595065903),(1710,1053944575707963435),(1711,14497210518),(1712,1058470170803527819),(1713,1026940026280861838),(1714,83568923975735),(1716,68915671624569631903293579),(1717,124257096310953),(1719,14020579407057715413052),(1720,1927607718643613743),(1721,8929174493463661822102),(1722,114852565058373787260248124),(1723,100949475383920686996774982),(1724,3793251349084550596275806618779662),(1725,6936818045460759527558),(1727,13614206068893428342816),(1728,8276094665860160089353458796740640),(1729,102262836568097),(1730,657601420891791393),(1731,62871558931738411075223692),(1732,66497856869826268782346380),(1733,4326861850884316150607081174869184669443964960),(1734,133605830647955),(1735,104580717400684026562592794),(1736,97019654687312215718232095),(1737,1010196854862999930253693624386),(1738,118759068393607),(1740,118761148465286),(1741,111225344864161882050142255),(1742,896305464738879200474060775471),(1743,129207113482447),(1745,6862837375893064073265),(1746,1058448728246075526),(1747,12766200854577834328090),(1748,427414925729817454208058675220165660360744),(1749,128655343607866),(1750,100949364703452945466384398),(1751,71334740861516985543000203),(1752,14496768135),(1753,15704342561),(1754,111225344864161880439529519),(1755,8965964399369407144070),(1756,737313),(1757,11806618830292795129888),(1758,309520676712101913889266327583),(1759,8321900591),(1760,12766097225604768948298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561499 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36220d7c10d0821 0x20ba0dec2ed0f4a 0x1c9c36f80150856 0x2f320f0c9a30eaa) (w 0x2ec40c141fb9762 0x264c287418387e2 0x2b2425b8182840b 0x9fe3828b7284cf)) (q (w 0x70c0e3844b1089 0x230c5bf8a8285db 0x315c288432d91c6 0x1e3c3b785fa86af) (w 0x20c0a54359935e 0x112e4d7818f0316 0x94c02786031895 0x2f2c0d1853a8b5f))) (q (q (w 0x316446687b9103a 0x94c05b8c9f0412 0x165c0cc8a888347 0x1dd41c9881d1796) (w 0x2e040e787fd188e 0x335409f89030346 0x666129837716fa 0x23fa0d1c10d13c9)) (q (w 0x2f2c05b834502ce 0x22b43ed81b710d6 0x301c51745bd99aa 0x16fe1c082631132) (w 0x1af424d86f70cd2 0xd241a385190a36 0x151432c87e3067e 0x23fc2da81671316)))) (q (q (q (w 0x2dc47888bd109a 0x22b40db886b1796 0x34722e0c8db19aa 0x1af4370844f0b7e) (w 0x1964330833f068e 0x16d415981671316 0x2dc47888bd109a 0x22b40db886b1796)) (q (w 0x170447f84f909ee 0x16f44418cd50fb6 0x146424686f6836f 0x1c6407b85450fc6) (w 0x239a2dec795130a 0xc5c16a41b7836e 0x23ec67d8a9f0426 0x28e44358bcb11e2))) (q (q (w 0xb5605b8b291132 0x26e4482849b1b69 0x34452e865b0ea6 0x107c10a85150a32) (w 0x54c16a85810902 0x1c8c44c83811472 0x266432c8a170f2a 0x239c330844f0e7a)) (q (w 0x1fc0b3898b05f2 0x2544668091011a 0x2f2c05b86d9051e 0x213459482b3117a) (w 0x21ac2da88ad11e2 0x7641098c98842b 0x34428a42d58d6a 0x269433280d18f6a))))) (q (q (q (q (w 0x1604240841f05aa 0x196435e87950e46 0x53468087b485ab 0x2ca45e580b711e6) (w 0x160c23745bf91b6 0x147c0a382910b92 0x7641ca8213043a 0x1c8c47382d511f6)) (q (w 0x196435e8a170f2a 0x1fc0b3898b05f2 0x2544668091011a 0x2f2c05b86d9051e) (w 0x213459482b3117a 0x21ac2da88ad11e2 0x85610a835b0db6 0x31c02180f50589))) (q (q (w 0x151402384f5027a 0x1d4260851907c2 0x15dc11586f700fa 0x36d42e481bb0936) (w 0x97c1c7826d0ffa 0x6dc47988f1117a 0x113c32c8a171316 0x239c15985b50cc2)) (q (w 0x2dc4358167067e 0x10e4568b291796 0x100468e84c9165d 0x36f428e89151932) (w 0x76410a8213184a 0x1af43ca89850086 0x1b8439e89b50cb2 0xbe44738661089e)))) (q (q (q (w 0x199c46d81671316 0x297435a8091011a 0x1fc04a88cd0b7e 0x2dc66a86d9051e) (w 0x2ca415988bd1796 0x21ac2da88ad11e2 0x10144dc4043909a 0x12941c187e30982)) (q (w 0x16fc32d8043090e 0x2540468091119a 0x1b64227828f00fe 0x16d41598cd50cc2) (w 0x23cc47888bd109a 0x239c4358bcb016e 0x342021c8ad1652 0x31e3ca8723029a))) (q (q (w 0x23fa021c04311fd 0x1ee466a84190b6a 0x23c445e884d0086 0x2ca44358bcb016e) (w 0xca2021c81d115a 0x1b3408687b506ba 0x16c447f40d18db2 0xbc4a6413d91f6)) (q (w 0xd5418741b7806a 0x8ae1298aa8842b 0xa465e5807f1a3d 0xa461488bcb1a19) (w 0x246447f87c500ed 0x239c4568a49070a 0x852162c0b70c4a 0x13ec44c421581fe)))))) (q (q (q (q (q (w 0xc3e18089b285ab 0xd56242806d0879 0x2c121aeca3701ed 0x1e3c4278ad105fa) (w 0x2ac5bb889885fb 0xe3e59480431796 0x2f2c05b83d70cdd 0x6642d743d79652)) (q (w 0x113c17f859911f6 0x10c47888bd11fe 0x226449a837d0f06 0x1984370890316f2) (w 0x10045948bcb016e 0x236a0ccc3d70a7a 0x2f2c4818199159e 0x1ee20cccb29016e))) (q (q (w 0x124424f88cd0e2a 0x482200c4870086 0xd6444c4419840e 0xe3c2d788830682) (w 0x8d42c488fb040e 0xa9c152841f0ad6 0x23343dc80a10902 0x124424f85c50802)) (q (w 0x664155890311fe 0x1b8402188f1109a 0x2f2c32c8a550cc2 0x22b41eb8487016e) (w 0x66609e80b799aa 0xd6646685b311fd 0x2dc0218d95035a 0x25c4689438f8332)))) (q (q (q (w 0xe3e1c78883103a 0xd6459484fb0521 0xe3c03f8a531132 0x66440e80b70086) (w 0x8d416289028523 0xb165948043054a 0x2843dc8c911205 0x2ca40218153058a)) (q (w 0x22b2162c8ff103a 0x294c1be80a10d66 0x236c16288991896 0x2ca40218bcb11fe) (w 0x243c39486e10332 0xa4605b83590522 0x150c0838d7314c9 0x233405087b9057a))) (q (q (w 0x1fc12988ff0b66 0x22b415382a1067e 0x10c1488207185a 0x66440e80b71652) (w 0x2ccc35383c08333 0x20745948bcb11e6 0x2dc47f85b3119a 0xa441f884008523)) (q (w 0x2dc47f85b3119a 0x13d42438d9e8523 0x23fc2d988cd0522 0x2f2c2c242c5816e) (w 0xb14481881d1652 0xb140838d5e858b 0x16cc466829109ea 0xb52148c0b711fe))))) (q (q (q (q (w 0x2074021827716c2 0xb16148813f0332 0x357c1f8829b16cd 0x66402188f312f2) (w 0x1fc296429b820e 0xc0c5ec8d27115a 0x94c5b0837b06fa 0xaac40e8b290086)) (q (w 0xb14148813f0332 0xa4440e82d50536 0x2dc09e80b706b2 0x9dc57d404391ce) (w 0x81c1508bc506e6 0x11dc2bb8942816f 0x1eac01984950ae6 0x1c6c16089c1083e))) (q (q (w 0x229c1148c4104ee 0xa84155894d00fe 0xb945a1889f0b66 0x1cb412988ab040e) (w 0x293c417413d840e 0x2a0405b80e307fe 0x2de129813d1366 0x81c150871b058d)) (q (w 0x19c04c8bc517e2 0x26cc08c882f13e2 0x4f412a8268827b 0x91a09ecac3040e) (w 0x30b41508c11045e 0x9e44ea4199840e 0x6641168d3317ca 0x229c5f6854f05ba)))) (q (q (q (w 0x2e520ccc13d040e 0xc045b780311526 0x81c453877d05b6 0xc605b8199027a) (w 0x8be2b2861b09dd 0x3c0768a650151 0x27ac17880cf0016 0x27c401881e70582)) (q (w 0x664367813d040e 0x195c5b74031816e 0xc412a8d3305b6 0x2dc10388a70d9e) (w 0x1df2018c199027a 0xa84180824906a2 0x229c09e8031185a 0x30b2018c859040e))) (q (q (w 0x15344bd82990c2e 0x2282054c8590062 0x2d7c24880b7996e 0x45c40588af1146) (w 0x22ac5d18107113e 0x216410380310a9a 0x4f60ce8adc819f 0x97400780cf16dd)) (q (w 0xc410388870152 0x35ac60c40a990b2 0xdbc62083a915ae 0x229c054824506d2) (w 0xc42a6897b040e 0x201413440a990b2 0x81c453834d1a66 0x15340548bc51572))))))) (q (q (q (q (q (q (w 0xdaa054c8590062 0x227c3d580cf84fe 0x46441780a30132 0xf8c4bd85771156) (w 0xc42a68ced06e2 0xa8415589f100fe 0x66642c82070152 0x1eac0678ba3113d)) (q (w 0xc045f282c11156 0xaac0cc8b9b1366 0x27c4150816100fe 0xdc42bb83e30152) (w 0x2164103854d12f6 0x258441740a98062 0x2a442c80a50146 0x27bc2f5822e819f))) (q (q (w 0x306460880331366 0x21641038805105e 0x36b445041998152 0x15dc5b9875713b2) (w 0x6763d588ab092a 0x27643ab8a67115d 0x6744f783e306d6 0xc45fe88a90556)) (q (w 0x227c455849510b2 0x31d40cc87ab019e 0x54c4504199819e 0x50438789490322) (w 0x1254405803117fa 0x41c0a488ab113e 0x221c61682991736 0x81c054819916ba)))) (q (q (q (w 0x67642c87ab019e 0x16640e68d4b1141 0x2f9445588a9115e 0x2f1406982dd033a) (w 0x227c45584950332 0xc442c8149019e 0x1872067c7ab0152 0x27bc5e285e709ce)) (q (w 0x35ac577822d0452 0x27c413880a9058e 0x216410380cf054e 0xfc4044889e819f) (w 0xa9c11689ef1016 0x9c4163820700fe 0x33c03f89f1054e 0x33e42c82070f56))) (q (q (w 0x2f9416e834d1789 0x2a442c82c10586 0xba413440d3819e 0xa844028b5b105e) (w 0x81c05480cf01a6 0x54c0c840a990b2 0x34e1f88612819f 0x2ffa0a4c2c91789)) (q (w 0x10a0ccc5b71956 0x1474434419d97d6 0x146428d89b8845f 0x9a66a387d2848f) (w 0xb445d7828306c1 0x16e411e81f084e3 0x9fe262804283e3 0x2263d3808910e9))))) (q (q (q (q (w 0x346a141c5f30085 0xa462c78591083e 0x1e52067c095019d 0x1e0c58542999972) (w 0x1894330873302ea 0x16ec04a82988537 0x233c31088c88533 0x9a613487ca858b)) (q (w 0x1e8440481b302b9 0x5763df880b103e 0x6ce2d98bd10b99 0xb560a9838506c5) (w 0x36a216dc397187d 0xb7610c82d10682 0x2ba2172c0991589 0x1e6430282d1051a))) (q (q (w 0x2754021428d875a 0xb86170804285d3 0x10a171c2e30085 0x17bc02142f18c02) (w 0xd662f680428607 0x10a1b0c5f10085 0x25b4021436b8a9e 0xe3e2e7854c86df)) (q (w 0x10a1d4c5e70085 0x179402143c18bd6 0xffe2e784be87af 0x10a200c4b70085) (w 0xb9c021444f897a 0x12562ff804285cf 0x10a25bc5cf0ee9 0x173c59a44bd951e)))) (q (q (q (w 0x13063988042897f 0x10a262c5790085 0x173c20944ef9672 0x13ee36180428827) (w 0x140226cc4d90085 0x173c5b745018b9e 0x153659b80428a7b 0x10a2a7c5cf1731)) (q (w 0x2c7402145799656 0x161663180428b07 0x10a2c4cab70085 0x2d74021459198be) (w 0x143628680428b7f 0x10a2e0cb970085 0x31bc02145c5929e 0x179e57980428bcb))) (q (q (w 0x10a2f5c6450085 0x173c57245ed957a 0x17c62e78ccc8bdf 0x35ca2eac5cf0ba9) (w 0x363402145f38b9e 0xae01580428bf7 0x10a2ffcd2f0085 0x2cfc021460190ce)) (q (w 0x18366db80428c07 0x2d2a30bcaf70085 0x29fc02146258b9e 0x19162e786ce8c6b) (w 0x2dea183c5cf060d 0x62402146538b9e 0x195e63480428313 0x10a33dc8030085)))))) (q (q (q (q (q (w 0x102c021467d97da 0x5be0b780428817 0x10a20dc41b0085 0x173c5a6420f841e) (w 0x1a062e7884a8cff 0x189a34ec5cf19a9 0x173c09346278b9e 0x1a9e4e38042824f)) (q (w 0x10a354c9610085 0x18a402142eb85d6 0x87e10f80428c53 0xbba133c2670085) (w 0x16a402142ef8b9e 0x5b60b680428b53 0x228a021c9e10085 0x8f451744998932))) (q (q (w 0x173e44688d911ae 0x202c4438a9f1151 0x2c56f46b39142 0xe141dc400b801e) (w 0x1b0e47288e9096a 0x15e62bc808b06ed 0x276405883fd17fd 0x14442cc872919fe)) (q (w 0x21dc440887f110a 0x21cc412887910ea 0x2c631389dd0c0a 0x16dc5e585211505) (w 0x1b6e1a28b048d9f 0x1bb616182c10021 0x16e632a85b9000d 0x24ba32acce111ad)))) (q (q (q (w 0x7bc10388a10b9e 0x172c20185c88b9f 0x161e16885868807 0x21fc4408d7710e9) (w 0x1c161688a408dfb 0x21da38ac0930321 0xbec27a85450a3e 0x264405688768e2f)) (q (w 0x280450a87290ba6 0x1c5c44283930a52 0x6ac5e587e709ea 0x21c443c88070a0a) (w 0x329462640ad8d3a 0xe2c00388810046 0x21cc412887b0f4e 0xe2e438888512b6))) (q (q (w 0x56c0c58aff104d 0xe2c03e817f027e 0x252405680fb0d02 0x30943978a170e6a) (w 0x13d443b888516e2 0x21f443c895b05f6 0x274c52f887081f7 0x136c0588089016a)) (q (w 0x117c03e89a70f4e 0x2c7c038845908ca 0x1a1428e80ad01f6 0x21f45b88c250e6a) (w 0x13d44428acf09fa 0x256c43b87c70342 0x1a038c2fb10f2 0x220420f87891892))))) (q (q (q (q (w 0x190c43885d3127e 0x1ba428e837d141e 0x309439589b50e6a 0x7bc01485728113) (w 0xa5c1f182ab0f4e 0x25437d8293121a 0x274c2c98007046a 0x220443a84910162)) (q (w 0x118422a8463134e 0x2dc4044807109ae 0x1cd439489b113b2 0x221428e8c25159e) (w 0x21dc28287c70342 0x21e417d84f510fa 0xa6403869d12b6 0xe6a038c17310e1))) (q (q (w 0x108c0e6408984ee 0x1b1c5b040b18b32 0x1b8c4da863e816b 0x5ce1b585ae81f7) (w 0x73628e86230cdd 0xe2e31986370cdd 0x144210ec21d1a2d 0xc9a1cdc6e7130a)) (q (w 0x11c20fac32903ea 0xa3630285b5051a 0xacc3728a170b91 0x3da193c5b50f12) (w 0x12ec1c744598cce 0xf7425281fb07e2 0x2f3c159828e88c7 0x209443d8871100e)))) (q (q (q (w 0x1cd423482fb10e6 0x21e427a80711912 0x2eca232c88110aa 0x1cd42bb89b11716) (w 0x1e9c2978865056a 0x13d46b1846300fe 0x21e417d887d00e2 0x220442a8b1507ba)) (q (w 0x118c232887488c7 0x1bf443b44639796 0x20842bb856d07c6 0x276443f838f0b32) (w 0x21d44408c890e52 0x2e0405a446580e2 0x94c2d78c230282 0x322439489d908ca))) (q (q (w 0x1c443a88810922 0x2846b140b5910a 0x21f427a81bf016a 0xf7443c80ad05f6) (w 0xa42828463162a 0x176c516887e8053 0x21d41b385150256 0x23c02980550f4e)) (q (w 0x277c4cc81530102 0x1c413d807f0e7a 0x16f424e809680ab 0x42402a86670cb6) (w 0x9ec51c85190216 0x209443d85450fc6 0x221202ac07110e6 0x98c12040978a3a)))))))) (q (q (q (q (q (q (q (w 0x29bc2ec836306ce 0x199435a8097186e 0x1ca408486711322 0x12446448aab0e6a) (w 0x21d4049808f1102 0x21cc412807f1ac6 0x54c1ee887d00e2 0x21bc28287c700aa)) (q (w 0xa045e588070052 0xbec43c8b150d3a 0x221202ac46309ea 0xeac4878729184a) (w 0x21e403884f500aa 0x21dc014886f100e 0x15611389ce8053 0x322a04bc5b3112d))) (q (q (w 0xe0437540ad9796 0x4ae4c98510816b 0x2e846b286c911b9 0x16c43eb41419142) (w 0x29ac45742fb8fb2 0x2514531446393ea 0x15745b644658b62 0x205a24ec55f03ca)) (q (w 0x4cc0038291012a 0x1272148c5610aba 0x157469c841d0266 0x21f220eccf30ac2) (w 0x261c1df449d92f6 0x1a9c6598a088b7b 0x16d44ff45d983d6 0x23bc5e5855f0aba)))) (q (q (q (w 0x1276302849c8c67 0x15840f4855d04b1 0x1c2b8893284b3 0x2f9442988ef1796) (w 0x224c0f481eb03ca 0xe7c11a8c1e8c6f 0x794429889317ca 0x1a162ae81eb03d2)) (q (w 0x16cc363cbb1118d 0x25ec43e82d10d0a 0x23bc2af855d0c6e 0x147446a46379126) (w 0x18dc475868588ca 0x2f2c4498be5070a 0x214c47088ef083a 0x18de0f581e903ca))) (q (q (w 0x10744708bcb0d09 0x2f94429838511de 0x224c0f481eb03ca 0xe7c11a82e88d0b) (w 0x176435386330592 0x158431b868511d6 0x7ac0f28be510a6 0x1272319c89303d2)) (q (w 0x176224ec55f0aba 0x9642ecc49d12f6 0x966319855f0aba 0x18cc2af855d0bb1) (w 0x1c2b8842a8bb3 0x214c12c88eb0bb2 0x2f9445b85531126 0x2f2c0f481eb03ca))))) (q (q (q (q (w 0xc1a12cc8ef11c2 0x176608b83530a0a 0x214c4a9866d1ab5 0x157c2b1861d067e) (w 0x7a40f581e517ca 0x356c47b463391de 0x13d4644872f142e 0xa4447585710c66)) (q (w 0x157432f88c70922 0x9644708bcb0abe 0x7ac0f28be50566 0x2f2c00388ef03d2) (w 0xe4c30087f68523 0x231c42980d706fa 0x23ac32f898d11aa 0x19341488133093a))) (q (q (w 0x2f942b0855f0aba 0x23840f481eb03ca 0x364a148c25911de 0x1c0421282bb05fa) (w 0x21042a98d511466 0x7ac0f28be5116e 0x19843ab88e103d2 0x2f2c14888ef0b62)) (q (w 0x26142b886c7083a 0x7945f289c312be 0x16c447081e903d6 0x15842ae813311d6) (w 0x107414888ef04b2 0x13d430e413391ee 0x23842af85630a8a 0x7945f28167067e)))) (q (q (q (w 0x16d42b881e903d6 0xa444778133000e 0x87212cc41d1796 0x18ec6da85c90936) (w 0x238445b88410aa6 0x2f940b3898b0566 0x15c40f481eb03ca 0x1c2da86610eae)) (q (w 0x2f2c14888ef0266 0x4ce47b8259083a 0x26c0f2cd85107d 0x289425f41e99342) (w 0x19c4d383f103d7 0x39c01784e50e6e 0x8740b78c44843b 0x202c0dc89a7090e))) (q (q (w 0x11a439b80670f42 0xd5a10ec0e7005e 0x1c00d8577136e 0x1b419882070c3a) (w 0x206c04d8aeb024e 0x2f2c0698487095a 0x2d7c40986ad1016 0x10042698133022e)) (q (w 0x1ab439b83db07ba 0x144212cc4e501ce 0x12940694205840a 0x24e40ae42918266) (w 0xffc40c86350522 0x204c21b806d00d6 0x1ab439b8259022e 0x29a20aec0e709ca)))))) (q (q (q (q (q (w 0x8760ae8813043a 0xa4604d84a508fd 0x1cdc12c815d043a 0x39c27286ad09d2) (w 0x26c6cc415d8266 0x87627286ad14d2 0x76c60b82c70541 0x39c0518a1b0396)) (q (w 0x2eca0edc4e50d5a 0x7bc69f8a171406 0x63c2a08a3d0d32 0x17b45af84871432) (w 0x45c083816f01a6 0x1394356891700fe 0x2f2c0ed8007120e 0x12fc0ae821d08d2))) (q (q (w 0x30ac3f541db89ca 0x76a12cc8a11146 0x1394069821d144a 0x876155854283b7) (w 0x25da0edc1db14d1 0x1ea44fb82fd82a6 0x7ac0b743318f62 0x22840438a45110e)) (q (w 0x107c25784690f56 0x13940ae84831342 0x2a6413341eb83b6 0x28642a04357824e) (w 0x21e14082b1010e 0xccc043837b0661 0x1ac0f5835703de 0x12bc6cc843700da)))) (q (q (q (w 0x120c4d0841f0ca2 0x57427286ad03b6 0xbf42084087820e 0x2e7403689f083d7) (w 0x76c5e58087000e 0x21e07384e50d5a 0x61419f821d0541 0x286c0e5882f014e)) (q (w 0x2684043807f00ce 0x1ab40ae80e7020e 0xd5a043c1db09ca 0x1474447421d89ca) (w 0x62c0f5850f1aaa 0x26c44a489910b9e 0x225a158c7630eae 0xac419788d903d6))) (q (q (w 0x1c50c857706f6 0x87419989f10cbe 0x194425781071796 0x2d7c200838f090e) (w 0x45c0ae8483094a 0x10dc043809b083e 0x4cc0ed806b00da 0x21e27286ad1b32)) (q (w 0x576030806b02f5 0x76e46881eb111d 0xc1210ec1330521 0x13a404341bb8376) (w 0x118c4fa8886810f 0x1ecc68285108523 0x121c20f82048563 0xbc01b8525090a))))) (q (q (q (q (w 0x6b41b58b9e806f 0x13a42728087022a 0x188c28e803685fb 0x223422589b8860b) (w 0x149c459883911a6 0x341434d8d550a3a 0x1e543da87e3098e 0x672197c9950cde)) (q (w 0x39c17e811d006a 0x14d217ec4e9010e 0xda198c1db182a 0xcce4098811183a) (w 0x10762888cbd111d 0xbf425f8a2501a5 0x3662212c4e509d2 0x1162231c4e5022a))) (q (q (w 0x1f7445f885111ea 0x1443f189150a36 0x16d429f87b5018e 0x226c30281b7000e) (w 0xc1401b8901110a 0x41c0f580171796 0xe0c26788a2802f 0x76c30281b7000e)) (q (w 0x2f2c00b887911ca 0x5e243869d020e 0x17743ab838b0b8d 0x50444640378cc2) (w 0xdc2da8007036e 0x236446888dd0c0a 0x15242bb801710ee 0x2f2c1998ba30ae6)))) (q (q (q (w 0xbf434e84af020e 0x10945c484871436 0x4740178485083e 0x13a4073808708c6) (w 0x5c08a81e4802f 0x1a2400b8b5f01ce 0x60a00bc4e9084a 0x184c50d8a231532)) (q (w 0x311201bc4e909ca 0x197c1e089a106f6 0x60c036806b082a 0x1294243881314d2) (w 0x1872028c1330802 0x31e10685670446 0x298c0a0c37d06f1 0x26d460e881f1216))) (q (q (w 0x15cc2bb85cd0eb2 0x1c241e083d7018e 0x300c0328007174e 0x24028807f00c6) (w 0x12944f6881b006e 0x21c0738bcb0802 0x121c40980171032 0x4cc27484e50c26)) (q (w 0x20645e580e880a3 0x34d42b68577090e 0x21c3098051071e 0x14600b84e909ca) (w 0x3a646e81eb1135 0x6de43b81eb10dd 0x2fec3da81eb0ca9 0x30540db83310c0a))))))) (q (q (q (q (q (q (w 0xd42a78ba6836f 0x8340d881b6841b 0x121420f806b0376 0x211c2438a250136) (w 0x2f2c5c68035023a 0x1a3404384af020e 0x5c1c780e700a2 0x12fc26884d507ba)) (q (w 0x6c20dbc4e509d2 0x2e8a106c19302ba 0x6de00b838f036e 0xd5c1108023139d) (w 0x56c0518a0d17ea 0xdea111c1330c26 0xf5c063835700ca 0x184c1118ba70782))) (q (q (w 0x2408e815b0376 0x139427481b701ce 0x129414440c7810e 0xf041bd42898266) (w 0x99c03684150cbe 0x502036c613090a 0x2e9c52f852d0782 0x1fc051806504b2)) (q (w 0x121c0048bcb00da 0x18c542406d8c26 0x41c063828900da 0x6dc200805109ca) (w 0x2722036c08709d2 0x100450281050616 0x5fc02f8378818f 0x2a94661410582b6)))) (q (q (q (w 0xf04082839906f6 0x56c0048223174e 0x4142528760820b 0x1b4096812f018e) (w 0x100400b84e909ca 0x21c004811d036e 0x14aa036c13301ce 0x1b420080d308b6)) (q (w 0x11f2036c1b709ca 0x27dc2878007083e 0x1cd439489491322 0x198a063cbcb083a) (w 0x112c10d82b9070e 0x26d458b8a6714c6 0x1cac6aa8949142e 0x144429a87350e5e))) (q (q (w 0x23443d8888d11b2 0x22cc41c88d311ae 0x184c24384a5018e 0x100434684af1796) (w 0x2282063c1330c9a 0x129446e8d0515a6 0x234444688d90c26 0x1b4063840111ae)) (q (w 0x13a400b8051036e 0x416099810709ca 0xad41b3831f0f4d 0x4b632685cd1226) (w 0x220447c831f153d 0x7bc5d98577025a 0x2f2c534807f1752 0x11f400381530c9a))))) (q (q (q (q (w 0x107c4cc8a170d7a 0x10440f586950d32 0x147444d412d9796 0x107c10e4141911e) (w 0x4140a081eb025a 0x31c200868d095e 0x5c02881b700da 0x41c04384e509d2)) (q (w 0x31c24380d2818f 0x54c6d540c789ca 0x36aa082c32f0caa 0x4143da865503d6) (w 0x60c20f83f903b6 0x12bc5e580a308fa 0x1a342008487094a 0xf444fb41058266))) (q (q (w 0x129408280071432 0x2f2c03680c701a6 0x5c34684e5020e 0x13a40db840100a2) (w 0x361c1f040178266 0x26c10e843300c2 0x2684028c133094a 0x2408e80170326)) (q (w 0x1004274808701ce 0x6dc2008037036e 0xde19f8334802f 0x127c5338a871921) (w 0x139c27f894080c3 0x32dc442406d8266 0x1c443c887710de 0x5c5644087900e)))) (q (q (q (w 0xaa063c11d0a0a 0x354c0bf40d387fe 0x1a742c3407980f2 0x41609983e081cf) (w 0x2502096c1331245 0x4cc00941418266 0x4609980108027 0x2dc2006c1330019)) (q (w 0x4cc26b41b78266 0x86e0998acc83b7 0x1df210ec13312f1 0x4cc5f342238266) (w 0x99e0998c6484b3 0x33c2144c133081d 0x4cc5f142b98266 0xc1609985ee85fb))) (q (q (w 0x185a185c1331ac5 0x4cc4f1431f8266 0xcc60998aea865f 0x273a09bc133026d) (w 0x4cc19243338266 0xcd60998bda864b 0x12921abc1331a65 0x4cc6b443678266)) (q (w 0xe0e0998bc686f3 0x87a1c3c133128d 0x4cc005421f8266 0xe2e09986ec8017) (w 0x1521e8c13319c5 0x133464b40558266 0x2b442328b05126a 0x213c1dd41338b62)))))) (q (q (q (q (q (w 0x1e0c37083a50dee 0xc5c5a843a5855e 0x18b445943178646 0xf8655088be87af) (w 0xf241e286bb0e92 0x103e28a88b287f3 0x63c2e483230009 0x1d244a487570e7a)) (q (w 0x1884550874f144e 0xfe414a88bf0b32 0xf1414085b90762 0xf3c1e583cd0792) (w 0x1f342828d5e8647 0x279c083810d1162 0x1d344a4870d031e 0xf0c1d783c50e9e))) (q (q (w 0x16e411e8a2c8763 0x18bc1e483c5125e 0xf3644489af0b02 0xf3e56480171abd) (w 0x18ac3ae43f9836e 0x279a20ac3c70792 0x99220ec5bb1956 0x1072132c3c7078a)) (q (w 0x2c9a20ec3c50786 0x992212c3c7078a 0x10ce40682658c62 0xf8632c8a5507c1) (w 0x16d41eb83c9078a 0x22d21ebc8bb075a 0x112e44e880d034e 0xefc11c838d0805)))) (q (q (q (w 0x1ba46358757077a 0x2a842cc874f144e 0xeb441883c9078a 0x22fc45d82b30b6a) (w 0x8e61eb889d0896 0x16d41d6869d0cc1 0x2b6a1ebc6051176 0xf3c28287cd16be)) (q (w 0x1b8434e841d1162 0x216c1d6880d07ae 0x18141d6c89d1176 0x22fc31188b287af) (w 0xfdc101819c883b 0x95c12681cb05fa 0x1304175810508ae 0x22e41b5854d098a))) (q (q (w 0x80e42d823907ae 0x22ca11ccd9d1171 0x279c38389df04ca 0x203444483c50786) (w 0x8e21ebc85b0406 0x68403f836b0762 0x22d43e684df03f6 0xfc428281b709fa)) (q (w 0xf143238605079e 0x216c2da83110792 0x22c410188891176 0x7ea11cc80d07ae) (w 0xec61b583cf09b2 0x8e41e683ad1172 0xc4410183d71162 0x203439182648407))))) (q (q (q (q (w 0xa0c0728a648473 0x34443c286df089e 0x1dac101841506d6 0x16cc45885b11172) (w 0x22ec1d7841d0f2a 0x16cc43088b081cb 0x5cc2f182c91502 0x22e41e383c90ed6)) (q (w 0xebc20e87950b62 0x80c07288891176 0x10dc510894c875b 0x28c4b386771a22) (w 0x178c16483ad0dbe 0x22241298173193e 0x16cc45c88b101ca 0xf243b587950b62))) (q (q (w 0x80c1d788bb078e 0x4fc20740e5883a 0xf1c1e28a81075b 0x22e42d883e0879b) (w 0xf241e283cd07af 0x1c8c20e83af1176 0x2d821e6c20301ca 0x1cf42d888b9075a)) (q (w 0xb2431285e30eca 0xf1c1e483c5079a 0xebc10188bb0622 0xeb60728723083a) (w 0x22241e6c4331165 0xeb60728723075a 0x1f3403f89711019 0x2c28284df116a)))) (q (q (q (w 0x1a6c1d683cf07e2 0x242445a400b81ca 0xf0c00588b1075b 0x39438688bb078a) (w 0x39439183cc8017 0x80c00581731112 0xf241e2841d07ae 0x75a005c3af1176)) (q (w 0xf3c1f880e586d6 0x242455088b11172 0x1094390870b14aa 0xf241e283c3117e) (w 0x2c30286471176 0x812005c8b51166 0x102a101c3c7078a 0x80a102c37d027e))) (q (q (w 0x12446a3851d0c46 0xd7c0b788b5117e 0xb9c45d88b3113a 0x29121d7c00b10e6) (w 0x22fa1e6c80d0896 0xd9c45a87ad16c6 0x22cc44e8481090e 0xf5e45883af1112)) (q (w 0xf1c1e2807f0799 0xf361d788891166 0x2034225810703d5 0xf1420084fd09da) (w 0xebc4448631078e 0x6dc27d43e19166 0xf5c21b84310dbe 0x2c4398339079a))))))))) (q (q (q (q (q (q (q (q (w 0x1d321e6c3e11162 0x22e411e858b0472 0xf241e285b5079a 0xebc44486311176) (w 0x41c10e42399166 0xf14406844b03d6 0xebc4448631078e 0x1b7c05188b11166)) (q (w 0xce411c885b0d52 0x7ae458800b10e6 0x1c8438583ad1175 0xebc44488b304ca) (w 0x20341e283c303d6 0xf3c0ed89a683d7 0x24fc28e88be83b7 0xf1c1e283cf09ea))) (q (q (w 0x22d444e880d034e 0xacc45d42399166 0x279c04a870f050e 0x69c1e283c30b76) (w 0x21cc45a889d101a 0x2d546bd42658016 0x99411c88b0875b 0x367c4f288b08473)) (q (w 0x1c9427a84871292 0x1474212893f0406 0x20340d383c7078a 0x8e408388b5113a) (w 0x22ea101c8b3117e 0x24ec2bb848707da 0xfc432f86df09ea 0x20340d38119079e)))) (q (q (q (w 0x208c14088b5113a 0x80c1c7800b10e6 0xacc191423983d6 0x22d444e880d034e) (w 0x87403f82659176 0x8e610182391172 0x8e4458809504c9 0x80e40682031172)) (q (w 0x1d5c2c58c530b99 0x124438389d90e92 0xfc445d88b11212 0x22d41e483c50786) (w 0x25ec2bb8371040e 0x21cc0f58581071e 0x8e6101885b0016 0x8e611c85b11175))) (q (q (w 0xf0c132c9091175 0xebe45a8323878a 0x5141e6cd590079 0x2e8c1f883cf1766) (w 0x1da438583af1162 0xf1c1e482c90bc6 0x80c42d820703d6 0x8e445c800b10e6)) (q (w 0x1fc2a142c98c9a 0x95440289f10556 0xcfc56181190dbe 0xb244d98bc5020e) (w 0x22d444e880d034e 0x216c0058873040e 0xb2611c88b90406 0x1fc051847b1161))))) (q (q (q (q (w 0xf141e1825513e2 0x2eca1d7c00b10e6 0x81c5d183cf079a 0xf1c13288b0878f) (w 0xf141e1870f075e 0x216c0058873116a 0xb2411c88b90406 0x19d424885cc84cb)) (q (w 0xe041df82f31176 0x191415583571306 0x27c44a682a71112 0x69c1e5883100fe) (w 0x8e445c889d101a 0x27643ab82650dd2 0x80c42d82070646 0x21cc5e582c9116a))) (q (q (w 0x272a164c1eb0016 0xd441df82230556 0x26cc5cd833f0602 0x2f2c164818f020e) (w 0x22d444e880d034e 0x216c0058873040e 0x1ba411c88b90406 0x2992164c2651292)) (q (w 0x2e6c19f80ab0be6 0x20340d38bcb03d6 0x216c10388b5113a 0x22e400588730406) (w 0x22c413286e90472 0x49c6ac40ab8592 0x41c0c7807f1746 0x252416488b10156)))) (q (q (q (w 0x80c42d820704ca 0x20340d38bcb03d6 0x22d40058873113a 0x5440c6400b883a) (w 0x42462740ab811e 0x24ac61241278016 0x1541cb831e82a3 0xb6c18f4055844e)) (q (w 0xff402c8cac83d7 0x276c59980cd004a 0x124404a8bc3160e 0x7fc00640cd8016) (w 0xdc0838ce8801b 0x1f0c0e489cd033e 0x4fc39b882f06be 0xb9c5e5815b02b2))) (q (q (w 0xdf41cb8399001a 0x24740c6400d8b22 0x93413381ca806f 0x261c23541ff84ae) (w 0x276458789e48407 0x2d02113c095121e 0x1fc41b8737173a 0x7fc677833a8473)) (q (w 0x72a132c4ab04ae 0x12e407c4267889e 0x16cc53288c281f3 0x134414442c991ca) (w 0x15fc33e42898a56 0xc0649c8c4485b7 0x3cc1df8a4b0f91 0xc8e61287350dd2)))))) (q (q (q (q (q (w 0x6e60dc85bd0811 0xcee082821f1771 0x99e2768b4904cd 0x3965a483f701c9) (w 0x15143f1851f0f15 0xcec20084ec875f 0x48c551421f843e 0x136c483896f1782)) (q (w 0x2b9c2f380108247 0x48c56a433b86d6 0x88411280c30206 0xdac528801105b6) (w 0x1c7c44640c399ee 0xc9c67a41239336 0xa4460a812317ae 0x6f456a8a1d0362))) (q (q (w 0xbc45b683030aee 0x170425780c303c6 0x2f2c2cb845d0676 0x874015858f125e) (w 0x10d412a824f04ae 0x3c5278a5100be 0xdac10f8457046a 0x99c227816c80bf)) (q (w 0x115c072805f0396 0x369202fc36b043e 0x115c02f899505d6 0x17e1b580e5043e) (w 0x70418b887b051d 0x1b644e88095052a 0x30e00586590d7a 0x2c0c78ce70315)))) (q (q (q (w 0x5b66058c9c8247 0x2f2c194866b0315 0xd41fb819c837b 0x25c447240e581ca) (w 0x206c3ec888119ea 0x4fc0cf818a833b 0x1c67580551156 0x1edc3fd8573033a)) (q (w 0x22041fb813d07a6 0x232c40d87d90bfe 0x370457040559796 0x15cc47286150a3a) (w 0x15434a89df07ee 0x10f446584231202 0x41c0178115006a 0xfdc0048cd111b2))) (q (q (w 0x350a02ac0e511f2 0x13d428e893f0a0a 0x239446c84231202 0x2d2407288f919a2) (w 0xfdc02a84f3095e 0x22ac4838a7c827b 0x1c40d85050fb2 0x8741c1807f014a)) (q (w 0x13cc200813d1196 0xfdc44080551692 0x240202acbcb0bfe 0x4f64878729184a) (w 0x1fc5af881b12e2 0x13d447283f109be 0x220428287d9036e 0x69c09e8170833b))))) (q (q (q (q (w 0x22ac27a85051036 0x2f2c00388e511b2 0x72e28283ce82e3 0x16ec37d870d1ae1) (w 0xe641268652843f 0xd441a68012844b 0x93412b82650eaa 0x349c6948c74849f)) (q (w 0x17b41b58b6884cb 0x1b2c321426784ae 0x206c66d8d07031a 0x169216dcbcb1202) (w 0xb6c0b58afd08a2 0x26d43478d071092 0x240454e82190d2a 0x243c3708dbb0ff6))) (q (q (w 0x9ac5e5881b031a 0x243c3708dbb05b6 0x5ae5e5881b031a 0x2dda135cbcb0db5) (w 0xe8216dc51d0736 0x232a181c8971546 0x33d42384327879e 0x128219dc81b19ee)) (q (w 0x7cc38880ab0102 0x2f2c28c82470de2 0x44c27643838016 0x277c221846e8737) (w 0x2ab429a86950e26 0x13dc27c851d0316 0x44c3ec89010342 0x32c27a84ed020e)))) (q (q (q (w 0x239440d88d911da 0x32e5e58cd1089e 0x684086813d0315 0x14141cd413d9796) (w 0x113c065813d0fb2 0x206c46c85a91102 0x113c07740cb91ca 0x4f65e5829481df)) (q (w 0xa5a0d0cbcb0525 0x2f2c1df42939796 0xa5e5e583bc852b 0x63a0c5cbcb0315) (w 0x2f2c0c6418f9796 0x6465e58190831b 0xeea194cbcb0651 0x2f2c19543a19796))) (q (q (w 0xeee5e5853e8657 0x2a721decbcb152d 0x2f2c56743bf9796 0xf165e58aaa8787) (w 0x24c21e3cbcb0cc1 0x2f2c36c43c99796 0xf365e586f28797 0x1e521e9cbcb0e79)) (q (w 0x2f2c32c43d79796 0xfb65e58a9487c3 0x199a204c00b0cc9 0x2c37a440b8016) (w 0x105600589b8881f 0x1a8220ec00b0ded 0x2c32d44258016 0x10d65e587b48867))))))) (q (q (q (q (q (q (w 0x1db217fc00b05fd 0x2f2c09444378016 0x1e5e580068253 0x2bf2221c00b1349) (w 0x2c57c444b9796 0x11665e58b8288a3 0x19ba226cbcb0899 0x2f2c29a44639796)) (q (w 0x11ee5e58b2c88cb 0x217a23ecbcb1931 0x2c636447f9796 0x2f2c42144819796) (w 0x12760058c9a8907 0x1e1a215c00b0855 0x2f2c49a44a19796 0x12b60058a5c894b))) (q (q (w 0x28fa0f9c00b03e5 0x2c0a544b98016 0x13365e5853a8297 0x14c2267c00b0b4d) (w 0x2c0ab44d39796 0x13565e5867882af 0x28ca26bcbcb1855 0x2f2c66944d99796)) (q (w 0x6965e581a489cb 0x1b020bacbcb02e9 0x2c14744e79796 0x7e5e5801e851f) (w 0x3da0b1cbcb02c5 0x2f2c5a840f78016 0x13fe5e58aca89f7 0x33721eac00b07a9)))) (q (q (q (w 0x32ba28ccbcb0016 0x1a8a292c00b1796 0x2f2c516452b8016 0x14d65e58cb48a63) (w 0x267a29dcbcb16a5 0x2f2c687453f9796 0x154e005864a8a8b 0x31422aecbcb0bc1)) (q (w 0x2f2c6dd455f9796 0x158e5e58b328ac3 0x2f522b6cbcb1065 0x2f2c58245719796) (w 0x5a600581688b0f 0x9ea2c5cbcb0f35 0x2c6c0427b9796 0x169e5e589268b1f))) (q (q (w 0x362a1dccbcb0771 0x2f2c19645a99796 0x59e5e58166865b 0x6a20bcbcb082d) (w 0x2f2c039401b9796 0x16e65e58aa680e7 0xa6a068cbcb01a1 0x2f2c067429b9796)) (q (w 0x6ce5e581b2819f 0x91a14ccbcb0531 0x2c1ae42478016 0x6665e5819886bb) (w 0x1b0a0f8c00b03e1 0x2f2c07345bd9796 0x7365e581cc81cf 0x290a2e4cbcb0e29))))) (q (q (q (q (w 0x2f2c0fa45cf9796 0x4ce5e5813283eb 0x2e0058bcb0749 0x2aa18bcbcb062d) (w 0x2f2c06640ab9796 0xe965e58ce8819b 0x8e201bcbcb006d 0x2f2c19142399796)) (q (w 0x6e65e581b88647 0x30a1d7cbcb075d 0x2f2c09140c39796 0x2a6c303831b1036) (w 0xa5c2d4844b0742 0x1c311884911da 0x17761be88ab0247 0x5c421182271035))) (q (q (w 0x6741e745e1800e 0x341c30685e11196 0x23e42ee88ab0246 0x48e28e805506d6) (w 0x17d426e820514b1 0x188c25e8589095e 0x13bc47c42058a3a 0x1dea25ec41f0846)) (q (w 0x89e0038171044e 0x12f4113825705d1 0x358447c42278b2e 0x18f22c4c41f0846) (w 0x12bc1ac85f5044e 0x1d544658589127e 0xbac102805503f6 0x188c1e181230982)))) (q (q (q (w 0x1cd44a486e90a3a 0x1cac4da87291322 0xec2091c901184a 0x16ec50c8cf702de) (w 0x1f62091c0070246 0x13f4282830b19f2 0x1cd44a483cf1036 0x258c4408901184a)) (q (w 0x86415f41fb8246 0x190c14b83a10b3e 0x15e4042844b06fa 0x4fc02a881b1156) (w 0x232c0b988f914de 0x26d4091828103f6 0x1ca439586e91322 0x188c28e8c250e6a))) (q (q (w 0x21642488ed1202 0x48e45581a71035 0xdf41ba41fb810a 0x24042fa851d0252) (w 0x2204646834506c2 0x33443ec8d431156 0x108c0cb86948253 0x93c40d88f913ca)) (q (w 0x258c00381070236 0x1a401c89cc832f 0x65c20d833d09e2 0xb9c22784af19a2) (w 0x1a440b4403982de 0x1c941df82970a22 0x13743fd86e30e56 0xdf409f800d0bd6)))))) (q (q (q (q (q (w 0x147401c85910c6a 0x212447682e71202 0x33446a184f51156 0x2c11f4039895e) (w 0x11ec14a8bff04c6 0x7b4374870b0e96 0x1cec39287211322 0x3dc207850f0d6e)) (q (w 0x41447c84410846 0x13c41f183ef00be 0x13dc27a884911da 0x47428e834509f2) (w 0x113c2578755009a 0xe448088810802 0x22ac6a187d919a2 0x13d4193805506b6))) (q (q (w 0x3600686348017 0xdf448786e10741 0x41c08d820f13ca 0x4fc487818c8073) (w 0xe41d0841b0dc2 0x5a609188e48073 0x19043fd837d0c01 0x33d426480070d72)) (q (w 0x1e0c5ff848d0a56 0x2c2439089910e16 0x47c28e83bd0a1e 0x23b4042800b1202) (w 0x5a44728cd11156 0x2774082844107c6 0x232c02f88f90846 0x13b42578401079e)))) (q (q (q (w 0x13c41f788d909e2 0x13d4042419780aa 0x23644728169032e 0x5bc0ce88d8832f) (w 0x27720cec3cf08d2 0x30d4094420582e6 0x1540cb800b8016 0x5a446c88e5010a)) (q (w 0xbc42b3861c8253 0xaa41c5854d17de 0x1d5404580991416 0xbdc3db81290226) (w 0x1540b988f911ca 0x232c0cb88d91202 0x2392094c19d1036 0x236409484f503f6))) (q (q (w 0x6740b888ca8253 0x12f428741718252 0x14ac17f84c30b2e 0x1ca438c8511091a) (w 0x1a5448789df136a 0x23b408f881b13ca 0x2404005851d020e 0x5a40428cd11196)) (q (w 0x1c0b8805511ca 0x23640cb819d0252 0xab41a384448017 0xeec29680390432) (w 0x33d41be85bb033e 0x83c00387d91036 0xc444b1811b022e 0x41c0ce88cb0016))))) (q (q (q (q (w 0x23b44558cd1032e 0x16dc6d6400b9092 0x1562d88b168073 0x1c12042c19b0c91) (w 0x79c112411b8c0a 0x5c60d584fe8253 0x299206bc5b301ad 0x21c20cbc3cf0d02)) (q (w 0x1e9a0cdc887132e 0x21c4437888515a6 0x1f7a0cec88110fe 0x67e405881f1602) (w 0x22ba0d5c107031d 0x7ee40f88e9034e 0xf5a10cc50509d9 0x8963468ca30e1a))) (q (q (w 0x3a210dc0a50435 0x207c0fd84af021a 0xfdc28284f30fba 0x25a2113c8851692) (w 0x8fe561898d0782 0x233c11f8777044d 0x97210dc95d0436 0x2410d802f006a)) (q (w 0x4fc01b402f81ca 0xb9c19f8dbf1af2 0x5bc04a85bb115e 0x36fc2a040359136) (w 0x17142df810703de 0x5bc04a85bb006a 0x25400340359136 0xd6c01a80068437)))) (q (q (q (w 0x16141078336806b 0x19ec01a420f85ce 0xe9408389b2844f 0xdcc31a837d027e) (w 0xd341a88853048a 0x22bc1738227067e 0xd60fd881f006a 0x2402113c40f0e85)) (q (w 0x32ec14b423f8b66 0x12bc11782c8849f 0x11cc20585150bfa 0x7416886050156) (w 0x62c0878107031a 0x8bc10e88ca845f 0x23640e2884904c2 0x1fc36a87670e46))) (q (q (w 0xe841a0818b020e 0x1a6c0c686d10dc2 0x265c1278a5b0dae 0x7ca0e2caa3112e) (w 0x71433182bf0102 0xe8414583430682 0x1a6c370818d0316 0x296c12786d70da2)) (q (w 0x225c42488ed132e 0x47c5af40819546 0x8be1b585c0838b 0x10410481150075) (w 0x9a41f881451b0a 0x48c2da8007038a 0x48c2da868b1342 0x16cc09141459342)))))))) (q (q (q (q (q (q (w 0x221a0a2c1451a5a 0x27e41d541c58926 0x14145a4425d8a3a 0x10142954115822a) (w 0xa2e202867484d3 0xa5c14a8c8905f2 0x227a15fc6e10e52 0x96e1c2815304b6)) (q (w 0xb2646085b311b1 0x233a0dec10d0379 0x5f2185c9010b66 0x8fe164851d047e) (w 0x14da187c30f1735 0xe52193c18d0126 0x3dc1ae86dd03a6 0x74e085851d0a36))) (q (q (w 0xf9c21086f90829 0x1ca44ec847908ee 0xe8415b81d30a22 0x63c0858125052a) (w 0x1ba44a480ab0756 0x124426b84f909ee 0x15ec267834a83a7 0xafa19bc2bb056e)) (q (w 0xa5c2e685cb04da 0x243c00186e1066e 0x1be43a0818d07ce 0x1054212851d0a16) (w 0x11dc01c87190a22 0x1c3c39a876308f2 0x124427c84f703a6 0x2ffc26785ca8007)))) (q (q (q (w 0xe520e9c70f0ec6 0xa541a381250822 0x74c3748949052e 0x1734349818a824b) (w 0x49c205857b029a 0xf9c09281d103aa 0x109437c86dd0e82 0x147c28d824701ee)) (q (w 0x124427c84f70a3a 0x4960018093011e 0x74628889930a6d 0x36607880d90d2d) (w 0x3c605581270315 0x1cd2084c1090811 0x1e2c23c41d3851e 0x54c44341d5937e))) (q (q (w 0xe0c193426d9142 0x91a193c435031a 0x11dc01083fb0866 0x2ac0a6850b08ea) (w 0x123424883268043 0xf5c391869b0912 0xacc00343278c0a 0xb8c1788360866f)) (q (w 0xcf630280e685c7 0xcec1468d3d08e1 0x2342146c60519ee 0x144c409888f186e) (w 0x87403683ce8677 0x7160e2888e80db 0xa9c154822906ad 0xe0e6d88b5e86b3))))) (q (q (q (q (w 0xe0a16ccd8305b1 0x2221c1cb5f0a0a 0x1d40dd817f01fe 0xe9627a83ce872b) (w 0xcf64cb83b50679 0x277c62d89b70a1d 0xed65ff84230e0e 0x116c22f8c5507fd)) (q (w 0x6ec0f243bd87ba 0x41414484490202 0x6c41c18193077a 0xa265af81171342) (w 0xffc1f3c3dd094d 0x36cc02f828901d6 0x36e40e28487076a 0x45c20683e31a5a))) (q (q (w 0x86427184af16be 0x2d7a10ccb5f022e 0x117425342898a0a 0x1940978102881f) (w 0x116c39c81bb072a 0x64c21d84b7094e 0x26840d8807516be 0x44c27481e5045e)) (q (w 0x10341c18219081e 0x3ac1ff410396be 0x17c25383dd077a 0x2d7c0c9810309da) (w 0x40e144840d0362 0x17241dc82bb0971 0x12d447283150476 0xd8c1b288df1026)))) (q (q (q (w 0x108c2db8385155e 0x141c531881a845f 0x794026822f02a6 0x26d427681070226) (w 0x12bc4a4867113be 0x6641da870f0e0e 0xa240818db317fe 0x2d7c24381fb070a)) (q (w 0xf8c6968db9038a 0x40e10c80710706 0x239210cc5b302d1 0x16cc2db8db3028a) (w 0x1004275422f9a5a 0x13442e1833c86c7 0x64c27884eb020e 0x2efa19ec10106c6))) (q (q (w 0xe2e1c580bd18f6 0x145421182e91b65 0x5ec22e813f00d2 0x2fc023812f094e) (w 0x2d7c0c980990716 0x26840d880751a5a 0x1684264826885d3 0x134c15981b30676)) (q (w 0x204c40d89b715da 0xba400380cf102a 0x1a6c39181fb070a 0xf1c1eb87290eae) (w 0x47c6968db9090e 0xe0c0f2822f16be 0x12bc2788107038a 0xa2427580d3097e)))))) (q (q (q (q (w 0x19cc06f41b38206 0xb52134c81b136e 0x266437086c5062a 0x33c34a890f0566) (w 0x8ec15d86628677 0xb3c6d985bd0866 0x1a42f683150596 0x5742e482d506ca)) (q (w 0x4bc4a4867102f6 0xe2c17480bf0e4a 0x239419d80070132 0x69c0a9883d11be) (w 0x6cc0fd838504d2 0x121c0c984bf01a6 0x2cec0388d2d1b72 0x6c403a804d16be))) (q (q (w 0xe0c0f2822f1342 0x12bc2788107038a 0xcf4081828909d6 0xe0c0f28075045e) (w 0x1c40e289a10362 0x2d7c08182891676 0x34c08984f081a7 0x34e5af81030512)) (q (w 0x41422d80b302f5 0x64c5c98c290176 0x2d7c28280f50226 0xcaa059c9a10362) (w 0xbe43668b470426 0x39c13183cb0332 0xb4414687990c0a 0x41c08b80710336)))) (w 0x9b445283ff09da 0x2ee45585b31016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(1,1260141844575742986795683254864564286912667662),(2,3874194599633979097127),(3,1425454),(5,12550291568),(6,842273747042017394),(8,98967590600843),(9,98967590600851),(10,1053922586415644778),(11,14161666199),(12,1277980),(13,765690009562390577),(15,411079378153817808309071771250501725012002),(16,249954597565127451110567213226614050591508741199487003),(17,12148154512),(19,127242025229758921382625287),(20,119309226369078),(21,14832746610),(22,15167840391),(23,837765747019055218),(24,129204897710126),(26,102816619135090),(27,19647110820264355939172366),(28,12322906976431257542670),(30,1049463522311200918),(31,15827815375333176762400),(33,129206710583410),(36,34155069282443883503075345),(37,990894732291956769),(39,129207784415402),(40,64080706283422559432220811),(42,13577366650333239771216),(46,66497856892333821558685842),(47,15771811954),(48,309519165923789312967666040849),(54,13892788366),(56,12214255649),(57,2535603291075452371180973009010735),(59,2535603291982294453977864919719968),(60,507612241893141447603477659787),(64,3772812946342080288037623673651231),(66,33551270577037458050113565),(67,837769591618191382),(68,103916332548273),(69,842269349062525062),(75,102262031114298),(79,932325396946477086),(84,12281446446),(85,10551947481160811274251),(86,1053955570421989418),(88,309519165923762285324668370958),(89,116562259501089),(90,276878198174161652819479450289467636353755606197534754),(91,309514329224238038089688408086),(93,10848131509131330988964849199719172085445352080568315229249546),(97,30242411650265579258620803377854152735),(99,932345188558454918),(101,80821755969562),(102,2292172281940586796185709946601503),(103,86441553765684210439544854),(104,20273120532418444897393899533225943065),(105,7711666866596600094753),(107,37783101309056312618377276),(108,710602367484690443780088840211),(110,4787193422950786419182440184782988),(111,7651278878),(114,15771689074),(116,460551175815944405605543043094),(119,6567734528705788272754),(120,8296213657101981575848109505986585),(121,309514329630174497402702397472),(123,15052993577442018426905),(124,7859114700806605160595),(125,11843372712352948256828),(126,747778050270777577357435068458),(130,14228750536),(132,122404993754203550075928582),(138,1253511),(141,36876480731300742438445082),(144,842273746773524627),(145,7516987425),(146,10323081990764486588400011214142199506153498730521),(147,15089589791725851959306),(148,8670811987840976789619),(149,1562802403186180128),(150,14564294809),(152,85770296361021),(153,170161456581011569414705721242754954313760),(155,4482848325663525781442146834940040),(158,11142328842871013425166),(160,977397681265098894),(161,710615365872289090911743508506),(162,1058426184230772769),(164,101167352111155),(165,14351832620417824284678),(168,10588994101595125514272),(170,8670992132375961755799),(171,222846737750257574251306500102),(174,8117481711128026448011),(176,124256559382697),(177,11806740428032691372064),(178,102264984453263),(179,36876591438790081061969952),(180,917537),(181,3164357989393080292242991897329678),(182,6863017558367844589683),(183,102816619053134),(184,6715317487941473239071),(185,129205167054962),(186,36876591425294127935930394),(187,7600900817820719300686),(190,113256207982670),(193,116562125717646),(194,828762946549137542),(196,115461137514610),(197,1288047087694594070),(198,1288047087694594062),(199,1288047087694561294),(200,1288046537603203086),(202,10470228001),(203,113809521000563),(206,70729023455985529061294112),(207,11806618830841544179742),(208,11142328842871013457934),(209,86441110935733452277014553),(210,1053928084376125519),(212,927827290380312637),(213,1288112508703596558),(214,1058464673580834950),(215,86441553675610017862246425),(216,1277985),(218,294649376460740778028737757198),(219,1777868),(220,34155733486830477442940945),(221,66496713050082214595928203),(222,292170776262191395368325038105),(226,12482723873),(228,91819019944070),(229,1695897),(230,37783285790007848596013088),(231,124804368777350),(232,1282428977981034861928598644399261375155879942),(233,58654416626673469248371032388874264590),(234,827014676003635487098297434126),(235,15168381126),(236,14905419600110310195234),(237,14832754890),(238,95117554827398),(239,99515601338502),(240,579400069269878802641844559904),(242,80273610948641),(244,932325396812185633),(245,562081301574764766021884788850),(246,23757471843),(248,20771581023421935140757281818489929759),(249,14351814606019314769930),(250,767611684758361278896310435880),(251,2312459641490674747247342876098591),(253,1015841),(255,71031291813405979613388946),(257,1445708812874612768),(258,927844339320504431),(262,990903528384978977),(263,846779546632380530),(266,9002857884217955819673),(268,7449731105),(269,95662813470735),(270,13892763790),(271,36876591290178990879662111),(273,98968060395688),(274,8634004036196949147662),(275,1625854446699905096),(277,1103511113872875695),(280,102814740209757),(284,927821796849270799),(287,113257147539549),(288,10994736874783114616842),(289,10994736881380184383498),(291,14315123814493904920648),(295,284745856294081232413839851546),(300,6899906535768945041562),(301,280413442005016256858405681077111348264991),(302,309514329630138465305336471566),(306,8670897558982810214547),(307,129205166760050),(309,302093036955887881816960663577),(310,102258876604443),(311,106390084321065885076414496),(312,52178486683627208446127590441239322671),(314,1058470170803470504),(317,35667370372187780586659854),(319,1032479775902164654429017956383),(321,124258908258418),(322,309520676490623888115099762719),(323,8782736489774328554754950251675662),(324,1777697),(325,3874217107185413226530),(327,71946696584522627977409102991677710350),(328,12483526717),(329,11142328842320922066958),(330,1441187618644951072),(331,1441187618913386528),(332,36876591285657796515979290),(333,2535593389066406164736285002391578),(335,100617260703894),(337,294663884419202946561789394975),(344,1585346239040585744),(348,810742502202245275),(351,68457533955205107709237806143256150048),(354,128656685883470),(356,13825335386),(358,916113412504581402556717522997),(362,777464128104497187087668625439),(363,309519165923793816569373777949),(364,12483256353),(365,309514329630138468605683499040),(366,3501383073074167873625085761191209626340040750),(368,102816485367922),(369,115460868825202),(370,61057211016662830317445259),(371,102816619585650),(373,124257364500594),(374,1630431714076123171),(375,950359589014364275),(376,16443154546),(378,309520072839559989372977274906),(379,37782879903088132489469969),(381,128653061906456),(382,98967590625448),(383,63140865403075788378172763244100943944),(384,837748702037934110),(385,56219662802537580096380953),(386,6715425585332478730355),(387,8560262128888095883379),(389,13825441903),(391,100617462079638),(395,302090617443996643330334392343),(399,6936818041063652671602),(401,30908242676918713102727459530913218592),(402,4239479217460481894408915371786376),(403,11145232427237909024913031650583110973369859956762),(404,11437512781245968695318),(406,579418202566805153579180711962),(407,101716369694873),(408,113813010653318),(409,810744151738220686),(410,6973711529761297465501),(411,95665095450673),(412,13893034119),(421,13577312604388730871887),(423,65288746528717261354746001),(426,1053956125547126926),(427,98967926169768),(428,833264898855452814),(430,16617317561419300461217300369379508230),(431,12282380441),(432,134154512908402),(433,118761551609970),(435,116562259992721),(437,15772442738),(439,842271545871089778),(440,124258102993071),(444,6899906535768945041547),(449,1105953),(451,39216931939441972540383522010923368584),(452,309519165923766794971609792538),(453,35893395348083562082819405795099287691),(455,15705333875),(458,4462590679998852837931399955751051),(461,118761349914771),(463,37783285789990254262239274),(464,1441187618913452064),(465,510065452177263877572287389728),(466,1695833),(467,128105655492774),(468,134705409581170),(469,10551947470165694996494),(470,71031328720404924974973062),(471,510068172777001970134952443933),(472,1058459724100780146),(474,302089711708984238976159760443),(475,3712114281821225104548105948495898),(477,36876591425261138560073742),(479,11806479192865420607517),(480,124808731189362),(481,37783285790007848596078624),(482,29319698112917294823981078),(483,227057339383918),(484,36876591438807675664269391),(485,237502699847790),(486,230905630081134),(487,1769679),(488,7526992244335807979656),(489,228706606825582),(490,1022662088029581465168818470943),(491,235303676592238),(495,1585320401054597152),(496,233104653336686),(498,309519165923766780676683456544),(499,117112015798472),(501,15168299209),(502,4353913537139225280591),(505,309512515282083774287235506198),(508,1695948),(511,116562393710707),(512,14295916658),(513,7464206541842138004810708526923810),(516,1823976541990764550),(517,1841990940500246534),(520,10551947470165694996502),(521,14027399283),(523,20771662180298961502388160993769775136),(524,842273747377504403),(525,842273745968218226),(526,1837523629186318408),(530,1769969634775760968),(532,109416420679159036405989418),(533,2535581007247792759326507889188896),(534,470971068918818948124597689843786860150794),(535,6775141881294957427093696311558214),(537,1751918947952836614),(538,36876591425261138560106518),(539,4317051569790144544820),(540,128656887890123),(542,1053956125546889354),(545,14942272545964605792262),(547,101167352160403),(549,940931148534693687421135396896),(550,4612122915974116933661),(551,14161174642),(552,15089702383366206349318),(555,129207784546474),(556,10551947455322220896270),(561,36876591425296876782092320),(562,29319845686869884500394006),(565,1585320401323098144),(567,12765696388745191309338),(570,12322920481182758551622),(572,12322920481182758518798),(574,6126025545815589565057008316809254),(575,24181431311148993462222862),(576,3367562265836156610353361436879653547649679366),(577,272370687658154441881203982350),(586,16443416690),(588,837734408319787040),(590,15053106169082507141192),(592,4612217505313005895728),(594,36876591425279282448302112),(596,14027440272),(597,102816686727315),(598,14942074387581001416719),(602,15704367200),(605,1058460275534569670),(607,118761484501107),(608,15168348274),(610,15772229746),(613,519980155276815853417406922766),(614,302093037066631381259227709457),(617,37783285817036593588559932),(618,302093036956032014048943144986),(620,36876591438807675395760160),(621,13825605713),(622,12765696388745191374874),(623,113813212414094),(624,9003002016999626956948),(626,4353927050686684987424),(627,34155991687194967395319822),(631,129758144315506),(637,36876591425279282179866656),(640,13893181555),(644,7140235161609678654624763700576270),(646,115461271756914),(647,12765696388745191374922),(648,1585320401323032608),(652,747946132074413629102683208434007549250707568810705108998),(658,1360506088666468073205565375538345876388053023),(661,3689749681293335527448),(662,19647258394216945615552526),(663,12987016787981636993041),(664,36876591425302374742835242),(665,279803768724178316658479456278),(666,4353918048985189834794),(668,12322934001327489499150),(669,272370990074094800674102657041),(670,6863013045421294633075),(671,272370990074094800674102657038),(672,272361317486784133336708333582),(673,19647110820264355939139598),(674,309517351944682983435171766286),(675,14020579407057715413051),(677,23757406307),(678,124257364779122),(679,6899902034917157068915),(680,86441775180659589822799886),(681,71946960255851707316687074760767832095),(686,36876591452328371358941234),(687,309520072249192106574746091552),(688,1441237650182111264),(689,29319698112917294823981070),(694,579410950266383153657041829919),(696,70729761154593000979169306),(700,6936818041062712983666),(705,1098981675721973874),(707,36876591425279282448367648),(709,279807698323392388059114111008),(710,279794095989244148338743451662),(711,1010265462141132823407404638240),(714,1585346239577718816),(718,13288988841),(722,277331515939561726010775109666),(723,10552375365456609140750),(724,528181378281776873853403463729148384788512),(725,1067481765285863566),(726,15906717868),(727,129207784399023),(732,747675611052908593),(735,842274297670320242),(743,91277958146518317667762190),(746,9597673587),(747,940872213031940002235445379123),(748,127555630997619),(754,1017916332539568242),(755,124257096343666),(756,124259311075466),(758,129206173646962),(760,6863017558368448749683),(765,124255217016946),(769,8338901214297434013810),(771,213862998491190),(772,2535585955985303143781221217329166),(775,8634008573885799587975),(776,302093036956031999753815719961),(787,15704481907),(788,309519467786282299260091490318),(794,842273747041992818),(807,294653607738034443126019719199),(808,13893034107),(809,6936818044912748806259),(810,15704383578),(811,6899897520321339637874),(814,15570690183),(815,15571108047),(817,14315123789751604543522),(820,15089887040847405711394),(824,3547451),(825,309519165923766794971811274812),(826,3874140545991747928098),(831,6899902032168378056819),(832,119311172780147),(833,16443392150),(835,37783285803524145505853482),(838,1917051),(845,3514655),(846,1007731),(847,14496686215),(850,215512265932854),(852,113811735601266),(853,10884029392041627942946),(855,11031603344631304355874),(856,3219755),(857,11585609222861279871023),(862,3481903),(866,11806479192865622130736),(870,3547447),(871,309521886412756851503273320474),(872,3383611),(873,309520977762821076142776508458),(884,3547457),(887,224308358955062),(893,12322785372643577421855),(895,3219811),(896,12987016787981905813536),(897,3219787),(901,3481935),(902,3514703),(908,12986944727088460570656),(910,2842945),(913,3514715),(918,102816686727334),(923,80273610948638),(924,129206643695786),(931,37783101309053563100954672),(933,32342381650910976496230442),(936,100953275426701323391918094),(938,80273610948720),(947,3449203),(952,27808651491856696322809878),(953,309514328670813196232205615135),(955,128651182596171),(956,264946977058590268120166260767),(957,128651249950750),(960,37783285789990254262222880),(962,124258706907271),(964,11806425149670160719904),(965,113256207958097),(967,123616834470152191827386402),(969,113808983597131),(972,36876480744811541320515610),(1040,34156139369260888915304480),(1045,837749804301860922),(1047,80273610948672),(1051,927821796849270862),(1053,80273610948698),(1055,80273610948704),(1063,123617277192009961460531234),(1072,13892804755),(1073,34155991763780352463994912),(1074,34155991763778151293124625),(1078,35665710003086612272193550),(1155,9664077871),(1156,12322934001327489499206),(1159,3383583),(1165,1058459725644292241),(1167,837722313356206107),(1170,3383599),(1172,12986944725439260139551),(1173,2892063),(1174,13578424996245872812077),(1177,37783285803501053144326176),(1181,936862535235518603),(1188,3547423),(1190,1058448728514674830),(1193,11806425149669892284448),(1194,8633913931764177690667),(1195,2482463),(1198,15704998011),(1205,127556637810823),(1209,2535581008154634621428875781341216),(1210,2629947),(1213,127558516924591),(1214,96768768565387),(1215,3121505),(1216,932341891634348167),(1217,11806208974139200765984),(1218,3514721),(1219,2892097),(1220,309514329630138468605683433504),(1221,36876591438790081330405408),(1222,15168036999),(1223,3121473),(1224,3383643),(1226,1523835),(1227,4243246565901516333082),(1228,3416379),(1230,707150362641645626),(1232,1179681),(1233,80273610948732),(1235,13960339658),(1236,34154552733070276633559054),(1237,279807093454649707523289243680),(1240,3547439),(1241,100617260753046),(1242,3416445),(1243,761886),(1245,13825335326),(1246,13825335360),(1252,103366643826827),(1256,36876591285657796515979286),(1259,272366455901177885670229934094),(1260,3383631),(1261,34155733468823776454246414),(1262,15705161839),(1266,10551893420373096783894),(1267,12322780866295170981919),(1270,15704383518),(1271,127556637876399),(1272,100617059385486),(1273,128656685785118),(1277,129758144053347),(1278,1053928081825734717),(1283,85768349671451),(1289,14295441555),(1291,3481969),(1292,15704899695),(1294,1278045),(1299,3383659),(1300,114363101986951),(1303,11142342363015744405542),(1304,6494024117452704669832),(1306,96768768458887),(1308,35667370372187780586659862),(1316,37781330205425513064038426),(1322,3481963),(1323,103915594293390),(1324,14020088509750865256508),(1328,128656685785135),(1330,14094557334),(1331,13577366650333239574576),(1335,12765628834750780792858),(1338,8707628864760642625600),(1342,2398324453952106733582),(1344,1058448728716075162),(1357,122105197422654854925770786),(1361,102262097829915),(1367,12765709902292852490266),(1369,240188176272918688670088126495),(1370,302086689431369227345535959066),(1373,102816485294234),(1375,70729872118832601561677962),(1385,309519165923712737481087778833),(1388,109412398870107956041179215),(1389,96718234826095207838384153),(1395,15168102569),(1398,111225344855148633803726895),(1400,116010826260627),(1408,96718677764131256539545629),(1409,1851593),(1414,117269494144196338226946082),(1416,792729753094414482),(1420,14496194583),(1421,12987485171139580911648),(1424,846779546028318867),(1425,15570616455),(1431,114852565098911132782780508),(1432,14496194631),(1437,118760544854169),(1438,3874140543242431954978),(1442,113261912383542),(1444,14496743559),(1447,279807093454708262015361998880),(1450,1058449279075721355),(1451,13577366650333038239821),(1452,129202415288454),(1453,96768768483463),(1455,1245217),(1456,1058449279075868826),(1458,37783285790013895976951867),(1466,96768768688297),(1467,11806479192865622130720),(1468,11806479192865622065184),(1472,1022419930287661190),(1475,977381181140508729),(1476,114363102011527),(1480,103915862761628),(1481,7969714102104837218440),(1482,98416425255046),(1485,101167352111254),(1486,788210208669253766),(1489,15168299174),(1490,927841585306673206),(1491,1017927327454445702),(1493,129204025663563),(1495,11437499272096421175334),(1497,15570952358),(1498,1058470169796755610),(1499,15167774855),(1502,126039150698843693809893402),(1508,309519165923789313519502458912),(1511,927841582420713487),(1513,113254932553775),(1515,113253993013263),(1520,85222285762590),(1524,58829174300736),(1527,102816753819818),(1528,101716571013289),(1529,15167963207),(1530,842269349196808334),(1534,128656685785152),(1535,12322906976431257542726),(1542,113256207884318),(1543,79173159346191),(1544,124256626532487),(1554,12987070831177367224352),(1555,8389615646),(1556,65289410557456870878118033),(1558,101167352119471),(1560,15168037033),(1561,12766097225604768948250),(1563,12765561280206010277919),(1564,927826745054322822),(1565,819738701105192983),(1566,101167352135833),(1567,124806650757288),(1569,2474733775414228024100663272407066),(1587,128655343706227),(1589,1072092041962597307233769701408),(1593,11806208974138932191257),(1594,113259563843727),(1595,102816485187731),(1596,197919140020263),(1598,113256140496911),(1600,37782289539703984942719001),(1604,12987016787981637378080),(1607,14496981139),(1608,106390084321065885076029457),(1615,113811198918791),(1616,911230258777000025374033780768),(1624,990895282450432033),(1627,309514329630138465305336471574),(1632,9664077854),(1634,66497856761726133561598091),(1637,86441553765684210439553055),(1639,1860051525008474171),(1644,6789108968389117878408),(1650,13356496605560697380894),(1653,842269349196734606),(1658,113257214238735),(1659,13825335343),(1660,10552181678238582693913),(1662,37782473903561930608689177),(1665,104576695564622343550132250),(1668,85769423413275),(1672,1058470171138973835),(1674,842273747645841542),(1676,66498483964537087903039633),(1681,911194598675054863738823516208),(1683,1058448728514699406),(1685,128649974784093),(1686,13825064993),(1690,100063545024542),(1691,56826413324833400894414988),(1693,648580475258642513),(1696,1288131756331106318),(1698,113256207884352),(1700,837722862441324602),(1702,128656685768782),(1703,114856586867424867289514044),(1706,102262903136283),(1707,13577857593819712462878),(1710,1053944575707963435),(1719,14020579407057715413052),(1722,114852565058373787260248124),(1727,13614206068893428342816),(1735,104580717400684026562592794),(1736,97019654687312215718232095),(1738,118759068393607),(1741,111225344864161882050142255),(1745,6862837375893064073265),(1747,12766200854577834328090),(1749,128655343607866),(1751,71334740861516985543000203),(1752,14496768135),(1753,15704342561),(1754,111225344864161880439529519),(1756,737313),(1759,8321900591)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561499 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36cc3bc851d03f5 0x114c22e80bb09de 0x121c1f1840d020a 0x34b46dc81c516be) (w 0x134069880b1146 0xa241c180b303ca 0x13bc3398db28177 0x57402e845d06fa)) (q (w 0x2fc023812f020a 0x644003807f0716 0x30dc3928949019e 0x7140c981fb0a3a) (w 0x9b44518d2d1b72 0x1d406988ab1016 0x6c41c180b303ca 0x41c0158b5f1342))) (q (q (w 0xa2427584af09e2 0xa2405d84bf0176 0x2ee0a28bfc8167 0x2ce05983db07cd) (w 0x2684251812d079d 0x1a059c0b316be 0x3ac68c40cf8142 0x3d450984ed020a)) (q (w 0x59406240d38226 0x1d402e81bb0112 0x3040b2839481cf 0x36ca081c0750192) (w 0x1c430283ed0b26 0x9cc06280af1366 0x5e418480130112 0x11425780eb01da)))) (q (q (q (w 0x64c5c984ed0272 0x44c00780b30706 0x14146968db901ea 0x118422a81db0056) (w 0x145c509810500fa 0x3b62818c28815f 0x3b4057850501a5 0x268407a81130326)) (q (w 0x15a429e40af8362 0x45c59d8353060e 0x265c076c07101a7 0x2bc0e288e50b66) (w 0x54c1e7802b1a5a 0x7141c28db9034e 0x5144f9415d83f6 0x107c1fd8908828b))) (q (q (w 0x1c342fb85930a56 0xf2411a85970b42 0xe7c5b283d709a6 0x3b41c282d10c0a) (w 0x51409180d71b66 0xe140ae88151026 0x34b46dc81c5023e 0xac0fd8517015e)) (q (w 0x10142e340d7879e 0x108453a852b0b2e 0x1c8c3ab84b108de 0xf1c0ba83c9046a) (w 0x1c4302879907ae 0x47c0918d4501a6 0x145c6968db9038a 0x202c13688a50056))))) (q (q (q (q (w 0x35c05788a30176 0xc2407340bb879e 0xffc080813900ba 0x2cc0c9811709da) (w 0x2bc0f289a10362 0x40a06bc0bb0706 0xffc27680e7825e 0x79405981930202)) (q (w 0x26840d88383015e 0x8644cb40ed8176 0x5ec02e813f06fa 0x64c06b807101da) (w 0x1d41e78d2d038a 0x6c41c180af03ca 0xd8a06bc0bb1342 0x16ac23340ed89c2))) (q (q (w 0xc2409c80ed020a 0x11c13b8011061a 0x30406285ed008a 0x83402e816500d2) (w 0x1d4059819302f6 0x6c41c180af03ca 0x17606b80bb1342 0x794059819301cd)) (q (w 0x2ec4d08383015e 0x4ea034c1b100ba 0x35e02280c90452 0x22413e8daf0189) (w 0xfbc08280d70022 0x2cc0c9806909e2 0xe0c05781e500ea 0x40407f80bb1342)))) (q (q (q (w 0x372034c1b100ba 0x11c008810504f2 0x59406080c5008a 0x3fc08080691962) (w 0x79403a80bb00ba 0xe0c0c981b11342 0x2d7c28280af0166 0x3d4077404785b2)) (q (w 0xe0c0f2836f02b2 0x1760d88b5f008e 0xe1a034c04704ce 0x8b4096810507de) (w 0x4040c980c908ce 0xe5c00880450096 0x7a40158cb10732 0x56c007838300de))) (q (q (w 0x11c0d8805d00ea 0x228a025c9a116be 0x1c1c15989b51aea 0x12c24380390162) (w 0x36cc6dc81690b5a 0x1fc172800700d2 0x7ec1cc837d1a5a 0x1bc0f4802b1962)) (q (w 0x1d40ad800f0706 0x6c402389a100ba 0x3fc1cb81788097 0x26dc3a381fa80df) (w 0x11fc658809506fa 0xd9c696802b0846 0x121c0b483250202 0x28c406082ab0452)))))) (q (q (q (q (q (w 0x1940038011008a 0x36e411a824b04a2 0x1d403780691b66 0x6c402e815b1342) (w 0x2260c9804716be 0x8a41b381010649 0x11406080bf0872 0x1441f48104815f)) (q (w 0x5e403c802b0202 0x2bc008839902fe 0x1bc044804b00ce 0x1740ad807500d2) (w 0x6c45af80470326 0x92c1bb404b9342 0xe6469b81e502b6 0x11c1c1819300f6))) (q (q (w 0x1464d081b116be 0x56c007867f0095 0xd3a02ec0470362 0x144008805d022e) (w 0xa240c98b5f1342 0x2d7c0d8815b00de 0x12a02ec193008e 0x181403840698826)) (q (w 0xda40fd8c3d0942 0x1a4082845b1962 0x121c19281690202 0x36cc06082ab0452) (w 0x17412b80651462 0x56c0378011008a 0x6c45af80470326 0x12e028804b1342)))) (q (q (q (w 0x11466c8229026d 0x3d4037817b0026 0x12c0f281590226 0x2d7c02383830326) (w 0x12e02889a10362 0x41400982df01f1 0x44c07a8c29008a 0x79409683d102b2)) (q (w 0x144025807500fa 0x64c5af81b11342 0x10da022c0470706 0xa6c225848d0992) (w 0x14740e683c314b2 0xf4c4da84d5070a 0xf2a023c3c70dc2 0x16d4159804b851e))) (q (q (w 0x2e241fa8abe80a3 0x2c640ba405d8012 0x24c2284069886a 0x237422688d080df) (w 0x1a03ac7f11142 0x2fd40034079848a 0x226693800680f7 0x9aa057c59d000d)) (q (w 0xe044c140b3870a 0x7ac1cc831e8177 0x3060b98006817f 0xb72062c91f11a1) (w 0x292447440c98766 0x3245bb40d7818a 0x26641e386e10f02 0x37649980c987a6))))) (q (q (q (q (w 0x39e0e181c10525 0x2e6a076c949031d 0x9fc34a40ef86b2 0x16c447e40f5870a) (w 0xe1409940f99202 0x40e1a98c2c8203 0x1a089c6ab03e9 0x255409e411f854a)) (q (w 0xc3c07741238526 0x4b603f80ef840e 0x10d40c6812f820e 0x2252099c3d70d36) (w 0xeda09bc88f1a06 0xcfc0a44139820e 0x1a544cc83f305aa 0x54c1c281390822))) (q (q (w 0x4ee083805e8273 0x1a0a2c6e9052d 0x2e8a0a4c2850272 0xd544f8415d8392) (w 0x183c1b881cf0146 0x600083aa82cb 0x5961f886a902c9 0x3be077815513e1)) (q (w 0x4ce14c8133000d 0x1d520aac07f0ac5 0xafc2e641698136 0x4b400341738922) (w 0xc4421181f70a7e 0x3c08e412d82a6 0x17410e806d087a 0x149c288405d8142)))) (q (q (q (w 0x3dc2c7406d8912 0x28603683470cd2 0x9040bac4090d69 0x16cc3ab817282f3) (w 0x23c04985188323 0x14941dd82b70576 0x2ec0c841998b66 0x121c0aa40bb8dc2)) (q (w 0x155c2ac834a82ab 0x81c0b681848323 0x6160a1818a82db 0x1c04a82b3051d) (w 0x69e088818e8337 0x6ce0e08a2f1091 0x1be1dd806f0869 0x1bc088810f0815))) (q (q (w 0x6ee04a805080df 0x23420f2c933119d 0xaac25241e9865a 0x52c469866283d7) (w 0xaf40dc414b82a6 0xb542eb8c368373 0x1b8c3688991136a 0xe820fac3850dc2)) (q (w 0x42c08440fb81f6 0xaec15b85188213 0x62a085c525011e 0x27400341f7820e) (w 0xf0c27a8068813b 0x156431f41fb8a3a 0x1e4c3b8420d8ab6 0x190a109c51d196e))))))) (q (q (q (q (q (q (w 0x8a623782199756 0x8b64d880e7051d 0x232c42488ed064d 0x42a117c78b1546) (w 0x664085c27b003a 0x234447288790c0a 0x223c41e88df1186 0x12cc16980d88477)) (q (w 0xd7421980f10f1e 0x49428d8247083a 0x13dc047809303a2 0xbf2001c4f90006) (w 0x181466740d98492 0x3c60c8887b0eae 0xe1409c821b0c11 0x4962488901112e))) (q (q (w 0x5f41c281f502c5 0x646465888b119e 0x1a092c78b024a 0xe1409c81631b22) (w 0x230c46888e911ca 0x3dc3e441d1911e 0x2d5c155878f0206 0x40e41488910b9a)) (q (w 0x2cf40fac2bb0529 0x20a408184050cea 0x362081c1630722 0x225461682a1069a) (w 0x15fc2e680550556 0x276a06cc2070aee 0xe3c1f180ef00fe 0x40c06c897b13de)))) (q (q (q (w 0x285c4da844b0336 0x1cd4397872b0dd2 0x226c44b851d0a22 0x26544488829111a) (w 0x97409c821a81b3 0x40e46c890101df 0x34e1af8c8f01a5 0x4be1e2812f0ac5)) (q (w 0x13d400180d30fb9 0x4e447a8851025e 0x2ea001c153132a 0x332c4c4890f10a2) (w 0xe00180070566 0x11440938093031d 0x7dc1db4127829e 0x34c3e880f7024e))) (q (q (w 0x13d44698839132a 0x25cc1fe849c81a7 0x1c15983d50df6 0x24a4288806d01a6) (w 0x1b9c48789d9130a 0x23741c281630dc2 0x40c001883911a6 0x2302001c99501b2)) (q (w 0x74409280030322 0xb4416a4003932a 0x1244338888b119e 0x1e2c302822f0796) (w 0xe144cb40d3974a 0x2a8c48088971102 0x21bc30281cc81b3 0x10d2081c88d1136))))) (q (q (q (q (w 0x22146aa86050216 0x30ca085c8dd10a2 0xa439484ed1322 0x32dc4cb8511020e) (w 0x52a092c1530a3a 0xadc08881278682 0x14940cc85870576 0x20e443b8605132e)) (q (w 0x3c40858385024a 0xe1409240f18206 0x40c07888c1119e 0xc11d80d301b2) (w 0x35244454003932a 0x1c67a862881a7 0x1b8a078c9010272 0x233c1c2816304fe))) (q (q (w 0x1e2c06980f10922 0x1c2bb897a8217 0x1e3c07e836b10c6 0x112c1c88243112a) (w 0x26d40b180ab15b2 0x1ba44d88949144e 0x1cd4394872b03da 0x1bbc28886ff0d62)) (q (w 0x225c0e6851d0d4a 0x2244414889b1116 0x91a07ec311132a 0x11943ee88f509f2) (w 0x41c08b8cb7078a 0x3bc47e412582a6 0x181c092805f025a 0x3be0a983110266)))) (q (q (q (w 0x49609c83371311 0x3c409280ef119d 0x10ba077c99501fa 0x10941fd840500aa) (w 0x1b429186a50e06 0x285c4c289290a22 0x1b9437389d9078e 0x23641c281630dc2)) (q (w 0x223446988c111ba 0xc440e8810b01de 0x2dda02ac003132a 0x11b418d8aaf0e3a) (w 0x11c0a185510822 0x11e0a984911202 0xc6c6a7898f16ed 0x54c0a184110276))) (q (q (w 0x5f420b88cf070a 0x34c02388cb119e 0x7d2023cba50f16 0x24b42d440ef8686) (w 0x110c219874303b2 0x69a078c14d0896 0x4ec23240fd8126 0x3bc07e80f1026e)) (q (w 0x264450b89b50156 0x1cbc39586e91292 0x147428887350e52 0x226c445889710de) (w 0x21fa055c8911052 0xe1428e838900be 0x221443a8881020e 0x32da043c153010e)))))) (q (q (q (q (q (w 0x3c60e682db0636 0x113c22b82551345 0x13142608603020a 0x2cc423a410b86d6) (w 0xbc085877701d2 0x13d4151870b000e 0x10441e28a390d32 0xbe0788153132a)) (q (w 0x13c425783e30769 0x23f43ee850509da 0xbc083813b021a 0x240446780f1132a) (w 0x11c055808701e2 0x113c141402f932a 0x115c12a883b172a 0x17c07284c1020a))) (q (q (w 0x151a043c36b098a 0x1d6a055c51112fe 0x101c6508093004e 0xc64295814b07f6) (w 0xe145bb8c730682 0x3284228841c804f 0x1b944878a1701fa 0x9e49480270dc2)) (q (w 0x25245bb80fd024d 0x61401387350dd2 0xadc05585270a46 0x235c2cc858b0576) (w 0x6641518007010e 0x23644698839132a 0x6a013c88d070a 0x1dcc41d82350132)))) (q (q (q (w 0x1ec418d8321089e 0x2d24276858b000e 0x16642158ad30202 0x4ec61d88d70a0a) (w 0x20e44ca8027020e 0xe1446c887711a6 0xbc46088dd111a 0x1540018995008e)) (q (w 0x10440a18a388037 0x2ddc4ba82d4804f 0x238c080831b0642 0x239443c80270276) (w 0x237c46880c511d2 0x15400d888f107a 0x111a00dc9950006 0x1d440c74027869a))) (q (q (w 0x1ca44ec87351292 0x11e1058b22805f 0x146202ac3510be1 0x262c0a780910702) (w 0x1b84077811b00a2 0x1a1c4284087878e 0x24e0e181c7108a 0x2ae1ef8c250f15)) (q (w 0x221428e8c431101 0x73c0ae40e9895e 0x30ec1d587c881e3 0xf3c10e850500fe) (w 0x60a085c107021a 0xf3a08dc3cf09fa 0x1a6c08541258052 0x49e4ca83d70776))))) (q (q (q (q (w 0x4b646185b311c9 0xa0a04bc0971115 0x3b2097c017172a 0xf7c0a987351876) (w 0xf8c2b940ed8ac6 0x14c13181788267 0x265c3cc810f0386 0x16429c401d803a)) (q (w 0x2e8a029c08f031a 0x324444b4059871e 0x23e44687a91136 0x40a09bc2b500c1) (w 0x26dc23140d381a6 0x1ea2081c9bb181a 0x46a09cc88d026e 0xf0c40841438a02))) (q (q (w 0x53e0fc80068297 0x1a0aec255000d 0x294003417984a6 0x60e1048006814b) (w 0x29a0c2c96b000d 0xa8400340a78502 0x66615380068323 0x1a0cdc2a9000d)) (q (w 0x81c00341a784a2 0x74614e8006838f 0x1a051c0a3000d 0x7f400340998132) (w 0x7d6161800683db 0x28620fbc2c1000d 0x295c00341f98502 0x81e48d800683fb)))) (q (q (q (w 0x1a104ca35000d 0x153c003421b973a 0x8ee1408ba6845f 0x1a120cb75000d) (w 0x2fc400342459622 0x9264a68006848f 0x1a125c9f1000d 0x2c84003425192f6)) (q (w 0x956675800684a7 0x1a134c31f000d 0x2634003426b9862 0x9e65ad800684e7) (w 0x1a13dcd95000d 0xccc003427f8cba 0xa265b080068507 0x1a146c97d000d))) (q (q (w 0xcd4003428f9502 0xa6e68880068533 0x24ea14ecc9f000d 0x58400342a18502) (w 0x8ae115800682c3 0x1a152cc11000d 0x16bc00341ad835a 0xaa64c08006854f)) (q (w 0x1a15ac419000d 0x1e14003408b8116 0xafe2bc80068577 0x1a140c2810761) (w 0x99400340bf817e 0x816102800684cb 0x1a160c359000d 0x174003405580aa)))))))) (q (q (q (q (q (q (q (w 0x5b60b6800680bb 0x29ba003c165000d 0x15542ef412b8256 0x28e445041658ab6) (w 0x93e03b824e8587 0x350404680910a31 0x3bc1c0881f10a2 0xf1c37087891266)) (q (w 0x206a165c3cb1292 0x207a06cc2cb01b2 0x10d2165c81b1266 0x207c6a08d55003a) (w 0x25243b381650192 0x7616883cb079a 0x2282064c1031025 0x40e4578d45039a))) (q (q (w 0x6f2167c5a516c9 0x34463941bd868a 0x1b8440f87dd068a 0x70408940d1878e) (w 0x2ebc1c0837f0422 0xf2c366858709f6 0xb441e6876702ca 0x9c436241138c56)) (q (w 0xe1437486cd0ce2 0x84603f81428383 0x18141888003024e 0x14141e7812c8007) (w 0x3140de87d30006 0x181444782d11146 0x5160a28734824f 0x6f6443801b1011)))) (q (q (q (w 0x232a138c56509d5 0x7140de41e583ca 0x223c04b80d2838b 0x7408188a281a7) (w 0x34c30289950b02 0x54c127401d8622 0x26ec11f825b0102 0xb24096830b137a)) (q (w 0x34c4ca8581003a 0x1141fc801d8622 0x63c04184428103 0x764404810b08ca) (w 0x1ba44a482970722 0xaf439a83410686 0x1474047849f0372 0x223c44d888d0f52))) (q (q (w 0x20a44488887112e 0xc0440940838622 0x1fc24380ec8373 0x269c09384f50a0a) (w 0x6e418883cf0286 0x20410380830862 0x20604082071342 0x20e45189bd0205)) (q (w 0x7604080450039 0x225c40485b50005 0x42c1614003910e 0xf2c4a483111016) (w 0x1d9c0b280d9132a 0x18144ca8311079a 0xa1440d408185a2 0x16d4455890111b2))))) (q (q (q (q (w 0xe30280030102 0x59446c80dd11b9 0x181416883cd0ece 0x3bc1a080b48103) (w 0x214448081671316 0x2d630282d102ca 0xb3a001c0450005 0x212411b82af0682)) (q (w 0xe7c3c081c10a3a 0x20405a89330e32 0x34c04182d103ca 0xf2c2c083110932) (w 0x1d9c1e387290dc2 0x26540018cf7079a 0xe00e80450c0a 0x7644585bb0389))) (q (q (w 0x1eaa040c1ef0265 0x32dc109849f019e 0x228c45788ab1142 0xa6c097805e816b) (w 0xa04069c36b0576 0x6a06cc0030622 0x2da06ec887012e 0x2de45188af1a8a)) (q (w 0xb2418580f50821 0x4ec05b801b025a 0x160406f80d901ba 0xa2a001c0450006) (w 0x33c2ca40b7856e 0x3661e7811b09ea 0x72c08d8cf90f91 0xf2c4a48809037a)))) (q (q (q (w 0x223c0018c670c0a 0x13d41f184f081eb 0x33c297879c8217 0x46c27a8b870fb2) (w 0x49e58183cf0396 0x1fc4f6886d05f5 0xfac30281cb0236 0x36ac168838f13ba)) (q (w 0x3d61f580f4825f 0x4ce001838f038a 0x14c03784050939 0x227c1a58c890e02) (w 0x1d5c39488a301b2 0x1c341e58949078e 0x2c0c455882d07ae 0x22ac454880b0b32))) (q (q (w 0xb440b2838f115e 0x319c1e687670266 0x3222029c6050006 0x203c3c08d57016e) (w 0x207c40988011036 0xf1c3ab87290036 0xd040018c670c0a 0x1ca41c78311024e)) (q (w 0xd140018c67078e 0x4cc02986050226 0x22ac2d888a880a7 0x1140018053025e) (w 0x221c16886b280a7 0x14c0fc83cb0ce2 0x1be0018c670c0a 0x7e41c780f50039)))))) (q (q (q (q (q (w 0x23f205bc00300a6 0x5940498933010e 0x18141e6876705a2 0x24040f888f8810f) (w 0xb2c0b280871092 0xf343b380b705a2 0xc633805303f2 0x6ca029c06f0c0a)) (q (w 0xe44201406f8386 0x11402940878b32 0x33c6d18a7c80a7 0x13f40a087c900fe) (w 0x3741e783f10a0a 0x2de4048897110e 0xd041c887570805 0xacc0b3898b078e))) (q (q (w 0x1414191888c81b3 0xc4406e83cf09ea 0x2dc44d888f0566 0x1144048887112e) (w 0x3764ee801a816f 0x72c3e5810d0169 0x9b428e812a816b 0x2d444f8d451142)) (q (w 0xc45480b71016 0x2d602288a3115e 0x2284612892b035d 0xf3c0e584f50f96) (w 0x44e12e88a081eb 0x2d407a8d4517ae 0x202c05b88af1146 0x72c06840b5808a)))) (q (q (q (w 0x257407c80b70036 0x34640f80b50006 0x24c20b81011a55 0xe141e38783041a) (w 0x24c0e587d88127 0x2d406880b300a6 0x2ce001895d016e 0x2cc07ac0dd1035)) (q (w 0xc4ae80530126 0x24e05a80b701a2 0xd1408683f30ca9 0x27740e587d71032) (w 0x34405a80b70b62 0x2772059c0030126 0x24e00180930396 0x24c07cc3030fb1))) (q (q (w 0x206c05980d1016a 0x16343dd40938166 0x1741a2810d00fe 0xfe41f887dd09be) (w 0xc40f801b0396 0x107c55940d18622 0x127c69d89a70f62 0x13d403f80ed090e)) (q (w 0xfc41e784df00ba 0xc00d81cb07f2 0x24c188864d016a 0x1740dc40ed816e) (w 0x176188800307e2 0x203c080c9b71791 0xe1407680df00ba 0x193405a805301a2))))) (q (q (q (q (w 0x3e202ec093016e 0x240440d801b0396 0x2d4049864d00ba 0x1f4c0628cfc80bb) (w 0x6c47480b70396 0x239447185b11026 0x17605a800300ba 0x207c26f807f14f9)) (q (w 0x72c1fc83f10fba 0x28bc1138c788127 0x166c4928405098e 0x2bb405d8c890e02) (w 0x1d8c04988cf1a46 0x23d46ae8c6b0e6a 0x7e405b88fd10a2 0x17405a82b30006))) (q (q (w 0x6bc46b40b38166 0x2ee0e587d71032 0x243c05d80dd01bd 0x2cc5bc80730dc2) (w 0x257405b80530566 0xc02e81f9016a 0x1f64181881a80a7 0x3d448080b50396)) (q (w 0x14e00180b500a6 0x23a4159823d0da5 0x14c472849911c6 0x2d405b800300ba) (w 0x1ddc29d4003808a 0x14e40f88cf0f76 0x49202ec4f509c9 0xd340b640738006)))) (q (q (q (w 0x92c0cc815d06ae 0xf202ac1c700aa 0x2e8c0788bb30232 0x28c0e38339035a) (w 0x164039833900aa 0x46a01ec073038e 0x67202ac3f907b2 0xc44087a7093e)) (q (w 0x164067805480b3 0xc01e80d310f2 0xf4069800680b3 0xa02003c04500b2) (w 0xf60018007024a 0xf443f842b1109 0x1c443d886f10e2 0x21e400380031102))) (q (q (w 0x1cd4047403d8006 0x224403f809b045a 0x1c44388970566 0x12ec243825c80b3) (w 0xfe40a183f100fe 0x202c45188af1142 0xcc40534071910e 0xfe40a1843100b2)) (q (w 0x225c404888f0b6a 0x16601e8339000e 0x14b41be817f0521 0x3c0318197020e) (w 0x76c22f80a7037e 0xfe421884bb0662 0x72c0a183f100fe 0xf419c80070566))))))) (q (q (q (q (q (q (w 0x844304407380e2 0x239448088d9070a 0x1ce02c807100e6 0x207c15983a501e5) (w 0x1cc40d88131022 0x166003807100b2 0x179c13a843107f1 0xf402c836b15ce)) (q (w 0x26442164059808a 0x1b842af849b092e 0xe144c4804d02a6 0x5469588d716f2) (w 0x173a038c8e311fa 0x9b40f7818d12ae 0xe3c02a8ba300fe 0x1ce4548887000e))) (q (q (w 0x4047c07f00a9 0x221c45480731142 0x1c02c81f90006 0x1ce17c80868003) (w 0x29c28b807d0301 0x3c070846b06fa 0x169c062816307f2 0x41c0cb8a651546)) (q (w 0x1b840c6818f027e 0x1afc492869b130a 0x13d40f7807f0246 0xfac1e78ba30236) (w 0x1c0fc8339071e 0x21e01e80590002 0x1aa402a809b1055 0x2254447889b0272)))) (q (q (q (w 0x21c02c803d0672 0x13d40aa40a7800e 0xfc41e780550542 0x2d60f0883e8167) (w 0x54c6aa88d30855 0x2d411e80d70166 0xce44ca846900e2 0x405380070566)) (q (w 0xf4354803d00b2 0x2a8c0594001810e 0x2a8c0654071800e 0x447280710eaa) (w 0x601e8339010e 0x204c40c842b103d 0x202440a880b1036 0x1c02c8001007b))) (q (q (w 0x113c1714001808a 0x16602e83ce800f 0x21c44038b450035 0xc4001c0010006) (w 0x26144db87008063 0x207c1c281630dce 0x6c407881b1026 0xc40018001037a)) (q (w 0x26ec0a482c880bb 0x174326830b012e 0x400189950062 0x87c083810a8063) (w 0x44c457405d89b2 0x202c4518d4517ae 0x1c60008031003a 0x20609e808108f1))))) (q (q (q (q (w 0xacc40f89891021 0x203c40d88130922 0x33dc00e80710036 0x14fa00ec0010062) (w 0x227c13688a10846 0x33441040318002 0xc65eb803080e3 0x744ee801b0151)) (q (w 0x402001c0030002 0x204c40c881f070a 0x2024405880f1036 0xe000801d0006) (w 0x228c4548d450061 0x400e89dd0036 0x74001803d0006 0xe67288108003))) (q (q (w 0xd6c000c0450001 0x7616f80008037 0x2018c2e10001 0x934000403d872e) (w 0x25e12b8000810f 0x2053c1790001 0x56c00040b386de 0x2de0ac8000816b)) (q (w 0x205dc3730001 0xdd400040c586ee 0x3361bd80008197 0x2067c01b0485) (w 0x1e400040d185ce 0x34e0d3800080f3 0x206bc3990001 0x6c4ce40dd86da)))) (q (q (q (w 0x3b64e4800081c3 0x2079cb550001 0x153400040f5976a 0x406117800081f3) (w 0x2085c5830001 0x1ec00041138492 0x46e090800080f7 0x2090cbef0001)) (q (w 0x16fc000412384b2 0x49e00d847c824b 0x2095c50d0001 0x1794000412f84a6) (w 0x4e663b80008267 0x200dc01b02ad 0x12ac000413b84aa 0x50e0bb80008283))) (q (q (w 0x20a4cb810001 0x18d4000415384d2 0x55e329800082ab 0x20acc2890001) (w 0x195c000415b851e 0x59614c800082bb 0x2044c0890001 0x5bc000416d86f2)) (q (w 0x5de396800082df 0x20bcc41b0001 0x8c4000417f8cfe 0x67617580008303) (w 0x20d3c22b0001 0xe9c00041ad854e 0x6e615a8000835f 0x20decabb0001)))))) (q (q (q (q (q (w 0xafc000408b8116 0x3060608000837f 0x20e0cd150001 0x3400040bf817e) (w 0x7160ff8000801b 0x20edc3ad0001 0x99400041298252 0x796133800083c3)) (q (w 0x201ac0350001 0x814000400b8016 0x6107800083e3 0x53e1a8814f02ed) (w 0x2e9443b81cd1109 0x8d405380ac839b 0x1c041768020815b 0xf2c4a4849109b2))) (q (q (w 0xf5c38683c70e52 0x13ca010c3e114aa 0x77a0ffc4f10d02 0x5da0efc0b5016e) (w 0x1e40e882fd069a 0x88414141d1829e 0x6f403d811f0336 0x20443bd853480f7)) (q (w 0x81640c881f101e 0x22843f586cf115d 0xb1a103c8a9113e 0x2282107c16501ae) (w 0x202c3f58207028e 0x1f9c0a386ce840f 0x21fc442887510ee 0xbdc4514211900e)))) (q (q (q (w 0x22bc3d588a1113e 0x30e404442139152 0x13ca044c24103ea 0x17a210fc0e301d6) (w 0x29c1c780d303ae 0x51c034422187e2 0x118c1d7878b09ea 0x277411a8205015a)) (q (w 0x2f2443c4069814e 0x220443f888510ea 0x51c3028068828f 0x641be8221143a) (w 0x7431381390196 0xe3c13582fd0116 0x22aa00ec079014e 0x7640c383290686))) (q (q (w 0x147422183ed0bb6 0x167c07e81d5064e 0x108c298853517fe 0x23e4465890111b2) (w 0x734691884911da 0x1a6c38686cd0eae 0xf2c1e38205015a 0xaac313823507ae)) (q (w 0x218a056c0a713ba 0x21dc43a88790a3a 0x2b43028881110a 0x174417a40ad8556) (w 0x29c1c782728197 0x3f4022801c81fb 0x15dc1f180ac803b 0xaec152856f0aea))))) (q (q (q (q (w 0x9ac17e82f30306 0x2b603c80a7071e 0x13b403486050051 0x3ac00c8a1d10c2) (w 0x2b404581df01c6 0xe3c13582fd0c4e 0x1a600e8079014e 0x10407f802d0269)) (q (w 0x2d7c4d081df065e 0x7403481930362 0x1e41c7826b05fa 0x31c0cb401d814e) (w 0x4c06b80c4805b 0x204403087a08083 0x207c66088131032 0x2e5453240619036))) (q (q (w 0xb4007815b05de 0xf3c1f881d6801f 0x740de800f071e 0x5fc0f08222801f) (w 0x20ba034c15b0252 0x594008830503d6 0x104062837d01ae 0x1a41c789dd02c2)) (q (w 0x46007869d003a 0x2e440c8856b09e5 0x56408082ef172a 0x4400e81ad02b6) (w 0x136c23181a48083 0xe740ee81fd0132 0xf1c3c1837d1a9e 0x3422034ca1d13ba)))) (q (q (q (w 0x35bc1068a070042 0x7f403f8225031a 0xdf46a780690026 0xf1c3c183d70d36) (w 0x3140648a1d13ba 0x741c781610022 0x8634e800f0082 0x15b42a2807f0275)) (q (w 0x221443b87e710ea 0x181469a830510fe 0xe3c0b0802100d3 0x3c00e80110082) (w 0xb2007c01d037a 0x87a008c00f10c2 0x64412280218ad6 0x55c0448c3f04ee))) (q (q (w 0x740078011035a 0x108c5f98482805b 0x72439b80150472 0x2dc05a80e10286) (w 0x1e8c2014015827e 0xd042668c0f0b32 0x129427d81a913fa 0x4ec1558561040e)) (q (w 0x97c0c6807f023e 0xf2c37483d70d36 0x1064ee83c70eae 0x20443ef85211b1d) (w 0x1c8c0208089903e 0x1a415c821107ae 0xe3c4ee8161002a 0x1a74008813f005a))))))))) (q (q (q (q (q (q (q (w 0x7fa016c01d001e 0x1fc089856b043e 0x10d434d8107031a 0x10634e813f07ae) (w 0x1b8c4c889b50451 0x232c03b82970dc2 0xc2c09680850726 0x20c06480410592)) (q (w 0x1060d6869d027e 0x21e430e80e904e1 0x1814014887710ea 0x48400c8a1d0082) (w 0x1a7409f81ad034e 0x118c0fd878a8083 0x1c8c50e8da703d2 0x1a7409f89dd07ae))) (q (q (w 0x4fc1eb87230112 0xb5a034c9dd0d3a 0x1f9c43a85210196 0x220443f888510ee) (w 0x10403486051a6a 0x4fc008802d03be 0x55a007c01d001e 0x2bc163802304ee)) (q (w 0x66c0c8809d0066 0x11400740118306 0x2ba007c01d0022 0x2e40bd401187e2) (w 0x7d403e82330332 0x1244c282b0803b 0x162c14b8d4d0dce 0x18426d82130b72)))) (q (q (q (w 0x41c06d801d18ea 0x182c24a84ed020a 0x113c1f783610312 0x7b4057800b0056) (w 0xe7400881f10afe 0x22c0df80b306fa 0xbf4069800f0182 0xbf405783f700f2)) (q (w 0xac233401180f2 0x91c1d4861d036e 0x83c2d6826b0afe 0x16c03380c501ae) (w 0x2cc05180990952 0x2c0a00ec07b019a 0xd8c27581050782 0x1304082402d836e))) (q (q (w 0x119c016856b07de 0x2e4413e81910056 0x16c254801d073a 0x2cc051809900ce) (w 0x1ec06280cd0182 0x30fa00ec00f0022 0x2edc0c880af04ee 0x1ec00e81830066)) (q (w 0x42a008c011018a 0x22c07180eb0d06 0x2bc1fb800f01ba 0x76008807905fa) (w 0x218402a806301e1 0xb600e8011053a 0x66a00ac1490029 0x2cc111806303da))))) (q (q (q (q (w 0x17ea020c39d0176 0x860c882450042 0x84c28883930289 0x604030857100a6) (w 0x30e426d812f0436 0x4fc15581f704ee 0x5400c80410042 0x7c400e80110182)) (q (w 0x1a7a008c00f005a 0x5601981850c2a 0x7400881830336 0x1c0e74011808a) (w 0x4407c81bd01a6 0x2f40114007801e 0xaa451480170076 0x5e0c183f5014a))) (q (q (w 0x23044678c810f9d 0x7650e817110c6 0x37c408874b101d 0x15dc50e8147003a) (w 0x304005827f022a 0x7600c815306fa 0x7415580150411 0x2fc11a8007002e)) (q (w 0x3e42a481e3037a 0x3c008812b095e 0x2ad414b88a2800f 0x2ef427a86e300ea) (w 0x15ac2b384850c3a 0x4840cd82ab06fa 0x18c14680ed0302 0x5740a4808b00d6)))) (q (q (q (w 0x1a34178803101f2 0x4ac075813f095e 0x62c0018428802b 0x1d8c3ab8949144e) (w 0x119c08384870b9a 0x18540828b4900fa 0x100401585770afa 0x2421f800b04fe)) (q (w 0x9ea001c2790556 0x9fc00186150046 0xc401e80bb046a 0x15240f385ad0d1a) (w 0x5c0f8813f01f2 0x4ac0608007002a 0x240af800f0022 0x4ac00380eb002a))) (q (q (w 0xe00780c10022 0x6c45af803d0429 0x4401882f10006 0x48c5c84003801e) (w 0x942003c15b02b2 0x644003838f035e 0xb040e88155029e 0xc0e38177069a)) (q (w 0xdc2ea8736800f 0x3405b8b5f00fe 0xaac1a9833f0152 0x18c09f81d10322) (w 0x5dc1a682c1000e 0x57a004c003038e 0x65401b8be10372 0x1c09f80630012)))))) (q (q (q (q (q (w 0x1fc1a9833f0152 0xb040e881910556 0xc0e38177069a 0x98c35781268007) (w 0xf8435e81a0800f 0x15c0ba80ce8013 0x28bc0038788801b 0x20b2003c2b301de)) (q (w 0x1202007c1c30366 0x262c07783170682 0x227c4658bd312a6 0x41c087821d118a) (w 0x254048807f086a 0x26c400783c70dc2 0x2edc11d40118796 0x4f200ac00300aa))) (q (q (w 0x27640404017862e 0xe8c3708577124a 0x7615985b512a6 0xb32010c6050105) (w 0x110c39d8a9b0a96 0x36fc15988ed11b2 0x4440378017031a 0xeec4d889490ece)) (q (w 0x8434e83cb079a 0xc67b85810c0a 0x8d44fd85de8043 0x18e4004813d0626) (w 0xacc0b3898b0b2e 0x1d9c1e589b101b2 0x309c4058605079a 0x84400881f1036)))) (q (q (q (w 0x32004c00319ee 0x3609e829304c2 0x12b418980d50ab9 0xd0431c81d9000e) (w 0x1ba44d885a30686 0x4406c81671316 0x181467b8cf50796 0x227c30f8835118a)) (q (w 0x2544678581012a 0x31f2003c0090006 0x1e24159839102e6 0x16ec40f88011016) (w 0x33d43ab8003101e 0x16ec1e383cb0dd2 0x207c6138003101e 0x1e3028009000e))) (q (q (w 0x23d44808051115d 0xf8c5f489e68013 0x22a43e5850509e2 0xc53083d70e1a) (w 0x2c341a083be8023 0x109c21181f30036 0x141427883e313ce 0xacc47688f90fb2)) (q (w 0x43c08380e7002e 0x1c340088111021a 0x1a6c004818d0dd2 0xeec083810d07ae) (w 0x29841e589b101ce 0xc30280070c4e 0x232c028889e8013 0x26c40738009118a))))) (q (q (q (q (w 0x18140018a610796 0x2f5a004c0070c4e 0x20d44678d4d01b2 0x2984004809519ea) (w 0x1c31386050006 0x1dec06c880a8013 0x18140018a611036 0x207c00388010c4e)) (q (w 0xe3c00a40078012 0x178c18e800c8013 0x545328549095e 0x43c088818d001e) (w 0x1a6c4d88767020e 0xf5c1e583cd0776 0x241a006c6050006 0x1f6425d8a7d0946))) (q (q (w 0xc1f881cb07f2 0x160400685b51156 0x26004869d0006 0x2403f8055000d) (w 0x13d40a54009800e 0x206c2da83cf1026 0x207c00386050006 0x243c22c40078012)) (q (w 0xbc13740098dc2 0x220443b8879174a 0x21d42dd88850052 0x201c0018bcf0006) (w 0x1c01483cf000e 0x360a181da800f 0x46248805d13a1 0x5610581af008d)))) (q (q (q (w 0x262c1be800d0351 0xc67b81030022 0x50434084ca801b 0xbc2998619020e) (w 0x22bc450826f0a3a 0xfa00bc491012a 0x4f40b686bf143a 0x2d640f78201038a)) (q (w 0x7419f814102ee 0x25424880170566 0x5e00a800319ee 0x21c2b580eb01e9) (w 0x186400984f109da 0x46c0a08027053e 0x545ac81c10232 0xdf407981a88027))) (q (q (w 0x26d410c850e8037 0x1b8437185d31322 0x5f400d87890abe 0x233c44f8bd31182) (w 0x1a74001800d002e 0x360098097002a 0x561a8820102ed 0x234445180091601)) (q (w 0xc00688e918fa 0x25c00a816d0032 0x5aa004c0070026 0x2467a88ab1a12) (w 0x4c04b816d143a 0x5434e85810006 0xcfc0da4009800e 0x46408d814103de))))))) (q (q (q (q (q (q (w 0x67c4c3826e801b 0x207c04b816d1022 0x1c00180150026 0x2440788131036) (w 0x5e01c88a08013 0x13d4017826f1141 0x228c6a2859900e2 0x33dc457882d1152)) (q (w 0x2c6c1834019812a 0x1afc0838577130a 0x7bc09e854109ce 0x124400e833f02ee) (w 0x26a200dc2b3012a 0x7615989d700e6 0x1d1419f884f01f5 0x31e410b81770bee))) (q (q (w 0x122c00e81ef000a 0x1d8c6da8d9b091e 0x12d447188e9045a 0xacc00d883d11be) (w 0x189c67b83110032 0x148c31e4019812a 0x7424b80050bee 0x1e346918db51942)) (q (w 0x12c11687350ec6 0x1ca002c62719ee 0xf1c0b3898b0eae 0x174c0a684dc8037) (w 0x5f407b8b2f0816 0x17643e788c10156 0x348c6da8577092e 0x1c9439a87630f1a)))) (q (q (q (w 0x35340028091011a 0x6c18888c51186 0x233c44f8bd31192 0x1667b8627106a) (w 0x8d4105816d106d 0xcfc00f81770282 0x254c1c681a90722 0x1437489b102c6)) (q (w 0x231400a8cf70622 0x2f4c44f88cf106a 0xc00380190006 0x15a40bb40058012) (w 0x1f6427883530bb2 0x23b42c780f709ea 0x45c3ec401591ca 0x23b42c780f7002a))) (q (q (w 0x236200ac8e500da 0x213c33485f914b2 0x23b439a878d002a 0xab447289011092) (w 0x6600188ab055e 0x23640ea80250885 0x2a6c00a872913b2 0x63c0c6838d109e)) (q (w 0x6437489490742 0x232c42488ed19ee 0x22ac15788e51202 0x15a427840198006) (w 0x6e28285d9022e 0x1cd44a48109031d 0x1f641a380a11536 0x82c3aa804d0036))))) (q (q (q (q (w 0x6419f81770282 0x23b400182ad055e 0x22ac48088cb1092 0x6c3ec401991ca) (w 0x213c19f834902ee 0xf543708297052a 0x641168735002a 0x2124476800319ee)) (q (w 0x33d445589011196 0x240018007000a 0x25240d58286800b 0x664db8b4e802b) (w 0x203c409881f0b32 0x206c40580091032 0x1ce2002c003000a 0xfe400982a100ca))) (q (q (w 0x1400183f100aa 0x366c4764009800e 0x228a009c5570ab2 0xf0a00dc00500b2) (w 0x36fc47288d9074a 0x26c4007801500a2 0xf1c3ab80130796 0x1404780030ca2)) (q (w 0x1eaa007c01b000e 0x504432882f0136 0x22ac27a861b0aee 0xf3c02a865f1146) (w 0x1502009c3390006 0x340f78197020e 0xacc006c0031746 0x561c780130006)))) (q (q (q (w 0x186c483814102d1 0xf3c02a865f001a 0x4c19c8003002a 0x24007808f071e) (w 0x7e2006c007000a 0x3600680030012 0x18430d8141013d 0x341e7865f00aa)) (q (w 0x140038009071e 0xe4c1f24005808a 0x67408e40078a52 0x26072836b00be) (w 0x634083813f02f1 0x140b7800313ca 0x140b78003012a 0x260028008801b))) (q (q (w 0x49400081c5009d 0xdac021813315e2 0x26004800501a2 0x22a44518d45002d) (w 0x1c2c5eb800f8012 0x21c440581a30d32 0x2d7c00187cb113e 0xc34680c28027)) (q (w 0x21d41628610802b 0x298400a88c30f9e 0xacc00540158006 0x560018005002a) (w 0x21e45d280b110ed 0xacc151887f110a 0xc04a80050016 0x6d418b8542802f)))))) (q (q (q (q (q (w 0x6e04a86470c9e 0x2aa00bc0170029 0x328424b817d05fe 0x26d450b898514ce) (w 0x2b6c37186e50dce 0xc0058bd31a9a 0x191c0098b5f000a 0x232446788c3118a)) (q (w 0x5c43a87cf0012 0x4c5af8009002a 0x2c6bf8aec802b 0x5e00280030ef6) (w 0x203c5af8009103e 0x4c40383451026 0x492009c0150f7e 0x254c09e833f03de))) (q (q (w 0x5600280030566 0x5bc0018095001d 0x3434c870b000a 0x2a007c01316be) (w 0x24530800f002a 0x140b78003012a 0x243c37086990d7a 0x360098b5f001a)) (q (w 0x26ac19f837d0001 0xc3bd800b002e 0xd4409800502de 0x2d7c006880b000a) (w 0x63a000c0130012 0x2284457810d02a2 0x202c3e588711146 0x360e98c248013)))) (q (q (q (w 0x1f4c3ea87c10fa2 0x1fc001809314fa 0x3e1e784f500aa 0x21dc43c800d1109) (w 0xc007882510f6 0x1fc002846902de 0x361e784f500aa 0x26dc409820315b5)) (q (w 0xacc00687bf100e 0x7e403f84f50012 0xa0402a83cf0016 0x4234816f0006) (w 0x1422000c045000a 0x12442a9802f0e1e 0x237446780950376 0x2615988f510a2))) (q (q (w 0xdac072819d16b1 0x3600281e5000a 0x14068835f0001 0x4227839a801f) (w 0x72c4614013800a 0x239406c82b30036 0x144200ac4b511d2 0x35145eb889f005e)) (q (w 0x7e400085050396 0x22bc28e800d0006 0x233a00bc8a31142 0x2615980090036) (w 0x764c580110351 0x6c3f780071191 0x2c1598009003a 0x1400085050396))))) (q (q (q (w 0x34346800303f2 0x238c1f288e4800f 0x287400388e90262 0x1e00680170006) (w 0x1d5c464883500e5 0xf1c0b380111316 0xdf466240118566 0x20dc09b83e50f5e)) (q (w 0x5f40a188c11192 0xacc00480110036 0x4c0058db10056 0x1400085050396) (w 0x34346800303f2 0x1441e8014800b 0x7e43468017000e 0x1600680010006))) (q (q (w 0x16645a781cb10e9 0x444088850a3a 0x3443f887710e2 0x1600288790006) (w 0x1dec0e58019101d 0xc000881b103e 0x3400288131016 0x45001e)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h79 h97 h107 h109 h115 h124 h128
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2561499 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3961 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u115 Z952 115),(R u34 Z1810 34),(R u124 Z2995 124)⟩,⟨⟨Z302,(R Z4046 u120 120),Z302,Z302⟩,Z1129,(R (R Z2008 u111 111) u119 119),Z3395⟩,⟨⟨Z498,(R (R Z4164 u120 120) u126 126),Z498,Z498⟩,(R u82 Z1316 82),(R u124 (R u107 Z2257 107) 124),Z3661⟩,⟨Z722,Z1502,Z2700,Z3868⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3981,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),Z1854,(R u63 Z3126 63)⟩,⟨⟨Z336,(R (R Z4069 u96 96) u109 109),Z336,Z336⟩,(R (R Z1177 u95 95) u119 119),Z2034,Z3489⟩,⟨Z573,Z1357,Z2339,Z3738⟩,⟨Z784,(R u63 Z1560 63),Z2767,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z172,Z4002,Z172,Z172⟩,Z1046,Z1905,(R Z3200 u64 64)⟩,⟨⟨Z401,(R Z4104 u109 109),Z401,Z401⟩,Z1211,Z2117,Z3543⟩,⟨Z619,Z1395,(R Z2458 u64 64),Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1632 u64 64),Z2869,Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4025 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z3321⟩,⟨⟨(R u65 Z441 65),(R Z4134 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1268,Z2166,Z3614⟩,⟨(R (R Z667 u79 79) u109 109),Z1469,(R u98 (R u82 Z2586 82) 98),Z3831⟩,⟨(R u82 Z906 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2935,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3965 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u115 Z962 115),(R u34 Z1815 34),(R u128 (R u124 Z3108 124) 128)⟩,⟨⟨Z309,Z4051,Z309,Z309⟩,Z1135,Z2013,Z3417⟩,⟨Z513,(R u82 Z1325 82),Z2284,Z3683⟩,⟨Z746,Z1509,Z2724,Z3877⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1007 82),Z1872,(R u63 Z3136 63)⟩,⟨⟨(R Z348 u79 79),(R Z4074 u96 96),(R Z348 u79 79),(R Z348 u79 79)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2061 u112 112) u120 120),Z3496⟩,⟨Z587,Z1364,Z2345,Z3758⟩,⟨Z789,(R u63 Z1568 63),Z2789,Z3902⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4009 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1053,(R u34 Z1916 34),(R u63 Z3238 63)⟩,⟨⟨Z405,Z4109,Z405,Z405⟩,Z1235,(R u34 Z2131 34),Z3572⟩,⟨Z628,Z1411,Z2488,Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1669 1) 34),(R Z2881 u64 64),Z3924⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4030 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1088 18),Z1958,Z3328⟩,⟨⟨(R u65 Z449 65),(R (R Z4140 u112 112) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1277,(R u107 Z2211 107),Z3619⟩,⟨Z694,Z1478,(R u115 Z2630 115),Z3839⟩,⟨(R u82 Z912 82),(R u107 Z1777 107),Z2948,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3971 u79 79) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),(R u98 Z1829 98),(R u124 Z3112 124)⟩,⟨⟨Z317,Z4057,Z317,Z317⟩,Z1151,Z2019,Z3458⟩,⟨Z529,Z1341,Z2299,Z3691⟩,⟨Z750,Z1515,(R (R Z2748 u119 119) u125 125),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3989,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1012 82),Z1881,(R u63 Z3140 63)⟩,⟨⟨Z353,Z4079,Z353,Z353⟩,Z1190,Z2070,Z3519⟩,⟨Z595,Z1375,(R u63 Z2385 63),Z3762⟩,⟨Z793,(R u63 Z1573 63),(R u63 Z2808 63),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4015 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1063,(R u34 Z1924 34),(R u63 Z3243 63)⟩,⟨⟨(R u1 Z421 1),(R (R Z4124 u109 109) u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1248,(R u98 Z2148 98),Z3589⟩,⟨Z633,(R u124 Z1429 124),(R Z2539 u97 97),Z3813⟩,⟨(R u18 Z886 18),(R u34 Z1719 34),Z2914,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z4035 u96 96),Z247,Z247⟩,(R u82 Z1103 82),Z1971,Z3339⟩,⟨⟨Z462,Z4147,Z462,Z462⟩,Z1286,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3635⟩,⟨Z707,(R Z1494 u95 95),(R (R u115 Z2644 115) u123 123),Z3850⟩,⟨Z922,(R u115 (R u107 Z1789 107) 115),(R (R Z2961 u123 123) u125 125),(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3976 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z981 18),(R u98 Z1839 98),(R u128 (R u124 Z3116 124) 128)⟩,⟨⟨Z329,Z4062,Z329,Z329⟩,Z1158,Z2026,Z3464⟩,⟨(R u107 Z554 107),Z1350,Z2330,Z3725⟩,⟨Z780,Z1534,Z2755,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3997 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1027,(R (R Z1899 u97 97) u109 109),Z3195⟩,⟨⟨Z384,Z4093,Z384,Z384⟩,Z1198,(R u107 Z2094 107),Z3536⟩,⟨Z614,(R Z1391 u123 123),(R u63 Z2398 63),Z3767⟩,⟨Z797,(R Z1628 u64 64),(R u63 Z2821 63),Z3915⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4019 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1070,(R u98 Z1938 98),(R (R u63 Z3247 63) u64 64)⟩,⟨⟨Z429,(R (R Z4129 u109 109) u120 120),Z429,Z429⟩,Z1262,(R u98 Z2157 98),Z3596⟩,⟨Z650,(R Z1441 u96 96),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1735 98),Z2928,(R Z3936 u120 120)⟩⟩,⟨⟨⟨Z282,(R Z4041 u112 112),Z282,Z282⟩,(R u82 Z1115 82),Z1983,Z3352⟩,⟨⟨Z489,(R Z4158 u120 120),Z489,Z489⟩,(R u18 Z1299 18),Z2241,Z3642⟩,⟨Z718,(R Z1498 u125 125),Z2666,Z3856⟩,⟨Z948,Z1799,Z2972,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3962 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u115 Z953 115),(R u34 Z1811 34),(R Z3016 u126 126)⟩,⟨⟨Z305,Z4047,Z305,Z305⟩,Z1130,(R (R Z2009 u111 111) u119 119),Z3397⟩,⟨⟨(R Z509 u66 66),(R Z4166 u126 126),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1319 82),(R u107 Z2258 107),Z3663⟩,⟨Z723,Z1503,Z2710,Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),Z1866,(R u63 Z3127 63)⟩,⟨⟨Z342,(R (R Z4070 u96 96) u112 112),Z342,Z342⟩,(R Z1178 u119 119),Z2041,Z3491⟩,⟨Z574,Z1361,Z2341,Z3739⟩,⟨Z785,(R u63 Z1562 63),Z2768,Z3898⟩⟩,⟨⟨⟨Z176,Z4003,Z176,Z176⟩,Z1048,(R u34 Z1906 34),(R Z3201 u64 64)⟩,⟨⟨Z402,(R Z4105 u112 112),Z402,Z402⟩,Z1214,(R u34 Z2119 34),Z3546⟩,⟨Z620,Z1399,(R Z2459 u64 64),Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u1 Z1663 1) 34),Z2872,Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4026,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1081 18),(R u98 Z1949 98),Z3323⟩,⟨⟨(R u65 Z443 65),(R Z4136 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1271,(R u107 Z2198 107),Z3615⟩,⟨(R (R Z668 u79 79) u109 109),Z1470,(R u98 (R u82 Z2587 82) 98),Z3832⟩,⟨(R u82 Z907 82),Z1746,Z2938,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3966 u79 79) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u115 Z963 115),Z1824,(R u128 (R u124 Z3109 124) 128)⟩,⟨⟨Z310,Z4053,Z310,Z310⟩,Z1139,Z2014,Z3439⟩,⟨Z517,(R u82 Z1331 82),Z2285,Z3684⟩,⟨Z747,Z1510,Z2726,Z3878⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),Z1874,(R u63 Z3137 63)⟩,⟨⟨(R Z350 u79 79),(R (R Z4075 u96 96) u120 120),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1182,(R (R Z2062 u112 112) u120 120),Z3498⟩,⟨Z590,Z1367,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3759⟩,⟨Z790,(R u63 Z1569 63),(R (R Z2800 u120 120) u126 126),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4010 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1057,(R u34 Z1917 34),(R u63 Z3240 63)⟩,⟨⟨Z406,(R Z4110 u120 120),Z406,Z406⟩,Z1236,(R u34 Z2132 34),Z3575⟩,⟨Z630,(R Z1418 u60 60),(R Z2511 u51 51),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1714 34),(R Z2883 u64 64),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4031,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1089 18),Z1961,Z3333⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3620⟩,⟨Z695,Z1479,(R u115 Z2636 115),Z3840⟩,⟨(R u82 Z914 82),(R u115 Z1778 115),Z2958,(R Z3946 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3972 u79 79) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),(R u98 Z1836 98),(R u124 Z3113 124)⟩,⟨⟨Z318,Z4058,Z318,Z318⟩,Z1153,Z2020,Z3460⟩,⟨(R u107 Z542 107),Z1343,Z2300,Z3697⟩,⟨Z777,Z1516,(R (R Z2750 u119 119) u125 125),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1021,Z1882,Z3182⟩,⟨⟨Z361,(R Z4083 u109 109),Z361,Z361⟩,Z1191,Z2083,Z3521⟩,⟨Z596,Z1381,(R u63 Z2390 63),Z3763⟩,⟨Z794,Z1617,(R u63 Z2814 63),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4016 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1064,(R u98 Z1932 98),(R u63 Z3244 63)⟩,⟨⟨(R u1 Z423 1),(R Z4125 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1254,(R u98 Z2151 98),Z3591⟩,⟨Z634,(R u124 Z1430 124),Z2541,Z3816⟩,⟨(R u18 Z887 18),(R u34 Z1720 34),Z2915,(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4036,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u82 Z1107 82),Z1974,Z3341⟩,⟨⟨(R Z484 u2 2),Z4148,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3637⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3852⟩,⟨Z934,(R u107 Z1790 107),(R (R Z2964 u123 123) u125 125),(R Z3952 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z3977 u79 79) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z983 18),(R u98 Z1841 98),(R u124 Z3117 124)⟩,⟨⟨Z330,(R Z4064 u126 126),Z330,Z330⟩,Z1161,Z2028,Z3465⟩,⟨(R u107 Z558 107),Z1351,Z2331,Z3726⟩,⟨Z781,(R (R Z1548 u96 96) u126 126),Z2756,Z3886⟩⟩,⟨⟨⟨Z139,(R Z3998 u109 109),Z139,Z139⟩,Z1032,(R (R Z1900 u97 97) u109 109),Z3197⟩,⟨⟨Z392,(R Z4095 u120 120),Z392,Z392⟩,Z1200,Z2100,Z3538⟩,⟨Z616,(R (R Z1392 u95 95) u123 123),(R u63 Z2402 63),Z3773⟩,⟨Z814,(R Z1629 u64 64),(R u63 Z2826 63),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4020,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1072,(R u98 Z1942 98),Z3317⟩,⟨⟨(R u65 Z434 65),(R Z4130 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1264,(R u98 Z2160 98),Z3603⟩,⟨Z652,Z1447,(R u34 (R u18 Z2561 18) 34),Z3828⟩,⟨(R u82 Z901 82),(R u98 Z1736 98),Z2932,Z3937⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u82 Z1119 82),Z1984,Z3359⟩,⟨⟨Z491,Z4159,Z491,Z491⟩,(R u18 Z1302 18),(R (R Z2247 u43 43) u60 60),Z3644⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),(R (R Z2671 u51 51) u60 60),Z3857⟩,⟨Z949,(R u34 Z1801 34),(R Z2989 u60 60),(R Z3957 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3963 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z960,(R u34 Z1813 34),(R u63 Z3031 63)⟩,⟨⟨Z307,(R Z4049 u126 126),Z307,Z307⟩,Z1132,(R (R Z2010 u111 111) u119 119),Z3399⟩,⟨(R Z510 u66 66),(R u82 Z1322 82),(R u124 (R u107 Z2259 107) 124),Z3680⟩,⟨Z726,Z1504,Z2721,Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z999 82),Z1867,(R u63 Z3128 63)⟩,⟨⟨Z345,(R Z4071 u96 96),Z345,Z345⟩,(R (R Z1179 u95 95) u119 119),Z2044,Z3493⟩,⟨Z575,Z1362,Z2342,Z3741⟩,⟨Z786,(R u63 Z1563 63),Z2776,Z3900⟩⟩,⟨⟨⟨Z184,Z4007,Z184,Z184⟩,Z1051,(R u34 Z1910 34),(R Z3203 u64 64)⟩,⟨⟨Z403,Z4106,Z403,Z403⟩,(R (R Z1230 u96 96) u120 120),(R u34 Z2125 34),Z3553⟩,⟨Z621,Z1400,(R Z2460 u64 64),Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u1 Z1666 1) 34),Z2875,Z3922⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4027,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1083 18),(R u98 Z1950 98),Z3325⟩,⟨⟨(R u65 Z446 65),(R (R Z4137 u112 112) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1273,(R u107 Z2200 107),Z3617⟩,⟨(R (R Z670 u79 79) u109 109),Z1471,(R u115 Z2623 115),Z3835⟩,⟨(R u82 Z909 82),Z1753,Z2946,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3967 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z964,(R u98 Z1826 98),(R u128 (R u124 Z3110 124) 128)⟩,⟨⟨Z314,(R Z4055 u109 109),Z314,Z314⟩,Z1141,Z2016,Z3445⟩,⟨Z518,(R u82 Z1332 82),Z2294,Z3686⟩,⟨Z748,Z1513,Z2745,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3987 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1009 82),Z1875,(R u63 Z3138 63)⟩,⟨⟨(R Z351 u79 79),(R Z4076 u96 96),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1184,(R (R Z2063 u112 112) u120 120),Z3500⟩,⟨Z592,Z1369,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3760⟩,⟨Z791,(R u63 Z1571 63),(R (R Z2801 u120 120) u126 126),Z3904⟩⟩,⟨⟨⟨Z194,Z4011,Z194,Z194⟩,Z1058,(R u34 Z1918 34),(R u63 Z3241 63)⟩,⟨⟨(R u1 Z417 1),Z4111,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1239,(R u34 Z2134 34),Z3579⟩,⟨Z631,(R u124 Z1424 124),(R Z2512 u51 51),Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1715 34),(R Z2884 u64 64),Z3926⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4033 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1094 18),Z1962,Z3335⟩,⟨⟨(R u65 Z452 65),(R Z4145 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3632⟩,⟨Z701,Z1481,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3848⟩,⟨(R u82 (R Z916 u66 66) 82),Z1779,(R (R Z2959 u123 123) u125 125),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3973 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z973 18),(R u98 Z1837 98),(R u128 (R u124 Z3114 124) 128)⟩,⟨⟨Z320,Z4060,Z320,Z320⟩,Z1154,Z2021,Z3462⟩,⟨(R u107 Z547 107),Z1345,Z2302,Z3703⟩,⟨Z778,Z1525,(R (R Z2752 u119 119) u125 125),Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z1888,Z3185⟩,⟨⟨Z377,(R Z4085 u112 112),Z377,Z377⟩,Z1192,(R Z2088 u43 43),Z3524⟩,⟨Z612,(R (R Z1389 u95 95) u123 123),(R u63 Z2392 63),Z3764⟩,⟨Z795,Z1618,(R u63 Z2815 63),Z3913⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4017,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1065,(R u98 Z1936 98),(R u63 Z3245 63)⟩,⟨⟨(R u1 Z424 1),(R Z4126 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,(R u98 Z2152 98),Z3593⟩,⟨Z639,(R u124 Z1436 124),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨(R u18 Z890 18),(R u34 Z1723 34),Z2920,Z3932⟩⟩,⟨⟨⟨Z275,Z4038,Z275,Z275⟩,(R u82 Z1109 82),Z1979,Z3343⟩,⟨⟨Z486,(R Z4151 u126 126),Z486,Z486⟩,(R u18 Z1290 18),Z2223,Z3639⟩,⟨Z716,(R (R Z1496 u95 95) u125 125),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3854⟩,⟨(R Z940 u51 51),(R u115 Z1791 115),Z2965,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3978 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),Z1850,(R u124 (R Z3121 u123 123) 124)⟩,⟨⟨Z332,(R Z4065 u96 96),Z332,Z332⟩,Z1167,Z2029,Z3467⟩,⟨(R Z559 u79 79),Z1355,Z2332,Z3733⟩,⟨Z782,(R (R Z1552 u96 96) u126 126),Z2761,Z3895⟩⟩,⟨⟨⟨Z150,(R Z3999 u112 112),Z150,Z150⟩,Z1038,(R (R Z1903 u97 97) u109 109),(R Z3198 u64 64)⟩,⟨⟨Z398,Z4097,Z398,Z398⟩,Z1202,(R u107 Z2106 107),Z3540⟩,⟨Z617,(R (R Z1393 u95 95) u123 123),Z2446,Z3774⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R Z1630 u64 64),Z2862,Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4022,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1074,(R u98 Z1943 98),Z3318⟩,⟨⟨(R u65 Z437 65),(R (R Z4132 u109 109) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,(R u98 Z2161 98),Z3604⟩,⟨(R Z665 u79 79),Z1453,(R u98 (R u82 Z2577 82) 98),Z3829⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z2933,(R Z3939 u126 126)⟩⟩,⟨⟨⟨Z288,Z4043,Z288,Z288⟩,(R u82 Z1120 82),(R (R Z2005 u111 111) u119 119),Z3372⟩,⟨⟨Z492,(R Z4161 u126 126),Z492,Z492⟩,(R u18 Z1303 18),(R u124 (R u107 Z2252 107) 124),Z3651⟩,⟨Z720,Z1500,(R u124 (R u115 Z2681 115) 124),Z3861⟩,⟨(R u115 Z950 115),(R u34 Z1802 34),(R Z2991 u60 60),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3964 u79 79),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u115 Z961 115),(R u34 Z1814 34),(R (R (R Z3042 u43 43) u51 51) u60 60)⟩,⟨⟨Z308,(R Z4050 u96 96),Z308,Z308⟩,Z1133,Z2011,Z3405⟩,⟨Z512,(R u82 Z1323 82),Z2283,Z3682⟩,⟨Z735,Z1507,Z2722,Z3875⟩⟩,⟨⟨⟨Z113,Z3984,Z113,Z113⟩,(R u82 Z1000 82),Z1868,(R u63 Z3135 63)⟩,⟨⟨(R Z347 u79 79),(R Z4072 u96 96),(R Z347 u79 79),(R Z347 u79 79)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2058 u112 112) u120 120),Z3495⟩,⟨Z585,Z1363,Z2343,Z3756⟩,⟨Z787,(R u63 Z1566 63),Z2778,Z3901⟩⟩,⟨⟨⟨Z185,Z4008,Z185,Z185⟩,Z1052,(R u34 Z1911 34),(R u63 Z3237 63)⟩,⟨⟨Z404,Z4107,Z404,Z404⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2128 34),Z3560⟩,⟨Z622,Z1406,(R Z2461 u64 64),Z3801⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1668 1) 34),(R Z2880 u64 64),Z3923⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4029,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1087 18),Z1955,Z3327⟩,⟨⟨(R u65 Z447 65),(R Z4138 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1274,(R u107 Z2205 107),Z3618⟩,⟨Z671,Z1473,(R u115 Z2624 115),Z3837⟩,⟨(R u82 Z910 82),(R (R Z1770 u43 43) u51 51),Z2947,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3969 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R u98 Z1827 98),(R u124 Z3111 124)⟩,⟨⟨Z315,(R Z4056 u112 112),Z315,Z315⟩,Z1145,Z2017,Z3452⟩,⟨Z524,Z1337,Z2297,Z3688⟩,⟨Z749,Z1514,(R (R Z2747 u119 119) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3988 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1011 82),Z1877,(R u63 Z3139 63)⟩,⟨⟨(R Z352 u79 79),(R (R Z4078 u96 96) u126 126),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1187,Z2064,Z3517⟩,⟨Z593,Z1370,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3761⟩,⟨Z792,(R u63 Z1572 63),(R (R Z2805 u120 120) u126 126),Z3906⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4012,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1059,(R u34 Z1922 34),(R u63 Z3242 63)⟩,⟨⟨(R u1 Z420 1),(R Z4113 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1247,(R u98 Z2145 98),Z3585⟩,⟨Z632,Z1428,(R u115 Z2525 115),Z3809⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1716 34),Z2912,Z3928⟩⟩,⟨⟨⟨Z244,Z4034,Z244,Z244⟩,(R u18 Z1095 18),Z1968,Z3337⟩,⟨⟨Z455,(R Z4146 u120 120),Z455,Z455⟩,Z1285,(R (R u107 Z2220 107) u123 123),Z3633⟩,⟨Z704,Z1490,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3849⟩,⟨Z917,(R u115 (R u107 Z1780 107) 115),(R (R Z2960 u123 123) u125 125),Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3974 u79 79),Z88,Z88⟩,(R u18 Z974 18),(R u98 Z1838 98),(R u128 (R u124 Z3115 124) 128)⟩,⟨⟨Z323,(R Z4061 u120 120),Z323,Z323⟩,Z1155,Z2025,Z3463⟩,⟨(R u107 Z548 107),Z1349,Z2329,Z3706⟩,⟨Z779,Z1532,Z2753,Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1025,Z1894,Z3194⟩,⟨⟨Z378,Z4088,Z378,Z378⟩,Z1197,(R u107 Z2093 107),Z3525⟩,⟨Z613,(R (R Z1390 u95 95) u123 123),(R u63 Z2396 63),Z3765⟩,⟨Z796,Z1620,(R u63 Z2820 63),(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4018,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1069,(R u98 Z1937 98),(R u63 Z3246 63)⟩,⟨⟨(R u1 Z426 1),(R Z4128 u109 109),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1260,(R u98 Z2154 98),Z3595⟩,⟨Z643,(R u124 Z1440 124),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨(R u18 Z891 18),(R u34 (R Z1729 u2 2) 34),Z2922,Z3935⟩⟩,⟨⟨⟨Z276,(R Z4040 u109 109),Z276,Z276⟩,(R u82 Z1113 82),Z1982,Z3351⟩,⟨⟨Z488,(R Z4152 u126 126),Z488,Z488⟩,(R u18 Z1293 18),Z2236,Z3641⟩,⟨Z717,(R (R Z1497 u95 95) u125 125),Z2647,Z3855⟩,⟨(R Z941 u51 51),(R u115 (R u107 Z1792 107) 115),Z2971,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z3980 u79 79) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z986 18),Z1852,(R u63 Z3125 63)⟩,⟨⟨Z333,(R Z4067 u96 96),Z333,Z333⟩,(R Z1176 u95 95),Z2031,Z3488⟩,⟨Z565,Z1356,Z2333,Z3735⟩,⟨Z783,(R u63 Z1557 63),Z2762,Z3896⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4000 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1044,(R (R Z1904 u97 97) u109 109),(R Z3199 u64 64)⟩,⟨⟨Z400,(R Z4101 u126 126),Z400,Z400⟩,Z1205,(R (R Z2115 u97 97) u109 109),Z3542⟩,⟨Z618,Z1394,(R Z2456 u64 64),Z3793⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R Z1631 u64 64),Z2863,(R Z3919 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4024 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1076,(R u98 Z1944 98),Z3319⟩,⟨⟨(R u65 Z440 65),(R Z4133 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,(R u98 Z2163 98),Z3613⟩,⟨(R (R Z666 u79 79) u109 109),Z1455,(R u98 (R u82 Z2583 82) 98),Z3830⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),Z2934,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z300,Z4045,Z300,Z300⟩,(R u82 Z1121 82),(R Z2006 u111 111),Z3385⟩,⟨⟨Z497,(R Z4162 u120 120),Z497,Z497⟩,(R u18 Z1306 18),(R u107 Z2253 107),Z3654⟩,⟨Z721,Z1501,(R u124 (R u115 Z2682 115) 124),Z3866⟩,⟨Z951,(R u34 Z1803 34),(R u124 Z2994 124),(R Z3960 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
