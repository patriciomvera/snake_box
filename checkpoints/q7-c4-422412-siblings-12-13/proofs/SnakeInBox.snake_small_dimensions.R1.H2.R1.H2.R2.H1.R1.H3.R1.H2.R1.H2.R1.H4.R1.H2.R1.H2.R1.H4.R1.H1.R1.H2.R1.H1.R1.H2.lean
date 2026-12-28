import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2577719 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 31339772796951) (lf 57731273482279) (lf 3522833)) (node (lf 6789122479188201341064) (lf 9224227824150620029082) (lf 7584211047) (lf 3490135)) (node (lf 368681) (lf 9445602264933595480224) (lf 136355885498548) (lf 3441023)) (node (lf 7449485355) (lf 6510288921) (lf 139104664527037) (lf 119859653066816))) (node (node (lf 5033517067) (lf 9076653869361651925142) (lf 1908841) (lf 3440943)) (node (lf 1286173) (lf 68723570810909) (lf 111225898279995991999184944) (lf 3342691)) (node (lf 15436415143) (lf 5436448843) (lf 16712130743) (lf 136349106503696)) (node (lf 62126769446957) (lf 14765744282) (lf 909375) (lf 123159932829786))) (node (node (lf 114910844559503) (lf 66524279021593) (lf 136355080093864) (lf 3359035)) (node (lf 10403111055) (lf 9298010295745849426076) (lf 1990771) (lf 3375473)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 136905641238745) (lf 102265050841116)) (node (lf 63225878470707) (lf 123709890977949) (lf 8658067569) (lf 136354877866086))) (node (node (lf 12080840853) (lf 9150418326558640242840) (lf 1941613) (lf 3195205)) (node (lf 10805813401) (lf 35738222010401) (lf 137455330025650) (lf 3408249)) (node (lf 7315234859) (lf 7852433491) (lf 16846250203) (lf 126456051843126)) (node (lf 7852171315) (lf 106390194929471083827036192) (lf 17248952545) (lf 7852171315)))) (node (node (node (lf 4764852231) (lf 93696104730989123407855654) (lf 61029808136231) (lf 3178789)) (node (lf 1269787) (lf 35738222026805) (lf 909415) (lf 3440987)) (node (lf 1482921) (lf 178126521466952) (lf 8121147507) (lf 83572547584016)) (node (lf 11142328850567661961254) (lf 136904298930329) (lf 9445872513900345131196) (lf 131954281152576))) (node (node (lf 1171471) (lf 35737953558581) (lf 66527500755017) (lf 3162419)) (node (lf 103914386186389) (lf 106115557187757) (lf 132507192074417) (lf 3457383)) (node (lf 3825606697) (lf 7315628109) (lf 1117028513516142774) (lf 102264782405656)) (node (lf 132504104607917) (lf 53332555817045) (lf 2105591) (lf 133055537627226))) (node (node (lf 6493974569610265067656) (lf 136901614297269) (lf 59930565173291) (lf 3506491)) (node (lf 104464343285902) (lf 532543) (lf 64329148424243) (lf 3482023)) (node (lf 58827831877675) (lf 16175079633) (lf 9445854497302812360920) (lf 123155772080156)) (node (lf 11289920813158069854226) (lf 138553297944732) (lf 8658034785) (lf 136355146301546))) (node (node (lf 1677910023) (lf 11584834534455804051498) (lf 68727060930605) (lf 3342661)) (node (lf 10805780625) (lf 96718788228421268288241696) (lf 66528306159701) (lf 3506553)) (node (lf 7315234829) (lf 5973368855) (lf 2072701) (lf 138550679928886)) (node (lf 12416622771) (lf 123709890896033) (lf 3162371) (lf 12416622771)))) (node (node (node (lf 10201727113) (lf 101717107957927) (lf 108203214782563297027211302) (lf 3309861)) (node (lf 50031738724379) (lf 33539064504349) (lf 16040943847) (lf 3408225)) (node (lf 3691323431) (lf 7047028807) (lf 7986896999) (lf 105562780467216)) (node (lf 1450033) (lf 1794139) (lf 1056887) (lf 1785946))) (node (node (lf 26939175854089) (lf 66524816023607) (lf 13282160193960348811304) (lf 3408183)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 132507057660081) (lf 3359083)) (node (lf 12416524455) (lf 1704078) (lf 66527500640313) (lf 123155503644696)) (node (lf 132504104607889) (lf 51133398229021) (lf 2056431) (lf 128657893703776))) (node (node (lf 1812127763) (lf 136901614297257) (lf 13355938164155175485482) (lf 3375425)) (node (lf 53328528777241) (lf 12953575611) (lf 13651122103080490516530) (lf 3391859)) (node (lf 10994736881380184383498) (lf 131956429430928) (lf 9445854496202495295672) (lf 133051376877596)) (node (lf 133603213615283) (lf 778331) (lf 8657838145) (lf 138554572243056))) (node (node (lf 12282175639) (lf 103916399648939) (lf 139104396091627) (lf 3342663)) (node (lf 15100813457) (lf 106115557171361) (lf 68727597867061) (lf 3391869)) (node (lf 15906218155) (lf 5570617367) (lf 14020102025498824900700) (lf 123157785346106)) (node (lf 12685090997) (lf 1153045214430625952) (lf 3326211) (lf 12685090997)))) (node (node (node (lf 2885804043) (lf 100617327796375) (lf 130857454854310) (lf 3162411)) (node (lf 14698127515) (lf 68723570860061) (lf 62129722695761) (lf 3514795)) (node (lf 6912532487) (lf 58829979623499) (lf 7986798647) (lf 126453501706256)) (node (lf 7583703081) (lf 12765570287955624935450) (lf 974959) (lf 1966192))) (node (node (lf 44533509529617) (lf 66524816023605) (lf 132506789404841) (lf 3522871)) (node (lf 10805797015) (lf 139101174472885) (lf 8892402629997261095088) (lf 3244397)) (node (lf 11879653513) (lf 1712209) (lf 113643749955258445145505848) (lf 133051108442136)) (node (lf 63225610018867) (lf 68725987057741) (lf 1958079) (lf 138553498501216))) (node (node (lf 5570256915) (lf 106115288604825) (lf 130857723322538) (lf 3506497)) (node (lf 35736342700049) (lf 1564859) (lf 137455464251635) (lf 3309941)) (node (lf 15704998059) (lf 7718264915) (lf 16980598971) (lf 105565330604086)) (node (lf 133053390684339) (lf 106390194929471084095537232) (lf 17249050817) (lf 133053390684339))) (node (node (lf 84628054252200188107210772) (lf 102816351084699) (lf 138554371817644) (lf 3359063)) (node (lf 123705863938193) (lf 141300197695649) (lf 139104933028083) (lf 3539325)) (node (lf 12684992653) (lf 1777753) (lf 139105067245789) (lf 133053390143546)) (node (lf 16443220149) (lf 194621209362531) (lf 3482023) (lf 16443220149))))) (node (node (node (node (lf 4764803079) (lf 65424767508531) (lf 61029942616103) (lf 3490073)) (node (lf 7969822190145161576596) (lf 9224227824150619963546) (lf 925807) (lf 3539287)) (node (lf 434221) (lf 9445602264933327044768) (lf 138554908754100) (lf 3473791)) (node (lf 4228210727) (lf 8120901657) (lf 139104664395965) (lf 123158187999296))) (node (node (lf 10470162573) (lf 9076653869361651826838) (lf 66528037642343) (lf 3457327)) (node (lf 51131384569883) (lf 68723570745373) (lf 111225898279995991998988336) (lf 3359079)) (node (lf 15436529831) (lf 7315497035) (lf 16577880295) (lf 138548129792016)) (node (lf 62126769446953) (lf 137453719216282) (lf 778303) (lf 126458467762266))) (node (node (lf 114909770817677) (lf 94298575369917379513745432) (lf 136355549880488) (lf 3391803)) (node (lf 87971266216078) (lf 1564735) (lf 65428794531923) (lf 3408241)) (node (lf 1400875) (lf 53331750363153) (lf 136905641238713) (lf 105563585773596)) (node (lf 63225610002451) (lf 139103053766813) (lf 8658067553) (lf 138553901154406))) (node (node (lf 12080873621) (lf 1531963) (lf 68727060930667) (lf 3227973)) (node (lf 10805813393) (lf 35738221944865) (lf 137455464243378) (lf 3424633)) (node (lf 4094042157) (lf 7852466261) (lf 16846250171) (lf 128655075131446)) (node (lf 4094107701) (lf 106390194929469984315408416) (lf 17248952513) (lf 4094107701)))) (node (node (node (lf 4764917767) (lf 93696104730989123407855638) (lf 108203214782563847118798918) (lf 3195173)) (node (lf 32437539397651) (lf 35738222026797) (lf 16175194347) (lf 3490139)) (node (lf 1482925) (lf 6912794631) (lf 8121147495) (lf 85771570872336)) (node (lf 11142328850567661961230) (lf 16644833497) (lf 9445872513900345000124) (lf 133053792796736))) (node (node (lf 1140973579) (lf 66524279136309) (lf 66527500754985) (lf 3277107)) (node (lf 103914386186381) (lf 106115557187741) (lf 141303419347177) (lf 3211625)) (node (lf 7046832169) (lf 7315496973) (lf 2039929) (lf 105563317338136)) (node (lf 106114751733905) (lf 53332555817037) (lf 2105583) (lf 136354072559706))) (node (node (lf 7674638256168252850316) (lf 106115288719529) (lf 13355938164705535475786) (lf 3522875)) (node (lf 104463940632718) (lf 4228341815) (lf 65428660052019) (lf 3506545)) (node (lf 3959775243) (lf 15101206673) (lf 9445854497302812360888) (lf 126454307012636)) (node (lf 11289920815357093109778) (lf 138553499295900) (lf 8658034753) (lf 138554169589866))) (node (node (lf 3691192343) (lf 11584834534455804051482) (lf 13429734148749316948012) (lf 3162439)) (node (lf 12953329817) (lf 96718788228421268288176160) (lf 66528306159669) (lf 3187075)) (node (lf 11879686315) (lf 6376071239) (lf 68727329366109) (lf 105565599039546)) (node (lf 12685058227) (lf 123709622460577) (lf 3187075) (lf 12685058227)))) (node (node (node (lf 11275468937) (lf 101717107957911) (lf 131407277777063) (lf 3326245)) (node (lf 50031738707987) (lf 68723570860085) (lf 1958123) (lf 3440993)) (node (lf 6912548903) (lf 5973352521) (lf 974963) (lf 1179664)) (node (lf 4362477613) (lf 50033349713947) (lf 1056879) (lf 1835104))) (node (node (lf 26940249612303) (lf 66524279136297) (lf 13282196222757367775272) (lf 3424567)) (node (lf 8117288054694580748428) (lf 139100906021037) (lf 132506789224625) (lf 3391851)) (node (lf 11342766217) (lf 15973613710) (lf 113643749955258445950943320) (lf 126454038577176)) (node (lf 1080961228892078224) (lf 68725718605853) (lf 2056383) (lf 131956428636256))) (node (node (lf 3422740499) (lf 136901614297241) (lf 131407546245291) (lf 3408193)) (node (lf 35736342732817) (lf 12953575607) (lf 13651122102529593851954) (lf 3424627)) (node (lf 129205167038635) (lf 6107603027) (lf 16980599027) (lf 136349911810076)) (node (lf 133603213631667) (lf 1843297) (lf 17249050873) (lf 136355683172466))) (node (node (lf 12215058583) (lf 103916399648923) (lf 139104127639725) (lf 3162443)) (node (lf 15101075617) (lf 106115557105825) (lf 13724918087124272185396) (lf 3416479)) (node (lf 12685025453) (lf 12618104422856315781190) (lf 14020102025498824900668) (lf 126456320278586)) (node (lf 12416622741) (lf 1153045214162190496) (lf 3350935) (lf 12416622741)))) (node (node (node (lf 5033287691) (lf 135801968418967) (lf 135255501365414) (lf 3309867)) (node (lf 120409073885339) (lf 68723839311925) (lf 62129722695729) (lf 3539297)) (node (lf 10847144912192706764806) (lf 58829979607051) (lf 974903) (lf 128652524994576)) (node (lf 4362477585) (lf 12765570287405265141786) (lf 974943) (lf 1982578))) (node (node (lf 82209907429036952849072136) (lf 66524279119897) (lf 136904835915945) (lf 3277113)) (node (lf 10805797007) (lf 106115557073053) (lf 9445818464107209818288) (lf 3309933)) (node (lf 15637815465) (lf 62128917192781) (lf 136905775554745) (lf 136349643374616)) (node (lf 63225878454323) (lf 53332555702301) (lf 1153058960071049406) (lf 128658296356966))) (node (node (lf 5570453523) (lf 136902151184553) (lf 1126030764565946538) (lf 3522881)) (node (lf 53328528744465) (lf 1564855) (lf 1126035163149394098) (lf 3342709)) (node (lf 1417261) (lf 6107586579) (lf 16846315755) (lf 1490998)) (node (lf 133053390700723) (lf 106389051217826615441096736) (lf 17249018097) (lf 133053390700723))) (node (node (lf 84628054252200188107210760) (lf 138001260109979) (lf 138554573168812) (lf 3408215)) (node (lf 123708011454621) (lf 7121298999747529801888) (lf 136905641320629) (lf 3359103)) (node (lf 15906349229) (lf 6510288981) (lf 139105067245757) (lf 136351925076026)) (node (lf 1499191) (lf 194621209395299) (lf 3514795) (lf 1499191))))) (node (node (node (node (lf 1543626759) (lf 65424767508519) (lf 57731273252903) (lf 3490077)) (node (lf 7969822190145161576584) (lf 9224227823600260169882) (lf 7449960551) (lf 3359067)) (node (lf 160532187676712) (lf 9445602263833815416992) (lf 138555110105268) (lf 3506559)) (node (lf 2886000655) (lf 66526963769429) (lf 139104127525053) (lf 126456722931776))) (node (node (lf 11543904397) (lf 9076653868811560468630) (lf 62129454243913) (lf 3506479)) (node (lf 85837127663781805736280076) (lf 95509714816837451367415836) (lf 111225898279995991730552880) (lf 3408231)) (node (lf 3825541159) (lf 6241787981) (lf 16577880247) (lf 85772107743256)) (node (lf 62126769446929) (lf 16779010202) (lf 14093888997944969642046) (lf 128657491050586))) (node (node (lf 114909770817673) (lf 94300641405253634983526424) (lf 1925227) (lf 3440955)) (node (lf 104464343318678) (lf 4362592315) (lf 65428794531891) (lf 3441009)) (node (lf 3959791659) (lf 62127843385361) (lf 136905641107641) (lf 1277980)) (node (lf 63225878437907) (lf 139103322218653) (lf 8658067521) (lf 131957099724906))) (node (node (lf 1237015) (lf 33539064487979) (lf 62129722712109) (lf 3260741)) (node (lf 12953329821) (lf 35737953509409) (lf 2007157) (lf 3449251)) (node (lf 7315267629) (lf 7852499029) (lf 16846119099) (lf 131953610063926)) (node (lf 7852204085) (lf 123709890961617) (lf 17248821441) (lf 7852204085)))) (node (node (node (lf 22541666230281) (lf 93696104730989123407757334) (lf 108203214782563847118798886) (lf 3227941)) (node (lf 32437539397643) (lf 35738222026781) (lf 16175194343) (lf 3318163)) (node (lf 12081004712) (lf 1468229558448218118) (lf 991351) (lf 100065222246416)) (node (lf 11142328850567661928462) (lf 15034163352) (lf 9445872513899808129212) (lf 136352327729216))) (node (node (lf 1140973575) (lf 35737953558569) (lf 66528037642313) (lf 3309875)) (node (lf 121508719730843) (lf 139101174472891) (lf 132507057856721) (lf 3309929)) (node (lf 7046897705) (lf 16040730767) (lf 66528306077753) (lf 1245208)) (node (lf 132504104607913) (lf 68725987057755) (lf 2105535) (lf 138553095848026))) (node (node (lf 7674638256168252833928) (lf 106115288719513) (lf 13355938164705535475754) (lf 3277117)) (node (lf 1318945) (lf 516155) (lf 13651122103080490647634) (lf 3539313)) (node (lf 7181131819) (lf 16174948497) (lf 9445854497302812229816) (lf 128653330300956)) (node (lf 102816619602099) (lf 6510338139) (lf 8657969249) (lf 133057014022256))) (node (node (lf 3691175955) (lf 11584834534455803985946) (lf 13429788191944845393964) (lf 3211591)) (node (lf 15100813465) (lf 96718788228421268019740704) (lf 68727329415253) (lf 3219847)) (node (lf 12684992683) (lf 5973270551) (lf 68727329235005) (lf 1523770)) (node (lf 12148170901) (lf 1153045214430691536) (lf 3285391) (lf 12148170901)))) (node (node (node (lf 11275534473) (lf 135802102669491) (lf 135255904026855) (lf 3162407)) (node (lf 50031738707979) (lf 33539064438813) (lf 1958119) (lf 3473761)) (node (lf 3691307015) (lf 7047094345) (lf 7986896951) (lf 119856431841296)) (node (lf 7583703085) (lf 12765570287955625001034) (lf 1056863) (lf 1884262))) (node (node (lf 44532435656719) (lf 66524279136281) (lf 13282196226605859799080) (lf 3473719)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 9445818464107210014928) (lf 3457387)) (node (lf 15637749927) (lf 15973613710) (lf 113643749955258445950943288) (lf 128653061865496)) (node (lf 1466419) (lf 68725987057749) (lf 2023663) (lf 133055940280416))) (node (node (lf 5570224147) (lf 106115288703129) (lf 137454927315179) (lf 3440961)) (node (lf 53328528777233) (lf 1581247) (lf 135806129692851) (lf 3506547)) (node (lf 12483657899) (lf 63228026200147) (lf 16980599019) (lf 138548935098396)) (node (lf 102266796671155) (lf 53332555800657) (lf 17249050865) (lf 138554706460786))) (node (node (lf 1253401) (lf 138001394393267) (lf 139104396091565) (lf 3342667)) (node (lf 106113677893785) (lf 141300197728417) (lf 13724936101522781667380) (lf 3441021)) (node (lf 11879686285) (lf 12618104422856315781142) (lf 14020102025498824769596) (lf 128655343566906)) (node (lf 16443187381) (lf 63229100089443) (lf 3416479) (lf 16443187381)))) (node (node (node (lf 2885902347) (lf 7010591510958326464662) (lf 1108016365787996326) (lf 3359023)) (node (lf 14698373275) (lf 68723839311917) (lf 70926084153393) (lf 3162467)) (node (lf 127005875314855) (lf 1486237360156401674) (lf 16712130803) (lf 131951059927056)) (node (lf 7583834161) (lf 138003542139035) (lf 974911) (lf 2031736))) (node (node (lf 97316511015053) (lf 66524816023593) (lf 136905372803241) (lf 3309881)) (node (lf 10805764239) (lf 139101174472877) (lf 9445818464106941382832) (lf 3342701)) (node (lf 15637881001) (lf 53331750395921) (lf 136905775456473) (lf 138548666662936)) (node (lf 63225475784723) (lf 68725987057693) (lf 2105473) (lf 131956831289446))) (node (node (lf 29139004497941) (lf 136902151184537) (lf 137454793089194) (lf 3547567)) (node (lf 53330676293657) (lf 1581121) (lf 1126035163149394098) (lf 3252619)) (node (lf 4094009387) (lf 7718199315) (lf 16846315739) (lf 119858981978166)) (node (lf 3825639475) (lf 106390194929471084095537184) (lf 17249018081) (lf 3825639475))) (node (node (lf 119307280507029) (lf 7010609527555859234970) (lf 1957999) (lf 3424599)) (node (lf 123708011454617) (lf 9445602264933595545776) (lf 139104664576181) (lf 3383707)) (node (lf 8707709976289488486540) (lf 6510288969) (lf 139105067180253) (lf 138550948364346)) (node (lf 34638441930803) (lf 1892455) (lf 3547567) (lf 34638441930803))))) (node (node (node (node (lf 2617368583) (lf 65424633258023) (lf 61029808365639) (lf 3522845)) (node (lf 7969822190145161560200) (lf 1548349) (lf 909419) (lf 3391835)) (node (lf 1417385) (lf 630857) (lf 2023543) (lf 3539327)) (node (lf 7449436175) (lf 66526963769369) (lf 9445872513900345131228) (lf 128655746220096))) (node (node (lf 11544002701) (lf 1515577) (lf 62129454243881) (lf 3522863)) (node (lf 121506840682651) (lf 106115557187765) (lf 132507192107185) (lf 3424615)) (node (lf 7046766631) (lf 7315529805) (lf 16577781943) (lf 100065759117336)) (node (lf 106114751766673) (lf 1810525) (lf 2105595) (lf 131956025983066))) (node (node (lf 114910844559497) (lf 106115288719541) (lf 59930565173323) (lf 3473723)) (node (lf 104464343318670) (lf 4362592311) (lf 64329148555315) (lf 3457393)) (node (lf 7181017131) (lf 62128917192721) (lf 136904835801273) (lf 119857237147676)) (node (lf 11289668611578937106450) (lf 123160135155868) (lf 8658034801) (lf 133056611369066))) (node (node (lf 1677910035) (lf 32439015923739) (lf 68727060930637) (lf 3293509)) (node (lf 15100813469) (lf 96718788228421268288241712) (lf 68727597867123) (lf 3473785)) (node (lf 7315365933) (lf 6376071251) (lf 9298289549712696230074) (lf 136351656640566)) (node (lf 7852236853) (lf 123709890961569) (lf 9482761497348356702400) (lf 7852236853)))) (node (node (node (lf 40133852274697) (lf 93696104730988573316399126) (lf 108203214782563847118569510) (lf 3260709)) (node (lf 50029725442059) (lf 68723839311931) (lf 1974511) (lf 3375457)) (node (lf 1368103) (lf 5436416071) (lf 8121147447) (lf 102264245534736)) (node (lf 11142328850567259275278) (lf 16644776088) (lf 9445872510601273245884) (lf 138551351017536))) (node (node (lf 1187983) (lf 35737953558553) (lf 66528037642281) (lf 3359031)) (node (lf 121506840682637) (lf 103916399665309) (lf 141303419347121) (lf 3342697)) (node (lf 11879653543) (lf 1949904) (lf 70926621024313) (lf 119856968712216)) (node (lf 132503030800529) (lf 53332555816989) (lf 2056439) (lf 126458870415456))) (node (node (lf 5570207763) (lf 136902151184567) (lf 13355938164705535279146) (lf 3350935)) (node (lf 35736342732825) (lf 516151) (lf 13651122103080490647602) (lf 3359091)) (node (lf 7181000715) (lf 132506252353681) (lf 9445854497302006923448) (lf 131951865233436)) (node (lf 133602945179827) (lf 794719) (lf 8657969217) (lf 136355548954736))) (node (node (lf 3691175943) (lf 11584834533905444192282) (lf 13429788193594314162220) (lf 3293511)) (node (lf 12953329809) (lf 106115557171377) (lf 68727597867093) (lf 3375485)) (node (lf 11611234445) (lf 6376022087) (lf 68726792364093) (lf 119859250413626)) (node (lf 16443154611) (lf 1153045214430691488) (lf 3293443) (lf 16443154611)))) (node (node (node (lf 1812062219) (lf 101717107859607) (lf 1108016365787996326) (lf 3326247)) (node (lf 12550643867) (lf 68723570860077) (lf 1974385) (lf 3490145)) (node (lf 6912663591) (lf 7047159881) (lf 974951) (lf 123154966773776)) (node (lf 4362477609) (lf 12765570287955625000986) (lf 1056831) (lf 1917034))) (node (node (lf 44533509398543) (lf 35737953542169) (lf 136905372803303) (lf 3506487)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 9445818464107210014896) (lf 3178861)) (node (lf 12416589993) (lf 1949838) (lf 113643749955258445950812216) (lf 131951596797976)) (node (lf 32439284441139) (lf 53332555767837) (lf 2023615) (lf 136354475212896))) (node (node (lf 3422773267) (lf 136902151184565) (lf 1126030764565946538) (lf 3473729)) (node (lf 53330676293661) (lf 12819325111) (lf 138005152948403) (lf 3277173)) (node (lf 15704883371) (lf 63227623530515) (lf 16980599003) (lf 102266795671606)) (node (lf 133053122248883) (lf 53332555735073) (lf 17249050849) (lf 138555109113976))) (node (node (lf 48932092846103) (lf 138001394393243) (lf 131957302050988) (lf 3293523)) (node (lf 106113677893777) (lf 106115288670369) (lf 13724936103172250435636) (lf 3506557)) (node (lf 15906250925) (lf 12618104422856315682838) (lf 14020102025498287898684) (lf 131953878499386)) (node (lf 12685058197) (lf 194620672491619) (lf 3449251) (lf 12685058197)))) (node (node (node (lf 5033385995) (lf 9076653869361651925158) (lf 135255904018598) (lf 3408175)) (node (lf 119859250954395) (lf 68723839311901) (lf 111225898279995991999184976) (lf 3309923)) (node (lf 12215189671) (lf 1486246156249423882) (lf 16712130791) (lf 133050571571216)) (node (lf 7583703057) (lf 16779018459) (lf 909407) (lf 2064508))) (node (node (lf 97316511015049) (lf 66524816023577) (lf 131957033582760) (lf 3326265)) (node (lf 12819112079) (lf 139101174472861) (lf 9445818463007429755056) (lf 3285391)) (node (lf 15637749897) (lf 62127843418129) (lf 136905775456441) (lf 100066027552796)) (node (lf 32439284424723) (lf 139103322218715) (lf 8658067577) (lf 133056342933606))) (node (node (lf 99516339658901) (lf 7084382990303170461848) (lf 137454927306922) (lf 3178821)) (node (lf 53330676293649) (lf 35738222010417) (lf 135256306770098) (lf 3375481)) (node (lf 3020251149) (lf 12470512453668838203410) (lf 16846315707) (lf 123157516910646)) (node (lf 4094074931) (lf 106390194929471084095471648) (lf 17249018049) (lf 4094074931))) (node (node (lf 119307817394313) (lf 9224227824150620029098) (lf 7584211051) (lf 3473751)) (node (lf 123708011454609) (lf 9445602264933595545760) (lf 139104933028021) (lf 3408255)) (node (lf 3288686631) (lf 8120967257) (lf 139105067180221) (lf 1572928)) (node (lf 31339772796967) (lf 57731273482311) (lf 3383707) (lf 31339772796967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c423ecc19f0e2d 0x12943edc19f033a 0x122424187bc8fbb 0x1f8637e86a28fbf) (w 0x1a9c3f1c6e50c41 0x1ebc21187b68fcb 0x1fa61c387328fcf 0x1cda3f5c6fd0ca1)) (q (w 0x1fb63e787b3070e 0x1eba32dc5fd0cb5 0x1b8a3f4c7c10fd2 0x195632a87ef8dca) (w 0x1b1637186e50d89 0x18723f8c1a505d9 0x1b9434947f38dfa 0xf843fbc6e30feb))) (q (q (w 0x108c28585328ff3 0x17fc37d85a48ff7 0x1ffe37e86de8ffb 0x1a3c400c6fd0df5) (w 0x20161f088038b4a 0x1fec20587e10dbd 0x201e28584810846 0x1c62404c6fd0c81)) (q (w 0x1aa2405c7bd068e 0x203620886a98bf2 0x1872400c8010dbd 0x1ffc317461d8fd6) (w 0x203e09a84428fff 0x1bec408c6fd0d81 0x183436e86b89027 0x45c0c4460d88da)))) (q (q (q (w 0x205e3f986c0902b 0x67417648198312 0x1e9c1d7874e9037 0x207e38285a4903b) (w 0x208623f84850f79 0x208e28685170f81 0x2096286851b0ecd 0x209e285850f0ec1)) (q (w 0x209c3b385190f81 0x1f7621187dc904f 0x1292414c14d0315 0x1b0417683e10a62) (w 0x18a2298c6510d1e 0x72430486298dd6 0x8c410441c9820a 0x20b614782e69057))) (q (q (w 0x15ca417c1f50a09 0x20c62df84f10526 0x20ce0cc842f0941 0x1282351c8110d45) (w 0x118c21185390d8a 0x1b1628584850b7e 0x1622408c1e903a9 0x194241ac16d02e2)) (q (w 0x3cc06448379012 0x20ee23884b49073 0x137241ec3490969 0x11c422a44dd89f2) (w 0x210612a810c907f 0x210e37886f30d21 0x312422c34907e5 0x17fc377484785aa))))) (q (q (q (q (w 0x212e16282ea9093 0x1964426c6990d2d 0xc0a428c3df109f 0x17dc3194853835a) (w 0x1bc4379865290ab 0x1a1637e868490af 0x17ec32448598d1e 0x2176379864290b7)) (q (w 0x1bba42dc85b0d15 0x5cc160485f8d0a 0x218e2f9866890c3 0x1692432c6130612) (w 0x5dc18047018e02 0x21a615e858d10cf 0x188a420c2591081 0xf3c3c9486b8bf2))) (q (q (w 0x21be3f986ee90db 0x14da317c6fd0c5d 0x18bc32848718caa 0x1b9433e4873841a) (w 0x19e637e867890eb 0x14343eb48778dbe 0x188c364870290f3 0x21ee0c686238b4a)) (q (w 0x21f612680710101 0x1a3a313c5fd0c4d 0x1bcc378487f8cf2 0x220e09a810c9103) (w 0x1d7c3c182310f6d 0x221e28687b6910b 0x17ee2fd869707bd 0x183c0e585ed0c55)))) (q (q (q (w 0x17b632f83088397 0x17ce08285f30c25 0x16ea309c5250b75 0x13e42a648898bae) (w 0x153c27d88829117 0x3ac43e48838a9a 0x223e42782ea911b 0x1e2a448c09d0f21)) (q (w 0x183408248938a26 0x225642183e28c1b 0x225e2ec85570b75 0x19ec44cc6f30d0d) (w 0x17dc353840e9137 0x170c2df87b6913b 0x171c2e687b6913f 0x1d7c2e487669143))) (q (q (w 0x2296354867e9147 0xc02319c7e30c65 0x229e15e87e38352 0x3140fb80a900c5) (w 0x3f417f807110fa 0x2a612685e505a6 0x1d5243ec3590f45 0x1bea454c28f051a)) (q (w 0x1bee2d282eb0fd6 0x1fae3b9828d0e95 0x156c3c083590f15 0x108c20748ab8ac2) (w 0x1a8e35184a4881f 0x1f02456c3f50f61 0x12da457c7af0b92 0x12043e244418882)))))) (q (q (q (q (q (w 0x135c0ec48b1890a 0x1a6438248b383de 0x1ecc2e487ce8e0b 0x73413f48a19142) (w 0x1b1a45ac2d3054e 0x121c3e246c78bf2 0x121c3d848b78906 0x1ee41d987a09173)) (q (w 0x1bf435848bb8e92 0xa640a6826c8d63 0x41c0858260917b 0x23060cd82ec917f) (w 0x1b3a369c6e50da5 0x118425b46fd8dfa 0x231623c84b69187 0x215c17448c7827a))) (q (q (w 0x1d7408b87a29193 0x233637e86c09197 0x1b44467c6f30c61 0x1b3e42486ce91a3) (w 0xe7c1d280990795 0x7c416043cb8b5e 0x234e36f85389093 0x1b8c2ba85f70de9)) (q (w 0x1b8e19c83348bef 0x23560f481f10501 0x9aa46bc8810dc1 0x18cc1044837906e) (w 0x18cc0c748d9831e 0x237637585e891b7 0x237e08280010c12 0x1c3a0a7c147029e)))) (q (q (q (w 0xe1c29b48e1805e 0x239637986d091c7 0x63a468c8d10415 0x1bcc35248e7829a) (w 0x187417546d18da2 0x6d410e461d8316 0x17a400048e9821e 0x5ac17e45e98bd6)) (q (w 0x16a40ac81570552 0x217435245eb8b6e 0x1b0e44086c291d7 0x1342476c4e50ae5) (w 0x1ffc29c48ef89ce 0x1bcc30f47ff841a 0x8c439d48f18c86 0xb0417e48f3845e))) (q (q (w 0x42447bc1ad11eb 0x5343bd48f9820e 0x17f62fe864a91f7 0x1042325c23511c5) (w 0x202437748e3822e 0x8d4075873091fb 0x22163db81fb110a 0x162a47fc23105d9)) (q (w 0x161a480c4e5050e 0x8c43ce490388e2 0x140441a49058efe 0x241e2d785a90216) (w 0x55a484c1ef0b15 0x13942c54907920e 0x1b2435a490b874e 0x24360e0826a8d93))))) (q (q (q (q (w 0x18c4359c6f30d65 0x244612582fc921f 0x9a2258c4b108ed 0x205c0c549138bfa) (w 0x24560878418902f 0x197c339c6eb0ce5 0x1cc218ec309063a 0xd241f6491780d6)) (q (w 0x246e21084189233 0x1fc248ac4211229 0x162a3f8c5a30b2a 0x66c38e491d855a) (w 0x247a490c19d123f 0x118c2bb491f8fb6 0x249623184a29247 0x1a1a353c6e50d4d))) (q (q (w 0x5343b54687919e 0x153c0fa85028dcb 0x100422648cf8a92 0x187c35a84a10312) (w 0x17fc2fa85f90d82 0x9b432086430c8e 0x167c2ca829908c6 0x14da2fac14d0b46)) (q (w 0x6d414245f98706 0x1e141fa87868bff 0x190e0f4825e8c83 0x15242a6813d087d) (w 0x249e09d854e8d6b 0x17d2494c4010941 0x3041d245f5833e 0x24ae19783310b62)))) (q (q (q (w 0x1e542fac5f50f2d 0xcdc3cf84950926 0x3041df876d0e8a 0xe7c044809d0132) (w 0x1e641a58713074a 0x128a496c92b0692 0x118c0cf814d102e 0x1e7c3cb876d0052)) (q (w 0x155c2b08565066e 0x1c4c3cc892d0b62 0x24ac19c834b0692 0x24ae2d1859f0b2a) (w 0x124c3ca85f50f31 0x15da2fac495091e 0x534231818b10de 0x21be2d1859f0b2a))) (q (q (w 0x115422f817108f5 0x67c4378797125b 0x17d419783490f32 0xe9c1df879f0532) (w 0x21ac0c545f5873e 0x1e64136819f0c8e 0x1e5c1a48299029a 0x155c2b0832f0f3e)) (q (w 0x1db43a285f50b62 0x22404e80990e26 0x20e40628029005e 0xb542d1859f1256) (w 0xbc19845f581e6 0x5ec433486f8696 0xd24197486788f6 0x1152498c48f125f))))))) (q (q (q (q (q (q (w 0x45c3ca49338ac6 0x24de1e88790926b 0x24e611081310241 0x7c4180493b844a) (w 0x237432f493d8606 0x237a32fc3090002 0x103246ec1b7037e 0x165421181170d46)) (q (w 0x982351c59f0b36 0x24fe18082ff026e 0x152a4a0c1d30449 0x48410f49438842) (w 0x16c41548282928b 0x219408249478b72 0xc0c0b982fe90cb 0x252e2dc85ab1293))) (q (q (w 0x247a2fac5f5126d 0x24ac49b491f891e 0x223e44783dc9257 0x1b2a4a6c34707c1) (w 0x20dc42546cb8d32 0x222e28e888a906f 0x253e2a4813d0a99 0x192a0e5c1cb0209)) (q (w 0x74c271464b8a1e 0x14da4a9c55f12a3 0x139c400c5a51002 0x200c1ee49558a12) (w 0x255e44c86fe9007 0x170c1d685a5072a 0x90403d4959879a 0x1a1c105400d801a)))) (q (q (q (w 0xb2c1ac81c1072e 0x172c43882e88d0f 0x256e04e828090e3 0x257621084e50a65) (w 0x257e2f181ad096d 0x152a4b0c0f505fd 0x5dc23c49638a3e 0x14e24b2c4bd096a)) (q (w 0x1fe621183870ff2 0x157c4b3c2d70b75 0x25ae00a804c92d3 0x21661cb885907b9) (w 0xc7c2f8864f0ce9 0x1b2c34b46758002 0x10941a0849e8d2f 0x1b2e04c80c6884b))) (q (q (w 0x19f633e87f507b9 0x4823fac38707b9 0xafc17f496d825e 0x1694382868092df) (w 0x25c637f85a48e0b 0x200a4b9c3bd1005 0x1bcc37f4975875a 0x15c4378c5a50de2)) (q (w 0x19a633483088de7 0x246237fc6ef0ae5 0x215c2bb49198bc2 0x25e616885ba92ef) (w 0x16ea4bdc2d10505 0x1a64340497d8bc6 0x25fe2fe87068d03 0x18e24c0c5a504de))))) (q (q (q (q (w 0x82c38386398cba 0x1ac11a89838b4a 0x261e19c849e930b 0x9aa4c4c0dd1005) (w 0x89c181498b8532 0x263e07e82fe931b 0x87a409c8130b49 0x198c18449918496)) (q (w 0x1054407841e8cc7 0x264e0838120901f 0x10fa4a0c2d71281 0x13942ba4995826a) (w 0x199e3338308932f 0x136427181ef0a09 0xc2443186169333 0x1a2e34c868a8c2f))) (q (q (w 0xd42431c97f0b49 0x218c135497f805e 0x16944ab839690c7 0x25c155828092af) (w 0x26760b681549337 0x12d24cfc5d50b19 0x8fc43849a1886e 0x268e11782ec90e3)) (q (w 0x20e24d2c24f0a99 0x14944a9483985aa 0x2506292894092a7 0x192a3fdc5c70ff5) (w 0xb7448f464b8b92 0x25a62928968923f 0x20ca4cdc2d11335 0xb1441648338b8e)))) (q (q (q (w 0x201e2e38806905b 0x21a2415c2c71055 0x147444148698bb2 0x25362e6894c9107) (w 0x223a3eec4810fb9 0xf344ba488f8ba2 0x21661e6885892eb 0x1fe2343c5130d0d)) (q (w 0x146c4c247f98b92 0x14c62e58530930b 0x22f7c5ef0001 0x182408240018be2) (w 0x182630581048be3 0x412305c60f0209 0x198418441058c22 0xc2633283088c1f))) (q (q (w 0x1692308c7070b49 0x1a6430145a58e06 0x181634c86048c07 0x181a300c65d0c01) (w 0x1bac34e46078cba 0x1986375866a8cbb 0x186230ac6eb0c29 0x1bb430446198dd6)) (q (w 0x183e376860e8c13 0x182a331c6dd0cc5 0x1afc184460b8d7e 0x1996346866e8613) (w 0x17ba335c68d0ced 0x1a3433345ef8d1a 0x18fe327863e8ccf 0x20ca000c64f0001)))))) (q (q (q (q (q (w 0x1714416464f8906 0x19de287882a8cdf 0x1f72346c2cd1179 0x170c4ba46998b8e) (w 0x1a1e1e886868d3b 0x262a35fc50b0ff1 0xa3417446dd8122 0x1bb646b87fa8dd7)) (q (w 0x1c0e214842b10c9 0x128a383c7fd0ca1 0x17bc31647dd9026 0x14dc43b83748c5b) (w 0x20ae36485a48ff3 0x20b62c5817b08ed 0xc02419c29d0be5 0x435048778576))) (q (q (w 0x3e607c83f0917b 0xbb246bc6c30ae5 0x195429c49758e0e 0x524432465585da) (w 0x262e156858c8293 0x87a3eec4630fb9 0x2241d149a7825e 0x26ae1a483f09353)) (q (w 0xe5a4d6c65b05d1 0x1ac3fc485f90be 0x26be11382fe8ff3 0x15d24c6c1911319) (w 0x26c614c809110be 0xe5426684470ae1 0x13241cb44479102 0xdd24d9c5750dba)))) (q (q (q (w 0x8d43fc49b580d6 0x17de2fb85368ff3 0x12344dbc5270b75 0x26ee33386ba9373) (w 0x1aac218446b88d6 0x22f41fb44318c12 0x26f620384cc917b 0xfc24dfc029066d)) (q (w 0xb4c4dc49c18672 0x26c61d989b09387 0x2716234846710c9 0xc0c17f81730365) (w 0x6a41548300938f 0x272e25983029393 0x130c36e88fd0ae9 0x161a261c3b30996))) (q (q (w 0x2444d944cb905a 0x7e4280482d8766 0x273603080b69367 0xc0c0b981390365) (w 0x273e054824d05fe 0x26ce2c389b30b19 0x1af24e8c509103d 0x37417449d38be6)) (q (w 0x275e231857093ab 0x11524ecc1b10601 0x79427a49db8922 0xd7a27ac5330a72) (w 0x1561b9837700aa 0xfda1afc5b90445 0x122c41d49dd8d3e 0x17cc357483b8baa))))) (q (q (q (q (w 0x15d442183dc93bf 0x278e27389d693c3 0x55a4bcc5d912f1 0xa0a4f2c2850566) (w 0x16ea4f3c2d1055a 0x7ac0eb49e98baa 0xbb24f5c2850506 0x1c1c42549ed8ca2)) (q (w 0x5ac0ab49ef851e 0x24cc0a9847a93e3 0x54c14149f388be 0x127a4fac2d10552) (w 0x74c10f446788ce 0x21a4fbc52505ae 0x2404174406380c6 0x64446140879002))) (q (q (w 0x27ee0d8830293f3 0xbf22fdc5fb103d 0x15da4fec24f0bbe 0xef414c83df1086) (w 0x27fe01480c69087 0x89411181e903b1 0x28061bc854c844b 0x147c501c4910b75)) (q (w 0x281e24585ba940b 0x9741814a098bb6 0x283614782e89417 0x152a507c28f1095) (w 0x9262e984ff0492 0x284623982b30b19 0x174c27f82b10b15 0x284e0eb827e8563)))) (q (q (q (w 0x285638086d30999 0x140a50bc1f90a05 0x259a50cc43f0212 0xce425e4a1b8ac6) (w 0x23264648574943b 0x162250fc17b0b15 0xaa417e4a2188ea 0x74c4a24a2385a2)) (q (w 0xa644164a2585ae 0xbc07180c6905b 0x28a6272854a944f 0xc32515c02f018d) (w 0x433a8671060e 0xe5c005801f00a2 0x61ba8373072a 0xc7a183c17102a9))) (q (q (w 0x48218fc5ed0ce6 0x1622338c43d086e 0xe044da467388e6 0xd1c06a83de8ceb) (w 0x28b634b84a2936b 0xdd41b9800b0619 0x61ac8000945f 0xf72518c4e70ae9)) (q (w 0x183c33647f78fee 0x6840d185f28c1f 0x19b6264820a8343 0x1282519c1dd0391) (w 0x152c17e84210322 0x28de12782fe946b 0x28e633386d909e5 0xe6640f868b0731)))))))) (q (q (q (q (q (q (q (w 0x15c40f383631471 0x7ac0ea43638aee 0x28f607283009477 0x1a3c33c86850001) (w 0x24ca000c51307ba 0x199c36c4a3f88c2 0x290634086d48db3 0x1292521c12f023d)) (q (w 0x29161a3894d0d2e 0xdca523c35906e9 0x1584496437386b2 0x29260da821e925b) (w 0x1a1e03580910d0d 0x1052525c5fd04d9 0x96c2a74a4d886e 0x29460bb8588949f))) (q (q (w 0x16ea529c5030a95 0x253252ac4930ab6 0x2782516c347145a 0x3544f04a57877a) (w 0x1c40644a59877a 0xd5c0fe81c694b7 0x18a41fb84cd099e 0x27142f985f10d42)) (q (w 0x18a629185ba83fb 0x17da52ec55b0922 0x17de2ce859709ce 0x271252fc02f0191) (w 0x7f2530c4f109de 0xa8414c842f085a 0x14dc29987fb0546 0x139c2ba89e30ae2)))) (q (q (q (w 0x1a3c37e859d0b2e 0x1a4c3f786911102 0x4e401f89c683fb 0xe5a09cc0850192) (w 0x14842a742a18122 0x17c430c815094c7 0x299611f87668c33 0x21461d68851141d)) (q (w 0x2712533c2990aed 0x2492534c42d085e 0x25dc507492588fe 0x283e02b81c892ef) (w 0x29ae11c829b05d1 0x29b60c981970be1 0xba2537c32708dd 0x41211bc289046e))) (q (q (w 0x1ff2538c193032e 0x2741d24a738a22 0xa0c0f5828494eb 0x29e61d7885894ef) (w 0x268253dc1eb0b15 0x175448149a18bb6 0x39c06349038aaa 0x1b6427a4a7d812e)) (q (w 0x96612c830289eb 0x16a415b825505fd 0x69c43b46d98b6e 0x29fe2da832e90ef) (w 0x1952540c2b705fd 0x25aa32ac19d0846 0x1632026c04d027e 0x2a0e0b9813f82ee))))) (q (q (q (q (w 0x136a542c5a90b5e 0xc0a543c1d109f6 0x5e40124a8981de 0x291a059c0b3016a) (w 0x24434640b58a26 0x1a3447e8922948f 0x2254491468d8532 0x286435a4895868e)) (q (w 0x233424f48cf919e 0x1b4636884cc919b 0x129247ec1ef03ad 0x53440b4a198d82) (w 0x21cc1764817924a 0x2a2e2b085ba90e7 0x138c26c81ef03a9 0x2a360ae88de83ab))) (q (q (w 0x47a439c22f10e5 0x2a3e20a841f026a 0x1ec2548c5e30979 0x29543d84a93829a) (w 0x1fc606c87f0952b 0xe8a549ca930ee1 0x23c41344a978786 0x117c183845491e3)) (q (w 0x4c40ec8220860f 0x89611281210212 0x175454cc5550b75 0x46408988de9537) (w 0x249434b83e2953b 0x2a7e1e3858a87c7 0x1c3a550c3f50999 0x7042684aa3833e)))) (q (q (q (w 0x116e230845a954b 0x62410781430bfd 0x124c2b185ba8bff 0x139446b84a0954f) (w 0x235e2a7854d0842 0x1342545c4931515 0x67c3514aa991ca 0x2aae31381888d47)) (q (w 0x82254cc4931531 0x6744d14aad8382 0x2abe0d48a229347 0xc1a352c6b30d49) (w 0xa643a74ab18916 0x285e2c18a169567 0x27a255ac8f1031d 0x159414149e98aae))) (q (q (w 0x66c14782ea956f 0x155c04c8a969573 0x27964f282809577 0x624134810f1491) (w 0x25f2524c6270bfa 0x45c3d7497d891e 0x41c09788f4957b 0x23d610f81210212)) (q (w 0xbc55fc34d0665 0x2a462108a909583 0xb2c0db829304d1 0x16540358872836f) (w 0xa4e06c859b0b46 0x1132439c13b138d 0x166c5504ac387ea 0x2b1623185729543)))))) (q (q (q (q (q (w 0x16ea563c3f5099d 0x1362564c52105b6 0x2b3628e8acb89f2 0x31255ecabd0ebd) (w 0x147426c4acf812e 0x244e489861095a3 0x17644c54ad3851e 0x1594142498b8ab2)) (q (w 0xb2c3b64ad5813a 0x213436a42cb8eb6 0x2b661bf885895af 0x1d6a56dc35910b1) (w 0x157c0eb4add859e 0x162256fc28304fa 0x20bc26d4ae18a02 0x1fde3fb8536905f))) (q (q (w 0x9fa571c2cd0ed5 0x16d410a845702f6 0x9fa572c1530ac6 0x15545704ae783e2) (w 0x2b62570c2b308e6 0x284a56cc59706b2 0x20d40ab4ae98566 0x2b9a575c5ab0b62)) (q (w 0xebc3aa4ae783d2 0x3b40644aed875a 0x165c0cf8a2c95df 0x29e2578c5a30b42) (w 0xe1c3924af38b2e 0xe1c3974af58ea6 0xb245714af78f56 0x36c1a386be95c7)))) (q (q (q (w 0x1dc41d7874095f3 0x2bf623884b695f7 0x2bfe2f986a107f1 0x2ada580c3ad10b1) (w 0x118c5784ab7813a 0x23540eb82809607 0x2c1e167875c960b 0x1eb2584c2cf0ebd)) (q (w 0x2bb65768747077a 0x139c27587030f85 0x2c3627387c69617 0x2c3e39184e70e3d) (w 0x168c2ce85970fed 0xf261e483ee9623 0x1622589c2cf0ec9 0x19f405a4b1589f2))) (q (q (w 0x2c5e1fa87608cfb 0x1c3258cc5650749 0xa9c17f4b1b859e 0xc042d38280963b) (w 0x22ee57688ba963f 0x2c862ef825b0605 0xfba591c4770b11 0x28b2592c3a706f2)) (q (w 0x1ff2593c38701b6 0x26542a54b298a16 0x1292595c503132b 0x108c2504b2d8906) (w 0x2cc6244819d165f 0x2cce16882ad05f9 0x2cd621b848d096d 0x298a59bc25b1665))))) (q (q (q (q (w 0x11c42c44b3984a2 0x1444368840a9677 0x62c00b826c8817 0x53424387f31012) (w 0x2cf60a6844c8da3 0x16ea3fcc3830ff1 0x123c25e4b3f892a 0x2d0e1278a229683)) (q (w 0x227c3dc85c90fad 0x13762a984dc913f 0x16925a2c0f307e5 0xe62406c3f5101a) (w 0x25ea1ccc2cd0122 0xe0c3944b478552 0xe0c3ce4b498ef6 0x93c5314b4b8e5a))) (q (q (w 0xdfc1c18730969b 0x1cec1c087b6969f 0x92c1814b51969e 0x1ec41c0873496a7) (w 0x2d5e0ec821e96ab 0x16bc5ab8275043d 0x29042694b598b66 0x138a520c359016a)) (q (w 0x10f44624b5b8a3a 0x179412e898e96bb 0x2c562a98b1496bf 0x2d861bc854f16a1) (w 0x1fec2408b290dbd 0xbec2d683049653 0xc16243882885f7 0x16b62d685b31505)))) (q (q (q (w 0x21b2258c1770961 0x24ac43645f58bea 0x24ae2ad89da9053 0x27d2124c5210491) (w 0x156415849db8ac6 0x27d616c8a7c8563 0x1b624d0c48d1341 0xb6455b46d981ea)) (q (w 0x2a0e2ef8b4c94fb 0x137255bc5d91665 0x174c58a44dd8a3a 0x25e62ac8978962b) (w 0x270a4e4c5e31391 0x177c50549c38bc6 0x28462aa8a109417 0x2a6a492c5c11249))) (q (q (w 0x157c5434a9b8916 0x2b362a98acc950f 0x248a518c5bf1461 0xf4405a49238b82) (w 0x269629089a4816b 0x109257ec48b15f9 0x146c33a44258902 0x28962928a248ceb)) (q (w 0x29aa1b9c51306e5 0xb1411b4a6b8b7e 0x2c7e1688b1e846f 0x2cc2570c10b15c1) (w 0x17444ea4b318b8e 0x1a362e0868c93ab 0x27ca55cc2c91571 0xb1c4d149f38ac6))))))) (q (q (q (q (q (q (w 0x1fe628d87f89347 0x2ca2599c10716b9 0x16fc4aa4b298b8e 0x130e2c884c292ab) (w 0x2142464c5c51191 0x17345164851879a 0x24b6249892c945b 0x187252cc5c314b1)) (q (w 0xb144f7461d8592 0xb161628ad293df 0xf8a44ac5cd1129 0x121440643e38b82) (w 0x2b4e2e48b26901b 0x1952585c4e91615 0x17444c446558592 0x205e24388169313))) (q (q (w 0x235a47ac2d511e9 0xb3452448d78b82 0x61e680009493 0x2a1a4e4c2d11391) (w 0x15644f34a878a3a 0x26962ef89a493cf 0x109257ec5d515f9 0xf3c33a44258b9a)) (q (w 0xdce1e883728ceb 0x2cf2572c5b715c9 0x171c4f14b27890e 0x2ae62e28ab893c7) (w 0x2cca4d1c5cf1345 0xa642614b338bb6 0x210e2e188428987 0x27ba428c5d110a1)))) (q (q (q (w 0x171416249ef8b8a 0x2036288880c858b 0x205a32ac5cf0ca9 0xa3437d48178b82) (w 0x2d3628987fc967b 0x7840e3801f0c59 0xe5c1ca805100d2 0xd6405a84d3099a)) (q (w 0xe562d1859d07ea 0x1dca282c50509b5 0xecc518459d8a2e 0x2bce1ac8af28c5b) (w 0x2b6a5aec16710c9 0x10325b1c3af0122 0x21341ee4b6587ea 0x2da612382fc96cf))) (q (q (w 0x295a5b5c1eb03b1 0x105a52bc5a30b2e 0x108c3eb4b6d8886 0xebc38a4b6f8f86) (w 0x2dce2738a5896e3 0x15742dd4b758532 0x2de603880c496ef 0x25be2ec80e512dd)) (q (w 0x2d624efc9df0865 0x3945404b7b825e 0x2df60fc854a9503 0x1f4a5bfc47b08ad) (w 0x28b25c0c7bf0846 0x2d43d04b8388c6 0xe1c5884b858f6a 0x178c0d48b42970f))))) (q (q (q (q (w 0x42c0ab88b49687 0x2e2e238898a9713 0x87a488c1ad1221 0x9fa5c6c1d30a4a) (w 0x74c4174b8f8abe 0x2e4e1f584be9723 0x2c42510c5011441 0x27125cac387077a)) (q (w 0x124c22b4345868a 0x28940978b8c938b 0x1e7c273879a972f 0x7340864b998f3a) (w 0x1f4427387cc9737 0x1936305864c973b 0x26d25cfc4230a69 0x15324dac5a30b2e))) (q (q (w 0x1b0c4924997932e 0x1b1c49246c39246 0x2e3e0e98b8e9743 0xd1c1ef86971249) (w 0x2e8e2ac85888d2f 0x17645704ba58a02 0x168c2cb87f4974f 0x54c5c78ba68feb)) (q (w 0xe0c05a4ba78552 0x2eae23b8ba29753 0x7342814bad8a02 0x5dc5d24baf83a6) (w 0x5dc22b4bb1975a 0x19e45d44bb396fe 0x88c08e8b9a976b 0x28c25dbc5270442)))) (q (q (q (w 0x1bc451846cf8d9e 0x10f452946f18b7e 0x2eee28486f09773 0x96c21d850312c5) (w 0x3f607e8302977b 0x8d41c1806b0ffd 0x16c42d78a4c8fff 0x2f060e0820a977f)) (q (w 0x14125e1c55b0c25 0x160425b4bc5849e 0x17542db85b90a96 0x1fc0228010978f) (w 0x12f454781230282 0x16dc2dc82d30a9e 0x6b421e82fd05f6 0x11d408640118baa))) (q (q (w 0x152c25b84ff008b 0x1fe2ea85b70b72 0x5f405780430045 0x11d40ac84bb0b1a) (w 0x13fc2ea810d060e 0x10343528b268047 0x121c1fa8519022e 0x13643b6875b0f36)) (q (w 0x118423887970f2a 0x108421b80230b12 0x16dc2dc82d300fe 0xbf417d8ab70b66) (w 0xcba011c0110baa 0xcba021c4710962 0x48e2a5807f8966 0x175402185890b5e)))))) (q (q (q (q (q (w 0x50624387ba8087 0x10c01146a58912 0xb442ac827e8087 0x10c27f810c9793) (w 0x123c01181a90022 0x8e2108a288023 0x432021c2d3043d 0x4415c8a29857a)) (q (w 0x147427c854a9797 0x16041c68550979b 0x3ac2ea848f096e 0x4421e8bc71642) (w 0x2e4a5e7cbcb035a 0x17542a5854f0b02 0x16041f585509727 0x2e4c2da84b7097a))) (q (q (w 0x10f45e38b21179e 0x17540088bcb035a 0x96c12b80448023 0x243c10440458022) (w 0x14541fa8117164e 0x10522c0c1c1059e 0xab45e4490f891a 0x2f1e12d810c9727)) (q (w 0x2f2e0088bc984ae 0xf6a5e7c2ad1745 0x1ac1c080b510fe 0x150c24784b690ff) (w 0x442ea8ba317a3 0x1145e582bd0352 0x17545e8858897a7 0x2f2c15e81a90022)))) (q (q (q (w 0x5640be4bd1808a 0x5343b140af815e 0x2bc1e3417d8eae 0x16cc2aa85570602) (w 0x24c42ea8bd317a2 0x1145e582bd0352 0x16c42a184b6815f 0xaf4057858d0b1e)) (q (w 0x440228bcb0352 0x7d428040118baa 0x154c00885d50b1e 0x2c9c451882a808b) (w 0x2be1fa886d0b02 0x16062e483871005 0x1ebc3f488af1005 0x160439c482b90da))) (q (q (w 0x1e52457c86d0f6a 0x1e5c3b6879b015e 0x243c16586a5104e 0x14242c04bcb844e) (w 0x1e6c3c98487059a 0x93439687970eda 0x1606436879d1796 0x1d143c983af0f21)) (q (w 0x1d1406a87129797 0x354068870897a3 0x16045e8879281ab 0x9405b4bd39796) (w 0x2dc0f9810c816f 0x6c425883f117a6 0x2de230813705ee 0x1eba0f9c5c91009))))) (q (q (q (q (w 0x1dc43d887b5015e 0x2f2a057c8270d4a 0x1606066858101ca 0x1602556c2cd1559) (w 0xc041a484610b5e 0x11423a80b7097a 0x16c42d780110baa 0x155c2ac85550b66)) (q (w 0x15fc25b40458aa6 0x16c42ea82ef016f 0xe1c2e483d88b03 0x2f56123810c97a7) (w 0x15f425b81a912be 0x17542d88581008a 0x1ccc08b8aac97af 0x2f4c39487390e4e))) (q (q (w 0x184440f8639109a 0xb2c352879d0b92 0x209c11383d310da 0x6243198aac97a7) (w 0x1ec43d7814d022e 0xb2c3da875f0ee2 0x1a1c3b646338d4a 0x1cb43a287910f36)) (q (w 0x155c2ac83c50eb6 0x2f4c31983a70aa6 0x1054413810d04aa 0x6440d4833917ae) (w 0x15f44af84b7096a 0x89c2c08045074e 0x16c42d780110baa 0x1162a985550ab2)))) (q (q (q (w 0x142405789f90c65 0x1dc416687b70f6a 0x175405b82fc815f 0x2de02285b30b62) (w 0x1a9c2d2852f0819 0x2bc0c4862110d6 0x21b43d783f5022e 0x1edc3da85090ebe)) (q (w 0x1ec40a68487059a 0x20f2057c4150ee2 0x175407982ff0afe 0x14be02285b30b62) (w 0x133c556852d0819 0x188447288550d4e 0xfd408b81890c3e 0x1eac3d1814d0382))) (q (q (w 0x1e943d4876f0eba 0xb2e35282cb104e 0x1db22bfc2b905fd 0x3cc17f4581829a) (w 0x175429780ae8c67 0x15642d885af0022 0x2dc0c885530aaa 0x25145b58632815f)) (q (w 0x6b42a985af0baa 0x16cc2ac8045016e 0x14be2d885af082a 0x1db241ec4870f2d) (w 0x14bc3c9495f859a 0x26fc18240af815e 0x14be166864710d6 0x9bc0da84151289))))))))) (q (q (q (q (q (q (q (q (w 0x14be0a682cd0a5e 0x3ac0328ba90e49 0xa1c01482ff0196 0x21d43138a49060a) (w 0x172428487010c22 0x22404887530ea2 0xb341e9886d0a5e 0x1842297c14d090e)) (q (w 0x172408b89f99556 0x21b43a9873f0e96 0x1f4a555c82707a6 0x9bc45185c90382) (w 0x187c435885d0b4a 0x2dae16683d310da 0x1d9e3b381170f81 0x11bc4158ac3115d))) (q (q (w 0xbfc35d80cd01d6 0x16c14382950bde 0xc6418d839704da 0x2604345885d0d66) (w 0x172440f89710732 0xc140c480070ece 0x2aac1d7809116d6 0x534297890f104e)) (q (w 0xf4c4368497090e 0x17542b48797059a 0x15542d885af0022 0x2bc0d681910aa6) (w 0x16cc022896f016e 0x2a721ccc5590eda 0xa5414889810116 0x25143d18a49036a)))) (q (q (q (w 0xac08784170596 0x184431383050312 0x53428482cd0b92 0x1c543d58747090e) (w 0xe643d287a90ede 0x16c42d7801112de 0x154c2aa85570b66 0x6c40d68191008a)) (q (w 0x156405783d310da 0xd345a0402b816e 0xb342e085a4808b 0xb4c2928990815f) (w 0x62400c8a8c816f 0x89c17d42cb831a 0x14be16989fc8733 0xc023b3c2d316d1))) (q (q (w 0x218a413c2d501de 0x674175482b859a 0x115c2578bb290c7 0x83a22bc5ab0b4e) (w 0x93c02141bf837e 0x12be2ed8b348087 0x1e22457c3591549 0x1eea3edc9210fb6)) (q (w 0xc143b1890f822e 0x19bc3c34991831a 0x118c5934a8d8f96 0x8c42878974954b) (w 0x2aae2ec8bce92eb 0x2cfa561c1a70601 0x124c1994b358a46 0x2da60878b6c8667))))) (q (q (q (q (w 0x2dae16a80f3018d 0x27525d9c3b50ccd 0xa6c41949d5847e 0x119e19d84668537) (w 0x19a2419c1a10db5 0x13ca5e7c3b9076a 0x2eca0f2c1e51066 0x23c40c448338772)) (q (w 0x2ece2608b5691e3 0x6240c580070235 0x127c18b83e08237 0xc5e2cd85990682) (w 0x166e119822b0be5 0xc725e9c097144d 0xc5c1d683b9076a 0x2204363884d1246))) (q (q (w 0xbac32986570cb2 0x185408d431788c6 0x2e6c10f431d8be2 0x1856364844c8773) (w 0x133a3eec47f0fb9 0x10dc4b14ad795ae 0x2f5e1c4854c92c7 0x11fc2318615015d)) (q (w 0x292e525861097b3 0x2582461c4211185 0x2bf25edc2b704aa 0x4c0404afd8872) (w 0xa82040c1f103ee 0xd8427b41f7875e 0x13de1a384a286c3 0x162a486c2cd1219)))) (q (q (q (w 0x17c25eec55309f2 0x9544c74bdf852a 0x163c2aa84b084ab 0x962258c3f10b16) (w 0x81c134498f81d6 0x10d2103c2cd0312 0x10d620684110622 0x81a5f0c19d0cdd)) (q (w 0x23c2103c7f31012 0x19443378203040a 0x80e14782cd040e 0x2962102c55b08bd) (w 0x95c17f42078532 0x121c0a6891291e3 0xa40c64913859a 0x67c4924be39072))) (q (q (w 0x133c1b084d297cb 0x197436d83f706c3 0x263a5f3c5f10be6 0x13ac267498f85aa) (w 0x2fa634f810507ee 0x6225f5c2d516ed 0xb544b74bed828a 0x128418a843292df)) (q (w 0x10ce0b181670946 0xfc251ec2d51479 0x3e25f7c0f1069e 0x15141f740f9869e) (w 0x1b4418b844e869f 0x1ac4166814d08c6 0xa3c0ce884b0ca2 0x53413443178ba2)))))) (q (q (q (q (q (w 0x9a402b8a328da3 0x2f6202bc2cd04da 0x7bc5954a3387ea 0x7c42c44bf1932a) (w 0xfd42694bf383ea 0x92621f824897eb 0x11ba4e9c9d308dd 0x32235ec3230d7a)) (q (w 0xb6c16683050052 0x7c410f4bf78c4e 0x14945bb4bf983d6 0x120c0ce89ee97f7) (w 0x184e2a9861297fb 0x195a5ffc6b11549 0x42404046579742 0xb4c21b89448103))) (q (q (w 0x1eea5d0c521049e 0x1e02410c8211162 0x1cfa458c78f0d3a 0xd644774c018462) (w 0x143428987d29807 0x301e1ac84d0980b 0x1e543cb84850d39 0x302e05a879a9813)) (q (w 0x112606c01f063d 0x121c40140458872 0x30462438b4c981f 0x1f42152c64d0549) (w 0xeb42ba464d868e 0x5ec0b984ae9827 0xd1c24185fa895f 0xef40fe89b4982b)))) (q (q (q (w 0x30662e087b2982f 0x19f260dc38d0a99 0x29943934c1d875a 0x67437d48f391e6) (w 0x204e4098b2c94cb 0x1464244811710f5 0x1d341d7800090f7 0x108450e4c1f8f8e)) (q (w 0x3086164877e943b 0x308e39183ad0e29 0x30963a7829f0fa1 0xede1dd83b70cd1) (w 0x301a02dc05b038d 0x144c3a841c78b32 0x309e08e8b568777 0x88a614c30f00a9))) (q (q (w 0x634176810f044e 0x30b65cd89449857 0x1f243d2837f183d 0x1d461de8750983f) (w 0x1f22099c1330445 0xc8460648fb91f6 0x28e618a8a38981b 0x172c241819d12e9)) (q (w 0x1160d78044985f 0x83a0d7ca691659 0x173c5324a6991b6 0x30c60a2818a94cb) (w 0x30ce28a81c11055 0x14e261ac5130ef1 0x30de2e8823106fe 0xba2600cc010ea5))))) (q (q (q (q (w 0x144c3df4c398e0e 0xf0c2c64c3b8a2e 0x7041ac84d28787 0x12dc0bd88c4987b) (w 0x1f2c1d687a4987f 0x310e04a85ee9883 0x310a099c1330109 0x13ec2a540938126)) (q (w 0x31160bd84b69887 0x432623c0eb05fd 0x14443b04c4982d6 0x45c5b24c4b8a2a) (w 0x313e0d6810c989b 0x2882628c2ad175a 0x443e44a21857a 0x2002629c7cb0f8a))) (q (q (w 0x2e7c3e44c5586fe 0x1dea62bc7bb0f8a 0x2e7e3b98777173e 0x31663d5850f0eb9) (w 0x1f5c3a98a470f55 0x1f4262dc77b0f92 0x1f1262ec5cd0b86 0x88a62fc777029a)) (q (w 0x42c0d94c6180e2 0x53455a4c638212 0x2a8e5518776956b 0x1e62632c3f5164d) (w 0xaa45614c678906 0x31a60d68ab69587 0x2012635c1a905f9 0xe1c3bd4c6d868e)))) (q (q (q (w 0x209e0d3882698df 0x35439280db0e15 0x31c6068874481ab 0xaf44134c738e5a) (w 0x8140b8892a904f 0x1cf41c387d6840b 0x31be63787289257 0x1d3a63ac3bd0ea5)) (q (w 0x1cf263bc7d1077a 0x31d43eb4c798702 0x307e2438c1e98eb 0x31ee0d580f71641) (w 0x4bc09d8b8d14a5 0x214a5c6c24b0212 0x22543e448538496 0x1f2244ac7210f9e))) (q (q (w 0x1cca1f1c7cf07c6 0x143462d4c7d8702 0x8461088b6c98ff 0x320639b80d10e9d) (w 0x1ea2641cbf916ad 0x1d1c3d687a703fa 0x18405847a98f56 0x32162b089c280c3)) (q (w 0x3dc643c1a705f5 0x178c07b89fa9913 0x322e45b880293f7 0x28de16985df146d) (w 0x14ca4ecc5e313b1 0x1c043f786f30932 0x1f0c64287ca991b 0x2762642c489090e))))))) (q (q (q (q (q (q (w 0x67c5c14c8f81ee 0x308c62087a71707 0x222a620c569075a 0x13d2445c5df071a) (w 0x42c51044f586ca 0x122c41f4a218bb2 0x2e445124c918aaa 0x2896292855f1386)) (q (w 0x2503c5e3140d 0x1e8c3e187bf075a 0x1e9c60e87cc9927 0x124450d4c1d8fa2) (w 0x149c59f4c958a4e 0x32662ad8a06992f 0xbf2644c2bb1911 0x16c42d381a9188a))) (q (q (w 0x308c620864c9937 0x432611c3e107ba 0x322407b82ff056e 0x3de07b88769883) (w 0x21de3b9850b0ef5 0x2f1629282471789 0xb4c110824f1721 0x2e460e9855f0a4a)) (q (w 0x3276284850b0f7d 0x1f4a3a8c7510fa9 0x14445194c9f8a22 0x1f444aa87cc9467) (w 0x1df40a687ca9943 0x23ec51987ce9947 0x1f5c3e987c10f92 0x149c6134a338ef6)))) (q (q (q (w 0x118c6324c278212 0x1c7438f87230e1e 0x2d0c6164ca58e36 0x2aba616c2d3049e) (w 0x327c3e04aaf8bc6 0x104c5294c9d993a 0x93c16985bb1712 0x1f3a209c5df192a)) (q (w 0x10fc5294c9f9942 0xb4c1278945039a 0x1c7458787fa9943 0x270a587c7211016) (w 0xbf4084811d16b2 0x92c16985e3035a 0x92c0848bb8994f 0x14243e74bb98bc6))) (q (q (w 0xaf46354ca98f9a 0x1ff44694c6b8bb2 0x2c8a655c42111a7 0xaf43394a5194a2) (w 0x13e44ca46738bb2 0x32be21188d2995b 0x1dcc3bb8af90e1d 0x4bc17e4cb18ef6)) (q (w 0x2812659c21f128a 0x15545014cb58aaa 0x76415c89089407 0x140433949098bb2) (w 0x4d409046738aaa 0x2a0c2a684ff16ae 0x192265bc5d905a6 0x2bec3b74b6796ce))))) (q (q (q (q (w 0x88c0978b9a95f7 0x32e61698ab70442 0x8462928211105d 0x231265dc5611409) (w 0x178c08381ad0872 0x213464683d8997b 0x93c4454c8d903e 0xcec1a084f49117)) (q (w 0x7cc4018b290dbe 0x13d6211850b0ffa 0x432616cbb91859 0xb4c5ed8cbf8576) (w 0x135c64b4cc18bbe 0x47421d80430a96 0x330e2ef852705a6 0x27e2662c1770365))) (q (q (w 0x1d325b4c14d16d2 0x1f1c3e4871b16ea 0x2dd62438c850eea 0x25861698cc112c1) (w 0x20c40dd846317d1 0x20cc31e82430206 0x2394299842d085e 0x25c464686df0dde)) (q (w 0x142427389550ffa 0x1cdc39c873b0906 0x32fa081c7290e7a 0x6bc25142b7856e) (w 0x18f621b8a82835f 0x25820d7c483035d 0x7e44fe4be98bbe 0x1c82642c2d318c6)))) (q (q (q (w 0x30563e78c75182a 0x3d44b0813b1415 0x2f6c52985df05a6 0x25862ef852105a6) (w 0x2cae2908b2b16ad 0x108c1a3819f1659 0x6cc0b58456991b 0x109215bc2b705f6)) (q (w 0x18ec305830908d2 0x234c27784f10486 0x108c23386df0ff6 0x90e28587fd0d82) (w 0xc2628584231025 0x2cba212c1d91289 0x1c8c38d871d08c6 0x1c3c489871a88af))) (q (q (w 0x18ee0e7810c88d3 0x204e3b989130f75 0x33063bd89130f91 0x1f343e28b9d158d) (w 0x2c362318b0c958f 0x1efc3dd84e71589 0xc1a3dfc7bd0f86 0x331e2ab8ac58926)) (q (w 0x33262a985251595 0x1412665c19f1489 0x149c2af81d31712 0x4ec20b4ccd992a) (w 0x278a20bc527023a 0x1e6c3a28797077a 0x31da4f1c79f0f32 0x200c4028b0f068e)))))) (q (q (q (q (q (w 0x31de64e87fd0dbe 0x321a667c80b1249 0x13dc3e74c878552 0xd1c38944f78e42) (w 0x334e286879c99a3 0x3945408cbf05fd 0x32642468cbd19ab 0x18f266bc2d30a4a)) (q (w 0x2d445b3463d871a 0x2d9e1e988bb18fe 0xf4c45d8b511006 0x3c1a1803a99b3) (w 0xcac23581870302 0x15dc1a9826d02be 0xa641508091014a 0x181c2fe86851102))) (q (q (w 0x1d3438d87a50c02 0x1a4439a87750f96 0xf74243869b0d1e 0x335c06a88bb19b2) (w 0x2d444e1855d092e 0x18f416985251932 0x313a007c95f07a6 0x2a0417f83030576)) (q (w 0x57e169803b81ca 0x25f20c3c5170f75 0x16721a9c2d30a4a 0x1a6c2fe81870da2) (w 0x22ec19c85fb07be 0xd4c2d8855d0976 0x6a44fe828702f6 0x35435283d3021a)))) (q (q (q (w 0x57c47a81cf036a 0x3c29282d31932 0x123c5fd8cd886a7 0x57c06a86a506a6) (w 0x14941698c99001e 0x167608388f686a7 0x73c2ce895f06a5 0x1494007815f11ea)) (q (w 0xb4c66a400f85a6 0x1e44000879a82bf 0xff45a88561088a 0x270c31e85611176) (w 0x329c0af80d507a6 0x2924308415f801e 0x1e6c243814d0a26 0xb3414381910f2e))) (q (q (w 0x3943b682ff0606 0xce4197435385a6 0x2d445ba88050c03 0xd4c06a848d180a) (w 0x57c5df85270ace 0x57e1e9800f1386 0xd4e63a85090ea1 0x324a0afc95f02bd)) (q (w 0x1a3c3fe85678912 0x30ec1e988bb07ba 0x22cc09182fc8c0f 0x2ee4212894503d6) (w 0x281c245815f001e 0x6b4212412385a6 0xb4c0728a810606 0xf4c5a886068c7b))))) (q (q (q (q (w 0x1dec37e8c028c0f 0x1a3c3be87790ede 0x2d4430383dd059a 0x35447a88bb036a) (w 0x15840918c9d0c7a 0x3c16983d3140e 0x2ac2091c44502be 0x48e09186078b5e)) (q (w 0x7bc2a584a900fd 0x23e421281eb05fa 0x12a6169863d11ea 0x201449583bd15e9) (w 0x123c19783390bf6 0x1fd23a8cc9d01aa 0xfd41de84e715ae 0x1dcc3a087790ef6))) (q (q (w 0xb34394877d0eea 0x6d42548c9d0ea2 0x3c31e80d511ea 0x12a60af81230d4a) (w 0xf4c35283cb19b1 0x18ac02d463d81aa 0x1bf430584cf099a 0x1a3c120823b0546)) (q (w 0x139c3fa8b1114ae 0x1de43bd83f5077a 0x1df43ba87730e82 0x35431e82cd0e52) (w 0x141c2908b510076 0x3c0af81230952 0x3e16983d303f6 0xc0c4cc85b1082d)))) (q (q (q (w 0x3c4e385251986 0x2b4a01dc2d301ca 0x8c52c405b88c6 0x1d3414c819f094a) (w 0x1dd43e587c50e36 0x24945594023916e 0x1cda091c14d1492 0xb4c64b415f8702)) (q (w 0x1c6c1a380228477 0xd1c3a740238f8a 0x248c3d342a38e16 0x1dda20bca470532) (w 0xa8c20b870f068e 0x1c2c0cf874e8953 0x105e2fe8123082e 0x105c3878be50eed))) (q (q (w 0x72220bc5fd0952 0x624232812703be 0x12941ad826f04da 0x2440cf83470946) (w 0x1eb43aa87d103ee 0x105c3be87231946 0x1a1436388810046 0x1a5434886270bfa)) (q (w 0x7ec611869b0d1e 0x22ec45b85250982 0x105c5aa41c987a6 0x1a5434886c71102) (w 0x2f437183df0d36 0x31e42a684d70442 0x157445d81c906f2 0x330c4e3823b0b62)))))))) (q (q (q (q (q (q (q (w 0x297445b852507a6 0xec06a800f05a6 0x325c2ae8cd88393 0x77e1698a5d116e) (w 0xec06a800f0392 0x67c1de86968393 0x1c3c3ba87410eee 0x7240fbc2cd0efa)) (q (w 0xb4c52e803b01aa 0xb4c52a403b801e 0xe3454141c98a4a 0x1ddc62f8a4886b7) (w 0x1ff430886c1191a 0x1ddc06d8b02882f 0xb34394877d0eea 0x204c2348cc1082e))) (q (q (w 0x2d840e4835b1046 0x4ec09780b7036a 0xc0c4e382870322 0xb4c1e980e505fe) (w 0x3c01d87df0a4a 0x105e28b87bc86b7 0x1ca2254c5170e95 0x145c401462b8702)) (q (w 0x1a5e40582a3077a 0x105c25484631085 0x1a5c40284a9830e 0x1f4428b8c6c8d2f) (w 0x1dda3a8c7230f86 0x1a5c38787751706 0x61a34bc7df0ea2 0x1bbc2fe87fd0da2)))) (q (q (q (w 0xa8c14c85750df2 0x1c921eac7df07aa 0x17ec1de87518702 0x153427283d50952) (w 0x1a5c1bc8c790c56 0x6d400780d50fbe 0xec292835b11ea 0x2d4434b43d58392)) (q (w 0x48a254c0d507a6 0x1c2c3a6874f033e 0x1dec0cf805a8247 0x1ca438787750eee) (w 0x3c1ea84a880b7 0x7dc0e4803b06b6 0x3c1ad80d50392 0x115c64687988077))) (q (q (w 0x25c436388810f7e 0x28cc64e87df0b4a 0x7de02d877c8393 0x5545bf81c9059a) (w 0x2cac5ab8b590b6a 0x644613812f0fbe 0xc0c4e382870576 0xb4c0728a8105fe)) (q (w 0x332a0e4c03b001e 0x1f3438f84e51286 0xeec14c85130aea 0x200c1ee86911102) (w 0x1f521adc3d31176 0x22ec401835b0a26 0x43d3435b87a6 0x30d21eac4830f9a))))) (q (q (q (q (w 0x22ec1ea880306b6 0xe04397435b87a6 0x2f411081b50dba 0x17f442683df0dc6) (w 0xa642ba86f90dee 0x13943a8862b01aa 0xd6c1bc8c790a9a 0x271c29383fd01aa)) (q (w 0xb4c007803b184e 0xd6e0e483d31176 0x1a3c60283d50ff9 0x22ec1ad8b5107ba) (w 0x149c24885bb0ac2 0x3c16983d307fa 0x11140e480d50076 0x318c0f582fc86b7))) (q (q (w 0xb4c2908b2b11ea 0xe1c646870887ab 0x1fa43f686c708af 0x31dc254c5a5182a) (w 0xd6c3ef83d5193a 0x35401d800f07a6 0x32142a5435b8392 0x31bc60b469794a6)) (q (w 0x1a5a3dfc2cd0ef6 0x2cb421087bf0a42 0x67c4da86950d8e 0x1de43bb83bd068e) (w 0xb343be870f0e82 0x1c2c665874e8feb 0x248c26287cc9027 0x220401185750da2)))) (q (q (q (w 0x1a5434885fd0d8e 0xa6440183dd0d36 0x1f42011c8b7077a 0x1dda262c7231996) (w 0x1314011870f1996 0x140a011c8b71026 0x8c1bc854d190a 0xd6c06a86970842)) (q (w 0xec00781c90fea 0xef415140238a4e 0x22dc6458813900a 0x22dc151812291eb) (w 0x225458685768247 0x220409182990aea 0x1a6c34a86910d8e 0x23d4654835307ba))) (q (q (w 0x48e45b80d500b6 0x1f441a3850903e5 0x48c39187d70faa 0x8c5a888b701aa) (w 0xd6c16983d30a4e 0x3c01d81c90fea 0x1b246468ca48047 0x16943f487ed0d8e)) (q (w 0xf5464e8c771466 0x1fd41ad88b70046 0x3c01d81c901aa 0x5545bf400f87a6) (w 0x16ac2d382b7020e 0x2f92011c0e50bc6 0x1c843e787c90d8e 0xf8443c850d0d2a)))))) (q (q (q (q (q (w 0x204c401403b900a 0x1f445b784c48247 0x169c4cc41c98fbe 0x3c2ef85a9056f) (w 0x16ac300803a86a7 0xee2f188b70bbe 0xea1adc64d0e45 0x1c4c5a8810301b6)) (q (w 0xb741e981fb0046 0xff400785df0bc6 0xd6c402403b86a6 0x81c38e435b8246) (w 0x1f443bb874f173a 0x81e60a835b0906 0x177c2f183d5980a 0x3c2ef83d316a2))) (q (q (w 0xee01d80d506a6 0x1cda326c60107c1 0x40e06d8103191a 0x19340818ca50e31) (w 0x7ec0118a3316a2 0x1b1c2d582dd07a6 0x1ff434785a50d92 0xec3ef85df193a)) (q (w 0x40e1a9800f0bc6 0x30543f484570fd9 0x1b1c08180d518ee 0xec3ef8c9d0b4a) (w 0x3c2ef85e307a6 0x8c3a0403b86a6 0x1de43bb805b0f7e 0xb342d0877d0e1e)))) (q (q (q (w 0x178c2ef83530076 0x2a04086400f801e 0xb4c011c5df18f6 0x6ac086403b9912) (w 0x26642d383031502 0x3bc1698c890076 0x157426d403b8a4a 0xbc04f80c680b7)) (q (w 0xb040e781f900b6 0xb4c17f8303034e 0x3c01d852501de 0x169c2ef89988077) (w 0x8a01dc5250076 0x16ac62040239912 0x1e542108c27082a 0x1e742738b290a66))) (q (q (w 0xe0438087ef0046 0x27ec3cc879b0a26 0x8e169876d059a 0x1e5402dc4e71651) (w 0x1484293879d16a2 0x1cb416684830046 0x1e6c3b687990f3e 0xb4c00783d313f6)) (q (w 0x7e460d40238076 0x28dc18181a70582 0x27e16980ef0bbe 0xb3424183bd0de1) (w 0x1e643cf87450f3a 0x3014081c79b0eda 0xbfc18182870362 0x8c04f82d301de))))) (q (q (q (q (w 0xd4e1e9800f0076 0x1e7c3a282990205 0x178c60281038eda 0xec1e9809f06a6) (w 0x40a04fc00f0046 0x16a429083030362 0xec011809f0a0e 0x3e169800f01de)) (q (w 0xb4c5f4812f1415 0x21409980128047 0x282c01188608077 0x73c01d838b146e) (w 0x1c429282210446 0x20a011c2d301d6 0x8840ec81ed0716 0x25b410e408380e2))) (q (q (w 0x149c36c830303b2 0x1c44b080830b52 0x2232041c2d301d6 0x7640f68c270026) (w 0xb4c0388221044a 0xc0c0408860810b 0x20c04285a905fe 0x1c407582d30046)) (q (w 0x3ac03880c9005e 0x3e16983d3001e 0x1e5c3c883ad181d 0x20bc286855b0aba) (w 0x1e7c3ce85250426 0x1e5c64c87988103 0xeb434e8c0f0906 0x31404c850d0f22)))) (q (q (q (w 0xe1c06d82cd0102 0x1e74389876d0f3e 0x93c12682d30e5a 0x2060728525001e) (w 0x7da041ccb10e51 0xb340ef4085916e 0x3541698a5d010a 0x3c127824d0102)) (q (w 0x1f2c421874c810b 0x257c66c409f8eea 0xce4230809f090e 0x14e421084bd096e) (w 0x1a4c2fe87ef18b6 0x2d445b383dd0d36 0x15741e988bb01aa 0x93411389c3091a))) (q (q (w 0xbdc17c8081049e 0xb4c2928c99001e 0xef44118c0e813f 0x1d143cb8387059a) (w 0x1cb43ce876d0f3e 0x93c1698c99013e 0x93404080d50a4a 0x257c091409f801e)) (q (w 0x2143ef81c91046 0x35412783d316a2 0x27c007824d0102 0x72204fc00f05f2) (w 0xf4c5a888230246 0x1f22081c7df01aa 0x1afc3a541338a16 0x77e392874f0ea6))))))) (q (q (q (q (q (q (w 0x178c0d48c450601 0x10840fbc10d03db 0x17f43f78c5b0a72 0x2d9c1ee869b0d26) (w 0x15741e988bb16a2 0x32644e1848d06a7 0x93c123822705a6 0x20406a85250496)) (q (w 0xe2e04f800f049a 0x2142d385ab0421 0xe2c007824b049e 0x25f42478352810b) (w 0x91c1138c9901aa 0x27c040824f049a 0xb4c007824b0a4a 0x20c1668102813f))) (q (q (w 0x89c0408085013e 0x206007824f049a 0x121c166850d1955 0x1e5c3b6879d118a) (w 0x20e0d885e301ee 0x1fbc63f853918b5 0xf6434d86930bfa 0x5ec21084bb0672)) (q (w 0x20c42488bb03da 0x178c11383d316a2 0x1574041c1b113b2 0xb4c64c89c3091a) (w 0x1494007824f049a 0x2662042c08101de 0x157404fc525049e 0x40e04f800e81ef)))) (q (q (q (w 0x2db200ac0150091 0x3bc2928a5f042e 0x92c042808105a6 0x40c2d8800f049e) (w 0x20c2d8809e8093 0x3dc127824d1932 0x204077800f0a4a 0xb34469408185a6)) (q (w 0x1db43cc84230107 0x1f7c042c7950f3a 0x1245a888230102 0x93c126822707a6) (w 0xb344aa4049801e 0x1e6c3ce876d0f3e 0xce454885388103 0x200c40286df18ea))) (q (q (w 0x139c5ca409f8ffa 0x1df43bc877b0e82 0x2dd2081c2cd0e52 0x20b43d542118ac2) (w 0x1dec3eb87530fa6 0xd4c5cc853686a7 0x17f434288810fde 0x1a6c34786910d26)) (q (w 0x84610888bb07ba 0xf4c5a88c05013e 0x334072810305ee 0x89c126824f0092) (w 0x270c2468353801e 0xf4c5a883d48717 0x33407281030716 0x89c126824f0092))))) (q (q (q (q (w 0x16c41a9438b801e 0x25f4303863c86a7 0x39408182d306a6 0x9341278049019a) (w 0xd4e1c5800f044e 0xd4c3ef84a9040d 0x394081838b193a 0x93411383d3019a)) (q (w 0x81e024800f049e 0xd4e2f182bb0fc5 0x92c12382d3021a 0x4340d4809e8717) (w 0xf4c5a88c050422 0x354081824b048e 0x89c126824f0092 0x270c246838b001e))) (q (q (w 0x20204fc207001e 0x2d4404f808198ce 0x93c126822707a6 0x1e5204fc049001e) (w 0xe1c40081038912 0x1db43ce8b99059a 0x327412682270e5a 0x3c1278049013e)) (q (w 0x5e40178014813f 0x92c126838b1092 0xb4c07789d9001e 0x20200ac09f0362) (w 0x1241e9801516a2 0x3c113824d049e 0x561c68882801f 0x1c41278b430086)))) (q (q (q (w 0x32645c48b910a0a 0xb4c292855f03a6 0x2efc4e140498bc6 0x1e4204fc521185a) (w 0x81e032879b0cfa 0x3ac04f821196a2 0x270c2b280e51176 0xf4c0078049019a)) (q (w 0x1e745d487908717 0x2abc1c58bb687ab 0x2e1a1c5c00f05a6 0x115e396879d1732) (w 0x1ff41c584a9844e 0x30141ee868f183e 0x3ac04f80cd16a2 0x1242f18c9507fa))) (q (q (w 0x3c4e185651176 0x286a1c5c0e507a6 0xb5c5c744b78916 0x10e29080428a0f) (w 0x1cb22d0c5d31799 0x174c5ee460780e2 0x19362ed89628c7b 0x81235fc5e11089)) (q (w 0xb3413542058922 0x9b6166826c84d7 0x9a2137c2cd04dd 0xb3436e4269859a) (w 0x1b762e98b368db3 0x2ab2182c2cd0609 0x17745eb46f18a2a 0x9562f282548f7f)))))) (q (q (q (q (q (w 0x326a3f1c0111441 0x174c65a47f58b66 0x19ce08586729027 0x29ca261c2cd0985) (w 0xb5c5cb482f859a 0x21161688ba69087 0x2ef22fcc50d0bf1 0x14545e048618212)) (q (w 0x220e16b8bb690f3 0x119a40dc5cf1035 0x10f45d044678b82 0x23d62e38b2e911b) (w 0x30da460c2c91181 0x445dc48f78a1e 0x25862e38c8c9287 0x19524b1c55913c9))) (q (q (w 0xb3440b46558a16 0x1ffe28787fe902f 0x12c24e1c51f1499 0x166410144b18bae) (w 0x21ee167887a8407 0x32b24f2c2cf185d 0xb344c049fd8a3a 0x281e2898a409303)) (q (w 0x29124c8c2cd1321 0xf3c43f4a218b9a 0x21fe1638974879f 0x292a080c1010865) (w 0xf3433e4433859a 0x19f61678a68879b 0x294a4bac4871569 0x177c5c64a41849e)))) (q (q (q (w 0x20b6166882c948b 0x2b1a523c2cd1679 0x125420a4a4b8a16 0xc5e2438316949b) (w 0xe520d7c5bf035d 0x124c19b4395859a 0x29662f08bee94af 0x21e2430c5df10c1)) (q (w 0xb2440d4879859a 0x23d624088f49037 0x1b42534c5c31825 0x14844a146d1859a) (w 0x22be28d88ae9287 0x30f2539c48d1385 0x174c4fe4a818a36 0xf461e88a0693fb))) (q (q (w 0x21fa4c8c6a51321 0x17043ee487f8b96 0x281e2ef8a408fbb 0xf32520c5211489) (w 0x22ec3cd879100ca 0x9dc15580c501aa 0x2f52522c56507a6 0xf4c02489c9194e)) (q (w 0xc0c0d88a449507 0x27c5a88a8305fe 0x12416985e31372 0x2916007838b07a6) (w 0x934062827705fd 0x26e41c58a4500e2 0xe2e00785e305a6 0x1e7a522c2d312f9))))) (q (q (q (q (w 0x1d14389879d16e6 0xa04541c2870f36 0x3941698a450436 0x12404f8b5101de) (w 0x3c05c80eb07a6 0x159445d82068437 0x2d4407280cd0436 0xf4c0078049013e)) (q (w 0x22ec22b421b81d6 0xa040d68b9a948b 0x2abc2f182d305fa 0x2d4407280ef1506) (w 0xf4c0078049013e 0x22d40864a9181d6 0x2ab6090821c916b 0xbf40d688b504f2))) (q (q (w 0x2abc10d838b05a6 0x2a0c00785e31522 0x27c5a880ef01ca 0x3c07583d30092) (w 0xa0410a897c916b 0x22d4178800f05a6 0x12dc572810c9507 0x1a9422b88029523)) (q (w 0x2a0c04e88bb1522 0x22d4113824b048e 0x3341c58c9d0bc6 0x12404f8b5101ca) (w 0x22d607583d3001e 0x9d417e81ad0241 0x178c16982230442 0x22ec40184a90b5e)))) (q (q (q (w 0x22d42b185650d4a 0xe2c64e8b510436 0xf4c0078049013e 0x12607580e5019a) (w 0xbfc18182a7189d 0x2f5204fc9c90bc6 0x2724169809f0496 0x27da024c00f0092)) (q (w 0x157c14082a9002a 0xa9c28282d303a6 0x88405c828105ea 0x157c29280eb05a6) (w 0x157c0e98bc503a6 0x288c0b58946802b 0x218420983b8813f 0x81a10dc52105a6))) (q (q (w 0x1c6a103c6070702 0x220460e89231996 0xe2e2628c230d22 0x26d438f8c070e29) (w 0x1bdc37e87fd109a 0x1ad427285750dde 0xde463c815f0ea2 0x124c1d288bb0716)) (q (w 0x87c1438065036a 0x290409a852f0446 0x27c10d8ca11876 0x2b2434b847d0842) (w 0x33416985210bbe 0x5407580ef01ca 0x86e1e9800f0092 0x1c4c3cf8c170f39)))))))))) (q (q (q (q (q (w 0xd6c3cd87990e8a 0x8ec2d589f3116e 0x2d4407780e5019a 0x5410d8c0501d6) (w 0x8ee1e9800f0092 0x3c1c5c2d3154d 0x104e2da89f28773 0xee6024800f0772)) (q (w 0x15d42bb8b0d1739 0x292c3de44a9912a 0xd1c1f145058f9e 0xd1c58743e38e42) (w 0x129421187ba8aeb 0xf8e1f18575124a 0x6440da85058a0a 0xa1c17e82810d6b))) (q (q (w 0x1b1c44087ef0952 0x1a5434886930dfa 0xf4c45d8c230d1e 0xee41d281c90fbe) (w 0x3bc07280cd05a6 0x2d440078049002a 0x8ec1e980eb0436 0xf4c45d82068437)) (q (w 0x5406680e5074a 0x55a1dcc3d3001e 0x27cc1dc82231326 0x16a42d582f512f6) (w 0x3c169823b0436 0x1fbc282421b8092 0x1a5434986fd0d8e 0x6441ee81c90d1e)))) (q (q (q (w 0x9cc5f882fd16a2 0xb4c1108223036a 0x5407580ef019a 0x3c04e88bb0172) (w 0x12445b83d301ca 0xbf435a827e8477 0x22043f784a9050e 0x1a4434986fd0d8e)) (q (w 0xf740e4868f0d2a 0x8ec29085eb16a2 0x3ac07780cd05a6 0x86c04e88bb002a) (w 0x22dc1e980e5001e 0x8ee1698c970092 0x1c7c3e68b830f8d 0x1ea442c83590faa))) (q (q (w 0x2d44602835b07ba 0x33445b823b0bbe 0x5404480eb01de 0x86c04e88bb0092) (w 0x86e1e980e5001e 0x27ca11dc4130715 0x86c11d82f58b56 0x1f1210dc00f0092)) (q (w 0x1f3439b87bd072a 0xbf40c883e30477 0x22043f784a9050e 0x19e434286fd0d8e) (w 0x1a5434886930f52 0xf740e4835b0d1e 0xf4c45d88b716a2 0x2d64297438b9876))))) (q (q (w 0x32840848a41026a 0xb4c0fd838b0d2e 0x3ac07780e5019a 0x169c1e98049002a) (w 0x86c2b285630b5e 0x278c3ce438b801e 0xf741cac6911102 0x5407580cd16a2)) (w 0x3942b288bb0ac6 0x3b987a6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2596433187516747244206932338868256),(6,693282995252667918627511648273),(7,76169447916704234488995934),(8,139104932995265),(10,76171292762253892802502817),(17,5111768926686280821050692011761808),(21,1139548710609158337),(29,4990007610026047866330494159470736),(33,1121502422369714342),(34,1153054011261526161),(36,76171218835660507997544542),(38,70427603630808318149271692),(42,6937420967582946161724007081738310),(43,6368958884011645846577117779017768),(45,309521584070648511599563440190),(48,56826155070416369027842188),(49,65288783471745004876275848),(63,132507124965553),(64,623996742129952863404872630328),(65,2596448046424291307045594706960440),(66,41210936217145906305704741024343719992),(67,1961785877363728507720450702941403567578254848362272981024),(73,1824007880823758854),(79,77380070868301045116018842),(84,1013416031312617608),(87,128150749096656005726191675),(89,8117288054694580748432),(90,1540294300586934294),(91,8965986915168185295014),(106,702645114417979425),(123,9298253508268541812919),(124,9445818456959310078097),(126,77379554359468630516039833),(128,7464818089662154145023577603678253),(129,1884271),(130,222104838832168),(141,6126015642295127726079916558860328),(145,2676301783949333824663917656299930485636186144),(153,1117021358435156071),(156,42540164178270618986495765541964423318),(159,77380587633858429953908909),(160,128658296397926),(164,264944558653512676857186967592),(167,3947837442596651810822),(175,1080947480969617497),(190,1053944579600334891),(195,128658296463466),(208,1842034374364004401),(215,911161652310523858267926855728),(219,11585118260682304167978),(223,767558489956276409755230191635),(227,13651113095331211599922),(228,343045836792523104383666230093091305095200),(229,34456525915544702910005266),(234,1126035163081818294),(239,337599989490784995306756198026316286787612),(242,297140974715081595626671513649),(246,72846562326901722696753312),(249,2454463749140162602181844410023968),(251,596759038581978912332272959648),(254,7160000111673110308158931550593053),(257,37783322480813119646335018),(258,133606435250349),(259,4908882921254760408988720783130656),(264,337600321676242988480678190080181702197280),(269,5111786248477323659444390766321758),(274,74357867166363750051012758),(283,96718788228419618550841369),(285,276898478962630391761614761922612579005535227424006198),(289,95792390635008611746370390153596320275999486743216152),(292,76473745650164369345388712),(298,8301904132363603320985),(300,77378373754329416634466457),(308,1414163272303001642),(309,1414163272303001626),(310,1414163272302936090),(311,1414162721943142426),(329,28714386540301395475767313),(333,1842040971433844776),(336,104575551798932480008347677),(337,8855139796093801996316),(338,37478951172067865624117276),(344,1139547609687875765),(347,1157563659344330995),(354,309520677191730770604596805674),(357,50180588059459978794679206346320134150),(378,1157563658807369915),(381,869298094524989600),(386,1360145915297792014),(387,137454927306938),(388,2596448044913134028023708074360880),(395,309520979533924703091892379680),(398,50180588158495484242769527087340797992),(399,3911088087781599674378),(409,15772287118),(418,309519165997517736970058792977),(423,77380440037390593067262112),(425,8892199942721302167709),(429,2810220592009969518495528131598693124626956320),(431,9076874545743392981142),(432,7545972485668620737230982064013362),(433,63140926257734053179022696360545189960),(441,1540294300586934342),(453,5111736730875752244233394801352798),(458,874061839212789259343649538145),(460,869298093987987513),(475,1837521980522823709),(476,343046335415305574168635911845284688961630),(477,133051376918556),(481,77380587633867228127395997),(484,77380550627779194217824412),(485,138555042824411),(486,316947410253454002462004609046),(487,284755528881373899097089769497),(488,4243192539750364233750),(490,12618689958979406340118),(497,1267268892431511136529139353803591530577966609485122165217320786853920),(517,287236849790274271574143680582),(519,886401642488316187993707167782),(523,131956831346800),(530,4990071994997570276703960210768040),(536,33853797224871843798024232),(537,316948317427443049505212416026),(538,59822521210100598451419113466395688998),(544,633900262407333437754310000808),(547,38094512531770451473069501516647638381518255775826),(555,5111781311525326829234275681239072),(557,1126030764498305133),(563,111225787599531549473382477),(564,4746544404475157444751876312940560),(565,33853944816845430664527916),(599,1121528813870096557),(600,76473561115164140616687776),(603,9445840983754546831543),(609,37783322706010695080042525),(610,343044505617163451703925477079223515152416),(613,77380587633871627583570140),(622,139104933011634),(634,1427416492866838577285530810354717527284105248),(635,61149518437942580677235897598401585200),(643,1094478076094898346),(663,1121502422705299632),(664,560805447551327495981420038560181316354080),(691,41875590779867242952022882086170591264),(698,511826555561595491127575596423879850655825),(703,77380587377136758250971296),(704,12483125291),(717,1842038771873669164),(718,42540407629082864770818877702823813276),(720,1139547611231748280),(722,15643415500136571977790),(726,1139531664823034029),(756,213856219643910),(757,1112517763774480555),(758,213310893555784),(759,222652312666118),(760,213308745809960),(761,224853617901608),(762,1581151),(763,309521584070553927758970847288),(764,13872528070710124806169),(765,2596440616365724295151674192281632),(766,3547451),(767,28319961976125162043321037825025734241869329907734),(768,1949777),(769,3514649),(770,3514653),(771,12282159128),(772,216057524879400),(773,220455571390504),(774,37480722275684918531293224),(775,179775788908616),(776,15938563405315924803646),(777,9445872510051651403959),(778,15680227917992938979370),(779,162183602864200),(780,32038674276311596202786826),(782,316945897915443724627462062094),(785,11179303434298860486718),(787,3547439),(788,9445858999252769628350),(789,837753100084912186),(790,114852565094406981922816029),(791,3383607),(793,9445746381771073093816),(796,3547447),(797,1094475326778867880),(798,1139547611231649980),(799,3350841),(800,8634112159971199967296),(801,7084382990303103352984),(805,13872496542762679066649),(806,1121530463808970936),(807,1657391190910009385),(810,36574175471422335386845216),(811,11843372707404541722672),(813,3547457),(814,3187043),(815,3099395317538511470598),(816,3187015),(817,218258695880776),(818,3318087),(819,222656742391880),(820,224306009833544),(821,3318099),(822,6287839166346612529866238339768342),(823,11806479192865622130736),(824,136905372803239),(825,9335169527061300125869),(826,1540284404378034201),(827,11437526296992653131814),(828,3383639),(830,292187096760756198360211439630),(832,3514711),(834,3383643),(835,284754017687061764280986869785),(837,3514715),(838,37783101309053561691414554),(843,348491019459837342393953979372319844786320),(844,111228259602855062919766096),(846,309520677191744295699076333600),(849,299615645461936823979594932241),(850,15705358447),(851,3449191),(852,3481959),(856,3383659),(857,3416427),(862,15053101672080754696236),(863,132506252411040),(865,37783101309053563100954672),(866,309521583996834513706558095408),(867,3481969),(868,3481963),(869,986392782737481870),(871,13688047119174080364604),(872,1414189110893436978),(873,3449203),(876,11585118278274758623261),(878,9335174003719671251113),(881,15973072977),(882,864793390217691179),(885,792320313167227029267520159773),(886,14056963983500848717912),(888,11437499272096421175334),(889,2596457949944826978045973163114558),(893,2596440616365613484066348724518944),(894,3383667),(895,15200693646216236204092),(896,15495841547546895564862),(897,36573880323514957748928556),(898,12655042960195624615998),(899,11843386220952404344894),(936,702645111263797276),(947,9445602263833748349104),(980,480520577804869152488502464714038332555327),(991,9187586568371209437337),(1004,1008885488952279089),(1005,131954281414705),(1006,309520677302469797786337919024),(1007,16108011631),(1008,3383655),(1009,9335178534260957520045),(1010,2941231),(1011,9150621011627119288416),(1012,9150621011629736509529),(1013,8486340029205837258813),(1014,9150666047626010296409),(1015,3449209),(1016,96718234961208694821560337),(1017,3383599),(1018,9261351020068693541037),(1019,21270102396309607517792518952217673760),(1020,38690090862203210626949145),(1021,13872496542763753201752),(1022,15237587130514961842238),(1023,38690090808142421100380185),(1024,2596448046424512694996076985827384),(1025,2596440616365724295151674729152544),(1026,2596440616365724295149475169026080),(1027,36574286196931022469922886),(1028,3383611),(1029,8855473062466563088465),(1030,316947410622438425180156444710),(1031,1117027963626176743),(1032,102266998014131),(1033,1139547610694869182),(1034,91277958128505568962674730),(1035,37783101309046964621803534),(1036,13614192556444741877798),(1037,1441214007528063008),(1038,8855419025868775497821),(1039,15790989452726248390718),(1040,131957100691567),(1041,16644882551),(1042,16644489335),(1043,1153060605781188753),(1044,1237087),(1045,316948317427443049505212481562),(1046,63145348290971402350547985950191345693),(1047,124826313759667769133744187),(1048,14020088512500382261301),(1049,1824026575072108616),(1050,9445872513900344615083),(1051,2596309380213084992756451431940122),(1052,123708011364494),(1053,1139543212648366288),(1054,1917039),(1055,1139548160853393643),(1056,106115288629401),(1057,8966153550553824026801),(1058,76473708734137883092770989),(1059,106113610760342),(1060,9298010295746184970396),(1061,96718788228420168709439520),(1062,3514721),(1063,2892097),(1064,309514329630138468605683433504),(1065,77380144655278989154525344),(1066,3449143),(1067,3121473),(1068,316941969902793790644325449754),(1069,2842939),(1070,3416379),(1071,14056842373115293614106),(1072,9298280542513239957673),(1073,96718788444595699803717664),(1074,3099395317540793450536),(1075,77380550695343632445587616),(1076,76473782453560183721664672),(1077,3481903),(1078,1835103),(1079,1843345),(1080,2454463750953219159591777212825625),(1081,5192891140180734902612145372135568),(1082,3449175),(1083,1117019163908300858),(1084,11437499272096421175318),(1085,4722830405312002261006),(1086,1035947768780996691),(1087,36574064750412851428327456),(1088,3416445),(1089,8523238036351483216022),(1090,9150593955393597546551),(1091,136354475204704),(1092,9335178536459779711166),(1093,76473745663671870363721880),(1094,9187564044323611140274),(1095,1967626492090138453476072975892512),(1096,12550627418),(1097,133053792837696),(1099,9335160517661948387518),(1100,3416411),(1101,2842967),(1102,127243796441494256620191782),(1103,138555109933185),(1104,136355549806721),(1105,1117015865105063990),(1106,2941271),(1107,77380587593311190034784416),(1108,1134992872366907451),(1109,1130532711971840064),(1110,8634085096041432768608),(1111,13651113095329869160503),(1112,41875103907923088516607593784292130848),(1113,138005152481459),(1115,16108044399),(1116,128657893744736),(1117,1135030266030686301),(1118,3911169165215450349574),(1119,1116994424628682904),(1120,11806492703664302718993),(1121,9445818464103182475369),(1122,633901471333153051284107296940),(1123,5192920853161189796093568453279913),(1124,309520072064607570598071566368),(1125,1035947773277192231),(1126,112132592644706963880214608),(1127,633901471628336989659062911192),(1128,112132223480112218322124822),(1129,2596448046424291307045594706985016),(1130,9224227823600730022042),(1131,348490520938417400303521834833269817311280),(1132,2393596698779956380774731251761166),(1133,11474370243894031204366),(1134,17833685210871661313736710),(1135,1918659564040838266886),(1136,102264178425872),(1137,108203214782563297027211319),(1138,3416435),(1139,91277958146519967740510222),(1140,7010591510956446474279),(1141,2941243),(1142,14020628948305098670140),(1143,111830250545372059864285234),(1144,77380439803184168842993824),(1145,1116992773347090489),(1146,13577348635934797389872),(1147,13872496536165609381943),(1148,5192920853159529390969101281992860),(1149,1117021362931564587),(1150,134706416238771),(1151,792320315233275877971072516128),(1152,9445872513898733543485),(1153,1139544862318485724),(1154,136352327213111),(1155,9335169529810549293227),(1156,76473782552654219132223667),(1157,9445872513896586059869),(1158,11585073225236054728730),(1159,1053968763755880487),(1160,77380144655278989490184361),(1161,38689980141206370246942770),(1162,130857386713127),(1163,1008889885857603607),(1164,132506252443864),(1165,130857387212905),(1166,77380587633871626241056955),(1167,131401303728177),(1168,131951059542065),(1169,14020088508102268911676),(1170,13577366650333239574576),(1171,77380440041889242476322985),(1172,7464243680950084947617844184875047),(1173,9298275989428407902297),(1174,138554573152475),(1175,16175186145),(1176,1974497),(1177,130857723322555),(1178,15435489319),(1179,1785951),(1180,74357424264358147099254934),(1181,9076834016645281628310),(1182,9445602264933125718176),(1183,5192910935131994583077511188709528),(1184,1094477526070509718),(1185,9187568552321285021865),(1186,74357424264358697190703272),(1188,9445602264933327020192),(1189,1076466426163077280),(1190,106389641527148872540094481),(1191,9445854497302812229801),(1192,1126035163081826487),(1193,16308986039),(1194,309521584070634995852476137528),(1195,2596440616365613605679483058634778),(1196,309520677191744295698673778750),(1197,9224358429639392583858),(1198,113648066997780350145314904),(1199,1523775),(1200,13577348635934461796369),(1201,9335106448075993268378),(1202,77380550699847784580579536),(1203,9445859000902036709559),(1204,1153055111243063479),(1205,62870636630567371377090700),(1206,15436488871),(1207,139101174431901),(1208,15348267594957219151934),(1209,21270183525946208735744790596692475933),(1210,32341053341204886998794254),(1211,2596457946921626782605488307961888),(1212,1139545961628442811),(1213,9224241334949502075034),(1214,1126035162947657918),(1215,131956429430927),(1216,316948317427443048954852622362),(1217,2596440616365613470552250971996182),(1218,316949224121807761576336703513),(1219,111228886720091576758796392),(1220,2393596709359459421606416933699609),(1221,1139540462862344379),(1222,9445602264931715457073),(1223,1153027619291472025),(1224,91282533493058972573630478),(1226,633900564823282805945486737575),(1227,63143522713210535262407215004749889596),(1228,1135044561695850739),(1229,1126006022265520285),(1230,12685099179),(1231,9335178533710866383036),(1232,1121528814205984976),(1233,11806425149669825052697),(1234,1121530462130938039),(1235,74355948497810652570984617),(1236,137453719216155),(1237,1153054010859290784),(1238,130870942632534542473691168),(1239,9445602264933595349049),(1240,316950433268988321034756644893),(1241,77380587633873826741059804),(1243,9445858996503520460983),(1244,9445858998152787902647),(1245,200666509836360),(1246,916111296663022635073577566279),(1247,1949711),(1248,1153045214430232657),(1249,136905372844263),(1250,137454793089194),(1251,633897842784590576046266646672),(1252,1085473625619144864),(1253,633898146491870578942523408544),(1254,66497856865312223794495628),(1255,5192891137762883263382336126001296),(1256,129359785610246975551946814),(1257,37480832969660159670714408),(1258,96718530118121073832067097),(1259,114852675792886373922201692),(1260,8892199942722308800657),(1261,1058452027854921882),(1262,222108463186019),(1263,36271648864101102147436584),(1264,2596457949339663019897467078934560),(1265,940910601112829854800663224417),(1266,4464621024277013389344),(1267,1139516821147566234),(1268,9335160519312491110590),(1269,75566792805832744594915482),(1270,124524082079557739037982752),(1271,309520677191730770604596789280),(1272,15704924331),(1273,1135039063466533051),(1274,123707608768654),(1275,1094477526137757862),(1276,316948317427443050603985846310),(1277,8892199942722040340625),(1278,76473745663680668939780263),(1279,104464343318543),(1280,9445854497302811967577),(1281,9445872511700717854910),(1282,9445859002551103185086),(1283,623997044508990752146509455540),(1284,9224493568418096439486),(1285,9187347847900856320153),(1286,792320315380849830561017430048),(1287,34456378341592113233592347),(1288,9445872505652396908717),(1289,619043166665386350070759588010),(1290,2596440618179777179421165010698302),(1291,134706416558269),(1292,124524082295756912652320816),(1293,9445840982105279389879),(1294,9445818464103182442577),(1295,77380587633871627382128813),(1296,2292184663456931943283922103959569),(1297,9445602263284059603117),(1298,623996742166850859006451703976),(1299,104464141992081),(1300,1139516821281865896),(1301,104464343318673),(1302,2292184664665857762898551278665745),(1303,846849518679389720549138251848),(1304,14020088512500852293692),(1305,5111781311528574073260272069312606),(1306,33617392492958295201957809074111285940052703428716),(1307,1121502422705299616),(1308,297140974715045566830726447156),(1309,103916332564659),(1310,1153027620096835741),(1311,130857655820397),(1312,623997042553401668412990955689),(1313,12215263399),(1314,343045836833073090676658953017241970868256),(1315,2596440616365613484064698651639837),(1316,71949455215093902199993385491208994858),(1318,16510681319),(1319,77380440041898040716959913),(1320,633901773896676373164606324913),(1321,633901471628336989658525663412),(1322,1153056760846442686),(1323,1925262),(1324,132506252443793),(1325,855784545253007502),(1326,1153055111042097342),(1327,104464343285905),(1328,37783396502006285545832488),(1329,9445854489604351525047),(1330,292188005484460928469742092320),(1331,114852675792881974466011165),(1332,14020088509750865256508),(1333,96718677800160054565314592),(1334,213309618290737),(1335,13429788193594314203180),(1336,222105711312945),(1337,16712081639),(1338,16779010235),(1339,9224227823600461496474),(1340,316941969865886788396133883930),(1341,77380587633871626240958643),(1342,120409141239978),(1343,2023632),(1344,13651108582384392953911),(1346,1139546510176166061),(1347,136905506644149),(1348,9445602264933327044753),(1349,1153056760309440702),(1350,792357796103220073476047437872),(1351,135255904018614),(1353,1053965470590042155),(1354,77380329347918399785484384),(1355,1139548159376335002),(1356,1153060609338466494),(1357,1139545961830113470),(1358,3800263490556664102922),(1359,633901773896676364367439560860),(1360,111829918476951087208980562),(1361,1080966174814453809),(1362,13356005721448725102651),(1363,1153056760309203131),(1364,15385116046009188368434),(1365,1139544861982597307),(1366,69520245219352135872086166),(1368,137455128633530),(1371,1139516821147680944),(1372,11806479192865621934097),(1373,16980336797),(1374,1035951071812124711),(1375,132507124244622),(1376,16175186065),(1377,77378373754335464216854673),(1378,16779141306),(1380,1153058960272375991),(1381,1139548161390330099),(1382,16980582643),(1383,855786744276295830),(1384,137455665578227),(1385,2454451369740175590262812298125329),(1386,986392784549593258),(1388,299616249703458678611739148314),(1389,316947410253454002462004609050),(1390,1491007),(1391,57430913249739798547349658),(1392,77380587624863328481271981),(1393,12886425663),(1395,9224227823600730022058),(1396,5132068672890537999102376794235050),(1397,1139544862184259755),(1398,1135026963334570077),(1399,1013414380031885454),(1400,34156139337730742043279377),(1401,284755528844466890803396190234),(1402,9150287705671201398812),(1403,9150566928848098377817),(1404,299615645461932319828600889361),(1405,8265123232005697019962),(1406,9335137998015349260457),(1407,4206317070397085155368),(1408,316950432567998533785643909146),(1410,619043166665386350070960930970),(1411,119858981978175),(1412,123157516910655),(1413,623991297499098549949783703596),(1417,131953610063935),(1418,1139547611231781052),(1419,8486321992267675230262),(1420,14698373274),(1421,100065222320144),(1422,77378373754335464955224224),(1423,58337607614448571136606362),(1424,9187347847900856393888),(1425,633901773896676373164606324908),(1426,1153045210403151961),(1427,1630362445917470779),(1428,36574286196931022201487422),(1429,348491019459827438268807662486299233149108),(1430,13577380161131920359472),(1432,13577348635934797389889),(1433,76171514199768713148104873),(1434,1153058959869665470),(1436,9445854489604351516841),(1437,77380587633871627650687164),(1439,1153058960070992062),(1440,1153054011328954544),(1441,9187564022332975931565),(1442,1153045214162190529),(1443,9224241334398806737050),(1444,1116994972370542650),(1445,16644243545),(1446,15237587128865694400574),(1447,123155503849561),(1448,136354475475033),(1449,77378373754333265394999456),(1450,1053965468308422745),(1451,609139646351094299023111520422),(1452,75869024256231153060970662),(1453,137455665569970),(1454,32946327979816186408239144),(1455,9187491964739139371161),(1456,77380329298378803482132569),(1457,316947410253449497211163639837),(1458,886400735683257500131486654502),(1460,185598105165816102596048117425965829129604320673095728),(1461,123708011397262),(1462,74962477695186041887326374),(1463,9298276032309361516649),(1464,8043428987816261165072),(1467,9445840984854260048062),(1468,855784545253015705),(1469,621519046707045605875471753385),(1470,77380440041898038904946869),(1472,9150675058121249792105),(1474,103372086810108639601950742),(1476,9224425985283003441333),(1477,9335137998014611202235),(1481,1139516821147631786),(1485,842273747646120104),(1486,9298249016208954138736),(1487,62478746433753490595119764931848126520),(1489,9445872510601272983739),(1490,633901773822880387468403105972),(1492,12618117945200270843926),(1493,633901773675297426579960324268),(1494,42540427928838440158665487058615042220),(1495,1135041808822624435),(1496,42540427928838440158665487058615042225),(1497,609123930167856348504951930995),(1498,15237555603667027173398),(1501,309521584070634995852744572988),(1503,138005421367527),(1505,9445827471306397302967),(1506,76171551102239317522047154),(1507,1121502422503948460),(1508,136902151184556),(1509,123159933321309),(1511,1837537373954220104),(1512,85771571437601),(1513,104466155282577),(1514,869296445190406312),(1516,309520677302469799986300674090),(1517,9445602264933125562521),(1519,14314948153214964662301),(1520,11806479219254303875128),(1521,747783792926841821803441422374),(1523,503638508511104933169824711686965493596200),(1525,9445840984854260048065),(1526,91277957943856334503256102),(1528,42540407648905925585199459272481988775),(1529,9445872513899807842485),(1530,111829992263927382047080498),(1531,130872972202272996790329392),(1532,9076653872110431019174),(1534,37783285803516996465680416),(1535,15237573616967099367483),(1536,9150404801458388541468),(1538,16644980855),(1540,4746653337455847885587865101910048),(1541,1540364119575298070),(1542,3911088090530378743835),(1544,15237587128865493073982),(1548,1080987064529297504),(1551,41210976791878306362948252825738289184),(1552,1572927),(1553,3925274199448832476061571356377676980207419424),(1554,9298239962829606625341),(1555,73148535338233315013877929),(1556,56831352566439494956843066013600325705),(1557,29233400494012458415323786517453015223477907750926),(1560,91277957943856334503256078),(1561,316947410733078338533331492890),(1564,2596440616365613484066348724584480),(1565,16242229367),(1567,633901471333153051284107403440),(1569,77380440041904089104580789),(1571,9445602264933595545753),(1572,98967926169768),(1573,126456051982451),(1574,886400735683257500131486654519),(1575,1085473625149415596),(1576,42540427928838439937119910039152631980),(1577,8633945489401927565418),(1578,2596448046424512694997726655922232),(1579,62478746433754701144252858047463768120),(1580,1117012566570098778),(1581,777502516148493557006649753720),(1582,138554572284001),(1583,1080992565912535083),(1584,9076653869361651826841),(1585,131953543487632),(1586,13355960682703672369211),(1587,1966191),(1588,9335137974922652352681),(1589,9335137974922853679277),(1591,9150422813660022513722),(1592,85768416796697),(1593,85772108308513),(1594,9298275991627162722397),(1596,1134990677303369817),(1598,1035911484024823897),(1600,8855139800492855271457),(1601,609139646351107810921572393126),(1603,7121285486748886106257),(1607,8892199942722308776081),(1608,16980517099),(1610,1153050712726790327),(1611,1153058959064023223),(1612,9076892591481473736894),(1614,136355684073591),(1615,41875712504042074306602112271711191096),(1616,348491019459837342393953970365120791371944),(1617,1135035761441079339),(1623,21270102396308701303083687392942997560),(1625,5192905994554511962466671773802674),(1627,42041886295828921573487399003636564151),(1628,626472015937594205542758580374),(1629,9445854491254625886398),(1630,76171219038350535688724649),(1631,869298644012302493),(1634,1080994214576455824),(1635,139103993290938),(1636,139104933011639),(1637,2596428236965589709277856065126417),(1638,633901471591429984662293274807),(1639,61149356153906950567452909233089814576),(1640,79172421296209),(1641,2031735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577719,get4 s2577719 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577719 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12841a384630e35 0x3341034413894a 0x5407285651176 0x81e10d83d3001e) (w 0x1a5436384130f31 0x104e45b83dd098a 0x104c1bc85031349 0x220c0e68a230322)) (q (w 0x1a5c21082070442 0x3bc06682d30772 0x542b185af0b4e 0x86c2b288bb0092) (w 0xe2c1e980e5001e 0xd6c1e98a44840f 0x39406683a5116e 0x3ac5a8822701de))) (q (q (w 0x12400a824f180a 0x86e10383d3001e 0x77c38f81fd0e41 0x22dc2ba83e3033e) (w 0x1a4c3f786950d8e 0x30141ad823b0392 0x19e41e98b51116e 0x325c34786fd0d0a)) (q (w 0x27445d8c230f52 0x22dc602835b03f6 0xb4c10d83d316a2 0x3ac07780e5019a) (w 0xf4c0078049002a 0x81c12782f9044e 0xa044ed8b9a8393 0x115c1ad41df85a6)))) (q (q (q (w 0x77c04e81fd9176 0x3340e48c950fbe 0x92c11380ef01ca 0x3ac5a882f105f2) (w 0x54103824f180a 0x7261e9800f0092 0x1cdc3e78b9d0bf1 0x159445b81fc83bf)) (q (w 0x2d4460281c90ac6 0x541038227049e 0x33407280ef01d6 0x56024800f07a6) (w 0x72606280710421 0x81e1e981fd9176 0x12445b83951845 0x8441bf879c8423))) (q (q (w 0xbec4f8897a8423 0x84210dc0970556 0x3c10d8a7517a2 0xa9c5bd4211802a) (w 0x169c17f8303138e 0x21cc181423b85a6 0xbe629085df0d2e 0x3c169823b0422)) (q (w 0x722108c0150092 0x2b6437941c987a6 0x1e7c3cd846309ce 0x22443ce87970f32) (w 0xd6e60281c90112 0xe2e0628c710c0d 0x1e6c4f1835910bd 0xe2c04488910f3a))))) (q (q (q (q (w 0x86c53a88bb06b6 0x86e45b83d305a6 0x9dc155838b03f9 0x86c2d3856505fe) (w 0x4320fec3d305a6 0xc0c10dc2a71482 0x321c0fe85df146e 0x12400782d30422)) (q (w 0x2b6409141fd802a 0x1e643cf879b0906 0x22460288910f3a 0x22ec103879d06fe) (w 0x3c1e982d30247 0xbfa103c0150092 0x81a108c2ab05ea 0x1241088bd105f2))) (q (q (w 0x540fe856314ea 0x200a103c2d3001e 0x1e6c241837f15b2 0x224448879d0f32) (w 0x1e520e4cc050392 0x1a2444187ef0ff6 0xd6406883970c0e 0x1e6c3a2837f09ce)) (q (w 0x22443ce87990f3e 0x22ec0e4838b0112 0x2904650427787a6 0x14842ef8a050606) (w 0x29d41038c8704ee 0xb4c0fe85630422 0x7f600a8049001e 0x81e2af85251331)))) (q (q (q (w 0x7f6007895303f9 0x48e06a83d30245 0x84c58f81750365 0x25c15580c500c2) (w 0x934123824b05a6 0x8462b28a7482eb 0x93c02481750245 0x5410881fd049a)) (q (w 0xd6a091c2d3001e 0x8441e988bb18e6 0x84c01e8b1e84ef 0xaac06380c500c2) (w 0x22dc0918277012e 0x54024800f05a6 0x7f4126824f048e 0x22ec63981c8807b))) (q (q (w 0x934127804907a6 0xb4c007821103fa 0x84c0624049802a 0x158c02480971336) (w 0x5400782d3007a 0x74c5e2401583fa 0x7f400a803d8abe 0x2b4c3cc400f801e)) (q (w 0x5639687130f3a 0x32540d684610fbe 0x7346288b9b174a 0xb4c4f3828102d6) (w 0x3c2ac85d9055a 0x126075819101de 0x2e245d2817718a1 0x48e2ac82ad0bb2)))))) (q (q (q (q (q (w 0x72638a83af0e15 0x1f7c5d284610029 0x24ca00ac19118c6 0x16d400a81fd88e2) (w 0x48c4228c951972 0x176415680490172 0x3c55b80eb01de 0x1261c68a62802b)) (q (w 0x3ac04f810d0276 0x15642ec8ac9156e 0x5dc1e3858c813f 0x27c05c809d1972) (w 0x54290801118c6 0xab42ec83d3156e 0x3bc072800f0ab2 0x27e0b8810c802b))) (q (q (w 0x22445e58adb0f35 0x1c8213bc08907a6 0xbd638f871515b2 0x1f343d38af30e9d) (w 0x1c2c1d782f485f3 0xbd617c8af10e2a 0xa8c17cc34716e1 0xd6e4018805103a)) (q (w 0x25e423a847d05ea 0x25ec10a8b9b0112 0x118404f827f14fa 0x93c5d28b51180a) (w 0x3ac00a824b048e 0xb4c06680e501de 0x15642ec82ad07a6 0x21140864015801e)))) (q (q (q (w 0x28dc091824b048e 0xab400a82ff0602 0x5600785d905a6 0x1db2091c09114f1) (w 0x1e443cd874516c6 0x39406683a505eb 0x541e980eb16a2 0xee62218a4c872b)) (q (w 0xcd21f1c489183d 0x155c17a4413817a 0x3940668015072a 0x3c1e980eb16a2) (w 0x67c2118a20872b 0x1ddc3b9877b0e1e 0x1dec4b0870e88af 0xb3436387770ee6))) (q (q (w 0x12a61ee88030d2a 0x280a262c5570749 0x149c4f445058a4e 0xf8e23e86a507c6) (w 0x155c2bac3a7073d 0x301461382f50952 0x325c5564689916e 0x200c2ab83a71212)) (q (w 0x22dc344895f06b6 0x5400785d905a6 0x3bc07280cd180a 0x2e41e980eb16a2) (w 0x331c1ad4395872a 0x301400a895f0d2b 0x2d4407780e5019a 0x3c1ca83d301d6))))) (q (q (q (q (w 0x11f44db87de8d2f 0xb4c1ca85550d2e 0x1f4a1cac00f0bb2 0x315462b8b2707ea) (w 0x115c40584e508c2 0x155c64b858b0b1a 0xd6c1d387ef0d66 0x200c3808971100a)) (q (w 0x176416988b712be 0x3346028015001e 0x3ac5a880ef01ca 0xe54178822707a6) (w 0xb342418694872b 0x3c1ca876d0f32 0x3940668c05002a 0xf4c0758b5101de))) (q (q (w 0x39406682f4872b 0x541e980eb16a2 0xb342ba88028d2b 0x301434a85570eda) (w 0xf4c0758b51019a 0x32441f1800f002a 0xb4c06680e5072a 0x6ac3444395801e)) (q (w 0x1764181896f002a 0xf8e007839505a6 0x53406380890865 0x271c3b68797005e) (w 0x22dc00a8c0507c6 0xb4c2ec82ff050e 0x4e21f1c00f072a 0xc0c1bc8b5100e2)))) (q (q (q (w 0x2fdc308413985a6 0x1db43cb8071059a 0x64409c83e318e6 0xf4c169896f0606) (w 0xe54602800f0bb2 0x1e621f1c8b7002a 0x14042c7468999a2 0x1a5e34488048d2b)) (q (w 0x209a35ac8b712be 0x131c13746f38bb2 0x17f43598b270112 0x25c44028499018e) (w 0x234c0a6802f0c22 0x1e6c3cb82cd18aa 0x1ad43cc876d0f3a 0xf4c5a888b7180a))) (q (q (w 0x1c3c06d87288933 0xe9c34483d88d6b 0xb343fe868f0d2a 0xafc1808cc50d6a) (w 0x22dc2ec82d301aa 0x1a24379810c8d13 0x91c1268b510932 0xb4c1f182270496)) (q (w 0x301400a800f07a6 0x331c17a43e3872a 0x4e44b7801507c6 0x3c1ca85d907a6) (w 0x634087821c85eb 0x20ac3138029036a 0x1c404486110192 0x31cc1c58483059a))))))) (q (q (q (q (q (q (w 0x64417a87990eda 0x25bc17f8303050e 0x301400a85d905a6 0x21217ac00f072a) (w 0x1e645a88483192e 0x155417a8227049a 0x17641e982d307c6 0xbd66028015001e)) (q (w 0xe2e04489ff0609 0x53430884330c4e 0x1db43cb82cd090e 0xbfc18182870322) (w 0x31943ca43e38bb2 0xac4dc858708c2 0x139435983a70842 0x31544b8880311a6))) (q (q (w 0x1e743cd8797059a 0x2d4411385d90eda 0xbd464883e3049a 0x3c00a8c05072a) (w 0x229a24cc3d305a6 0x118463246898bb2 0x26e42c489d90e32 0x31cc06d802b057e)) (q (w 0x126427286b30842 0x121c62a897111a6 0x1e6c3cb872d059a 0x9345a8876d0f3a) (w 0xbd464883e3044e 0xf4c1698c05072a 0xae00a800f0bb2 0xb4c613838d196d)))) (q (q (q (w 0x3ac127852107a6 0x332c210804885eb 0x22dc1e987770e1e 0xd6c2ab8c968093) (w 0xf8417c881c86b7 0x634312884d07ba 0x125444b83370052 0x124166835b0776)) (q (w 0x22dc07580ef12de 0x6445ab810f0022 0x109408682bd05fa 0x93c290801505ea) (w 0x3c2ec82d30056 0xd1c289871e8093 0x6243f986c1094a 0x10845aa814d13f2))) (q (q (w 0x18ac0af8b61059a 0xaf417e81910092 0xb4c5ab810f021a 0x1764127852107a6) (w 0x4445b80eb01de 0x3c00a802b05ea 0xae463187668093 0x2a6402442f58bb2)) (q (w 0x176416980ef05ea 0x3c01580110a42 0x2d5c097810c8093 0xc0c15c82f9857a) (w 0x93c29082d3146e 0x334024435b8bb2 0x3c00a802b06b6 0x14942a98950802b))))) (q (q (q (q (w 0x176423b858c8057 0x1f12024c1070aa6 0xd6e4898469129a 0xd6c1cac1b509c5) (w 0x1a3c1d38049050e 0x14942a987fd0952 0x11f422b82cd1046 0x3bc1e980eb16a2)) (q (w 0xb4c309802b019a 0x12600780150bb2 0x1221ddc4231995 0x17641698553192e) (w 0xbf2024c015001e 0xd6c0868287027e 0x12a43fe83a70d1e 0x6d422b82cd0bb2))) (q (q (w 0x14942a98823128a 0xac07780cd08fa 0x542ec82d30c26 0xf4c0758b51001e) (w 0xb4c2a98c970092 0x12600780150bb2 0x1c843e7819f09ed 0x163427284610a6e)) (q (w 0xe9c3f786c70b16 0xb3425487010b4a 0xf4c5a8882308ae 0x12411382f1192e) (w 0x3bc066847d0aa6 0x176416986130056 0xae075800f002a 0xb4c292855312f9)))) (q (q (q (w 0xaa024c00f002a 0x3bc007804905ea 0x1764169852514aa 0x3ac445800f002a) (w 0xae007801507a6 0xab428389f10601 0x1a5a09fc5d905a6 0x11f422b82cd1046)) (q (w 0x4fc2ec82d30c26 0x325c00780150056 0x542ec82d30aa6 0x93409c42f1801e) (w 0x6ac5a9413996a2 0xe544c042f585a6 0x2243b68797029a 0x154c411802f018e))) (q (q (w 0x15fa1adc47d0a4a 0xe562ec82d3048e 0x271c06a812f18c1 0x1764169896f0606) (w 0x11f4411808481ab 0xbc406a8c97044e 0x14942a983d30272 0x4fc2ec82d30c26)) (q (w 0x35600780150056 0x35209cc2d310a5 0x325c1ad40498092 0x4fc02486130aa6) (w 0xac2ec82d3002a 0x542928a55001e 0x332400785d905a6 0x1ec2007c00f002a)))))) (q (q (q (q (q (w 0x3c3c9401588c6 0x29fa024c0f30057 0x9041a240d58672 0x128425284f109de) (w 0x1e4a09fc5330a72 0x2394223424181e6 0xffc26642f19132 0x1bf43f783730a66)) (q (w 0xd6437786f50cf2 0x22e464c87b2868b 0x60c206435b8906 0x22da0c1c3f5089a) (w 0x1ff21f1c7df0a0a 0x1b043f086b10306 0x60e241846311ea 0x1e543cb83f507a1))) (q (q (w 0x19455387911696 0xffe10f8223036a 0x22043a6862d0f49 0x1fec21186e10306) (w 0xd14518444789ce 0x111c3a787a70766 0x1804361434589ce 0x1ef43dd87a30766)) (q (w 0x60a1a2c3450e96 0x1cdc39a81838846 0x1e741a283830e66 0xffc2da89f30b6a) (w 0x644602879b050e 0xaac097879f0422 0xb4c17f8303138e 0xd16024802b0bca)))) (q (q (q (w 0x1e545a586c50f39 0x64411387970f32 0x12401585e50602 0x25521ffc2d3068a) (w 0x1e441c183b30bee 0xa1c39687450f3a 0x16bc10a827e888f 0x85455383fe842b)) (q (w 0x111c18081b302d6 0x17943ef82d30422 0x5d412582270056 0x1e7c3cd8049068a) (w 0x179416989ce82eb 0xb4c11d8c96842b 0xe3c1f9423b8bca 0x8ec12583b8868b))) (q (q (w 0xac10a81750a4e 0x60c3cb41758092 0x2ed43b741838f2a 0x28c416686ef0e52) (w 0xe3c1f7423b9776 0x2ea416687048773 0x8ec39e877d0f5a 0x2bc43583048477)) (q (w 0x1de43ea87cd0f8e 0xffc1e0823a87ff 0xe9c05680c70052 0x87451980650772) (w 0x2d642da81d908aa 0x4bc23d82c116ae 0xa1c0c8817318c6 0xb4c17f8303138e))))) (q (q (q (q (w 0xac2f28215180a 0x2b63ef81750092 0xa1c5dd8b2512a9 0x6445518301059a) (w 0x20bc36f421d8bca 0x77e3bb87bd03be 0x3014169821d0305 0x1f7c056822703be)) (q (w 0x28cc024802b042a 0xe0c041418382ea 0x60c39e877d16de 0x89c0ef8c051466) (w 0x8540ba87df015a 0x1162041c0490056 0x60e24981b302d6 0xc04424816d08b1))) (q (q (w 0xb4c43384930306 0x11620c1c24b0bca 0x5ac0efc45d0b62 0xb4c18081b3198a) (w 0x17940418183197e 0x92c0ba80490056 0x234a041c0ad048e 0x1f341c182cd1702)) (q (w 0x20c39c87d30ef2 0x30143ef80ad044e 0x5d4024802b042a 0xb4c61389c68107) (w 0x60e24a8b6c815b 0x89c10a8b4b0101 0x5d404185e5015a 0x432040c0490056)))) (q (q (q (w 0x2b617f8083854e 0x2a4577803f0605 0x17941698071049a 0x5d60488754807f) (w 0x85605786c7035d 0x20401f834b0689 0x206024802b0bca 0x2b210ecb4b0109)) (q (w 0x4a056c2d317aa 0x179409c80a9007e 0x2a623e892e807f 0xd1211dc1390219) (w 0xfc2f283b98692 0xfe01580490102 0x206469895516dd 0x86e0b982d30435))) (q (q (w 0x1484084813b140d 0xac43789c687ff 0xb4c127830307fe 0x111e01f80490bbe) (w 0x7ac0fc888d0a95 0x115e2ef824f0a42 0x115c50384370849 0xc0c10d83ff088e)) (q (w 0x148412785df146e 0xfe02482d3007e 0xce4594852d0949 0x2d2c04287990f2a) (w 0x1ff4360879d068a 0x16144e084a2868b 0x1041f843ff88c2 0xa8403283a71072)))))))) (q (q (q (q (q (q (q (w 0x26ca020c3591752 0x26ca223c557077e 0xe9c0a687970aaa 0xd6404882a10866) (w 0x22641ff84470f22 0x120c3fe89710d82 0x1e6c3cc8745059a 0xafc0c8802b0eda)) (q (w 0xbfc1818287055a 0x12401f85d905a6 0x2e6c5c9402b980a 0x2e945d88473013e) (w 0xf143a2409f8bb2 0x139402084b107ff 0x274440086810d16 0x1db43c88383059a))) (q (q (w 0x1e740d9879b0e5a 0x257a020cc050bb2 0xc041ca824b013e 0x12c222bc5d905a6) (w 0x115c1a244698a02 0x27c00781910f26 0x92c2ec82d30602 0x93401f8049072a)) (q (w 0x2f8a1a2cc050056 0xd1210bc10f042e 0x1694435821716da 0x29442d785b108ae) (w 0xefc02086730a02 0x3c0c8879308d2 0x17641698301013e 0xfc02483950496)))) (q (q (q (w 0x30140158227049a 0xec4010865e8083 0xe6c03380690866 0xd645d480910542) (w 0x25c444c870110ea 0x14140424021859a 0x843c8844708ee 0x234c400842d09d2)) (q (w 0x1db43a28383059a 0x1e4c3cd87990e5a 0xab415e82bf0f3a 0x9341f18041050e) (w 0x3c169802b044e 0x86602803f0bb2 0x84015c6890475 0xfc1ca85d905a6))) (q (q (w 0xab417c40218092 0x14841278a370606 0xfc2ec83950042 0x1f9a010c04905a6) (w 0x2d44398813f083a 0x1b7c01188870f6e 0xb3405787fd0d8e 0xd6c38b89f70ee2)) (q (w 0x4bc44387b90f66 0x17940c881ab0276 0xbfc17d85ab0bc6 0x12400782d30496) (w 0x2da2011c0210a4a 0xc8430b403f892a 0x534492844f0236 0x2192020c2cd08c6))))) (q (q (q (q (w 0x13bc217842d067e 0x17e409f87dd09e2 0x1ddc5a4870f0eea 0x1b04394877b0efa) (w 0x102033c7fd0dbe 0x10bc211842d09de 0x1b04469880116de 0x21ac4b886b30ffa)) (q (w 0xce43ee40418b4a 0xde41c183f30e7a 0x24a455240698082 0x1a43eb87c108c6) (w 0x1ff4360814d13f2 0x32ba034c9710d66 0x1f2439a87bb0706 0x20c457f406980d2))) (q (q (w 0x27e2318aa50c9e 0xe0c46984210839 0x1b0404f873d092a 0x25c435987fd0dde) (w 0x5344fc810f07fa 0x6bc19f86668237 0x13bc217842d020a 0xe0c2fc88d309e2)) (q (w 0x1f243e5871b0e6a 0x1b040fd8069007e 0xc3201fc7fd0dbe 0xddc33284050622) (w 0x1940168127020a 0xc144fc88d309e2 0x317c1c185f917ee 0x1f4439b871d0f8a)))) (q (q (q (w 0x21ac033803f0f9e 0x169430886df10ea 0x2954016c7fd0e02 0x2f540ad81a712be) (w 0x93401e87930322 0x12418082ff044e 0x3c01085250046 0x22da01fccd305a6)) (q (w 0xfc033c47d1786 0xada01fc02105a6 0xfe01f80210a4a 0x91c093c1a90219) (w 0xfc2f182ff0602 0x8e02482d30046 0xbbc3b68ccd1085 0x1e5a01fc0210046))) (q (q (w 0x1844524813f829a 0xa1c01f82cd035f 0x8c17782d30322 0x295466980210a4a) (w 0xfe010852505a6 0xfc181803d0ed9 0x85e010804905a6 0x1ec45a7811b0081)) (q (w 0xb340fd802d0f6e 0x1ec45a786c4805b 0xb3403487af0f6e 0x85419c896a8083) (w 0x1cd42fc84f109de 0x1bbc36f86c1013e 0xb344b886b30ffa 0x3de07b8c5a80d3)))))) (q (q (q (q (q (w 0x10602083fd00d1 0x328c034c38b04d9 0x10407b411b8f96 0x130400781fb005a) (w 0x5e40ad82270a4a 0x92c5ea82bb0236 0x25c442e85a510d6 0x8401e8217059a)) (q (w 0xa1c01f8303049a 0xb616980490046 0xb43e28c5f00d1 0x21ac4b8885d050e) (w 0xf410b82cd0b4a 0x124169803f0606 0x283a016c0210046 0x244c0a6826d1062))) (q (q (w 0x1ff4377879708c6 0x106166897110ba 0x244c13681e1141d 0x1f2c651873d0bf2) (w 0x6640ca879d0082 0x89c14384c103f6 0x21743fe86df049a 0xc0c01e82cd12e2)) (q (w 0x84011804905a6 0xfc10b802d0f32 0x14941698a5519a6 0x8416980670042) (w 0xb60108525056e 0x178c09c8a250ed9 0xf6010802d0092 0xa1c0108525035d)))) (q (q (q (w 0xb4c1818191059a 0x32640118cd30092 0xb42f182d30a4a 0x2662011c03d0042) (w 0xee43c9403d8b62 0xb402485e3001e 0x326441e8023049a 0x8429282d3005a)) (q (w 0x1db448987968047 0x2dc0da82ad050e 0xbfc0108303025e 0xb4c01185d90496) (w 0x325c411402d8092 0x17641698553005a 0xc02016c0210046 0xb4c15685071892))) (q (q (w 0x87201fc3950bb2 0xb401f822708fa 0xbfc12680210c26 0x12401185d905a6) (w 0x842a982d3192e 0x28a466980230bb2 0x8c0248395005a 0x1d2c04887a2805b)) (q (w 0xb42928a54807f 0x8c01085d905a6 0x8c2ec83950056 0x1dc2010c04905a6) (w 0x2045c0402386fe 0xb4c488402b91a6 0xae0158c9e805b 0x2082020c481195d))))) (q (q (q (q (w 0x1f0a024c47d1786 0x12143b9406789ea 0x1f643d940698eea 0x1ef40cf87188103) (w 0x3de57a8748816f 0x167208dc40113f1 0x56e16981090496 0x1dca0d7c9a71289)) (q (w 0x1eca10ac7770902 0x1dea10bc7cf06fe 0x8461040238046 0x1cb411f86548477) (w 0x9363ca877f0f32 0xade1e98b510042 0xaee3bf823f0e59 0xf4c5a888230056))) (q (q (w 0xbbe11d87df0042 0x250213bc09704ed 0x74c16b85251272 0x87615d821c85f3) (w 0xbe430380dd0efd 0x124411821c8577 0xaec1e985e705b6 0x12601082b705de)) (q (w 0x1e6c3ca805b0f3d 0x1bea02dc7990476 0x2f3c419829b14e2 0xdfc02d421d9006) (w 0x16c03882f880b7 0xb6c5bc429b8092 0x50c2ad89c48577 0x118423181890f0e)))) (q (q (q (w 0x21ac32781130332 0x142c05782430d8e 0x6663c2878f0ed6 0x2ff42b78b310ee5) (w 0x299440186c100ce 0x664260850d0ffa 0x19e0fd802100ea 0x23d4252834114c1)) (q (w 0x1ff436084231652 0xbc16d8a5a8487 0x10411e82430e46 0x33406f87950a16) (w 0x1d40cc819d00ce 0x2b8c3ef81fb0042 0x84024829b00b6 0xf32024c37f0f32))) (q (q (w 0x843bf405b875e 0xadc06e872c80cf 0xeec389419980ce 0x1f7c5bc80e90f2a) (w 0x9da121c19905ae 0x90c04e807105f2 0x2de2121c37f0332 0x90c066819905ae)) (q (w 0xa6e04b87448333 0x19c12180d70332 0x8e45ae41998f32 0x206c598833b047a) (w 0x299432886c10a62 0x90e285819d0ffa 0xe1427a84e91651 0x67418483410486))))))) (q (q (q (q (q (q (w 0x1f7c02487950ad2 0x1cb2024c23b00ce 0x12406680dd0576 0x16d41af406780ce) (w 0xade16d80c88487 0x23840c688e904d5 0x89c17086270bfa 0x67428580410c22)) (q (w 0xadc3ca802901be 0x181c066808905b6 0x1243ef837f01ba 0x8ec0cc80670efe) (w 0x1c0a020c7990042 0x275411b88d30516 0x142c3fe8651047e 0x106020879c8093))) (q (q (w 0x2302033c0e116f1 0x1e7a0ccc2c90e0e 0x327411bc37f0d3a 0xbbe1ac8bf48577) (w 0x1e5c3cd81b50f2a 0x1b4c16b82bb12c6 0xaee64e823b0e02 0xaec24581fd046d)) (q (w 0x40c11d8c9d0082 0xbb40b182e8846f 0x19441d587d51616 0x200c34e88d31002) (w 0x2a6c103423b8ffa 0xa140b68157040f 0x14942af81d30502 0x1e4416b8041046e)))) (q (q (q (w 0xa162478336846f 0x1cf215dc5d50c25 0x1df445d804900ce 0xea41bf83d30f1e) (w 0xb6c03340498756 0x240c4ae883a80cf 0x7cc3f783a70672 0x302a0f9c7011006)) (q (w 0x207c340822500ca 0xf8406a86a515c6 0x1a9464e87fd0d1e 0xb6c010823715c6) (w 0x1243e140d586fe 0x123c15d404995c6 0x1a7434783dd0092 0xb6c3528ae30ffa))) (q (q (w 0x8411b80d50082 0x30c2024c50d06fe 0x199c53885f30052 0x8e411e83350cd2) (w 0x1e3c1b9823b061e 0xeac19c87d50efa 0x1a7434086270752 0x207c3088803100a)) (q (w 0x32441bf856706fe 0x8411b8ae3193a 0x104024848b088a 0x3542ad8ab081ab) (w 0x12611b80410092 0x7640f781eb0b1d 0x8ee247832e81ab 0xc3640282fb8672))))) (q (q (q (q (w 0xb343d1850b0912 0x124020837f0ede 0x19ac6144049846e 0x29ac0cb8a71043a) (w 0x201440189ef076a 0x1a043fe865106fe 0x46a10ec2cd103e 0x31542998b2705be)) (q (w 0x162c4cf84e508c2 0x1ff436f837f050e 0x142c24489710d66 0x46e0a685d5059a) (w 0x8e411e8193141d 0x30e437d891304da 0x7cc3d2814d0236 0xe9c10e87ad0aa6))) (q (q (w 0x122430888030bfa 0x13043b782cd0a16 0x1e8c3c081fb06fe 0x1ff4328808683e7) (w 0x8de27389e0810f 0x12219acb190091 0xe9c1d0433f874a 0xcfc2b086a51006)) (q (w 0xcd45718c9d0092 0x110219ac37f0042 0x7bc53d433f88c2 0xcd42ae83a4868b) (w 0x308460440498092 0x841bf87910f3e 0x25cc3a24335993a 0x257c04c879f0d4a)))) (q (q (q (w 0x12419a837f013a 0xd645804335993a 0x2243c8879b0f3e 0x8da1adc04906fe) (w 0x1dfc14f83bd06fe 0x26c3a2879b0f3e 0x26e024802106b6 0xa3c273857513c1)) (q (w 0x1db43cd879f0efe 0x26c1ad837f0ac2 0x12204dc021066a 0x12404e837f04ee) (w 0x1a94166830c84ef 0x9dc0208c9d0eda 0x10404d8c9106fe 0x53408d84328137))) (q (q (w 0x1e5c3b6877f0f2a 0x9de4a9809a8237 0x1a743cf85530235 0x7cc40183a70112) (w 0x208c1bf8ae30d4a 0x26c02480410042 0x8743bf41f384ee 0x1a941c8879f0eda)) (q (w 0x200c1d3811a843b 0xdfc352855d0112 0x208c13b821d15c6 0x12404d84c103e6) (w 0x81a024c0410042 0x104558852505ae 0x12604d80490ab6 0x26e06f80dd0e11)))))) (q (q (q (q (q (w 0x181c08dc02f056d 0x1dfc06f80dd0e26 0x1260108049019a 0x2a5a0f9c0d70e89) (w 0x1243ce42078aae 0x168c2ca88368093 0xd9c1b5840a843b 0x155c44442778b3e)) (q (w 0x22a410e430d90da 0xcd645486d0843b 0x1c4c10e80d30e89 0x21bc0448099077e) (w 0x1e640ce83a5073e 0x24ec0da886d0eda 0x14942fa877f05f2 0x24dc41482db0aba))) (q (q (w 0xcbc3638986843b 0x16541bc87fb0dce 0xbe621184630b3e 0x165423188cd1541) (w 0xefc1cf435b8b3e 0x21b41b3c55706bf 0x1e6c27382f886d7 0x1e643ce87970f2a)) (q (w 0xdbc1ad42f98f3e 0xfb413b88070672 0xbe4273842307ea 0x1e743cb87950f36) (w 0x16c4436879f0f32 0xdac496839f0b4e 0x9dc37642f9843a 0x118c2b8842307ea)))) (q (q (q (w 0x1e5c3ca879b09ce 0x16543cf87990f3a 0x8741b5892d04ef 0x89217cc2f9074e) (w 0x8741cf85651052 0xd6e17c82db0a42 0xe94552809d0ed9 0xa7c49186ef0d62)) (q (w 0x2a2c3cb85f50efe 0x299c5ff86ee86df 0xfd41b785650eda 0x1e543cd874508c6) (w 0x16543cf87990f2e 0x21b41e083a71516 0xb6c10e835b06df 0xbe42ee852106d6))) (q (q (w 0x21b210ec93710da 0x203a10ec21d1262 0xd6e24a82f98a4e 0x8741c5c495065d) (w 0xe6e2ee82f88723 0x167c2d188191249 0x1c4c087819f029a 0x1e7c3cc87970eda)) (q (w 0xd2c1a48339083e 0xb6c186839110da 0x159410e84950a4e 0xe6c59f430d8ac2) (w 0xd2416d8527061a 0x87424a839110da 0xe7441480c4843b 0x87610e8936861b))))) (q (q (q (q (w 0xe46032822710f1 0xe6e43685e51689 0x9321cec1b90ced 0xcbc4988b4b092a) (w 0x334076886d0f3a 0xe6e436839b07e6 0xf619785b50079 0xe8643680ed071d)) (q (w 0xe841f883a704ed 0x123c24a8493007a 0xd9c1cd886d065e 0x75201ec93710da) (w 0x16ac1974277813a 0x1b0a01ec03d0737 0xa7c49143a1834a 0xccc05f8a8a8763))) (q (q (w 0x22044eb874c817f 0x2324329829f184a 0x3342d1859505da 0x21b4079877f01ce) (w 0x253c32184da876b 0x235a1dcc51d0a9a 0x1cfc3b2829f08c6 0xed4113822f0ec6)) (q (w 0x39c2ee821d0b3e 0xed643680f30efe 0x1c8c3e181170525 0xee427283b50ed2) (w 0xcbc2478495123e 0x8741d383e70e5a 0x3cc3bf80f101da 0x177449b855d017e)))) (q (q (q (w 0xe7c01e851d10da 0xee205fc9370aba 0x177407680f307ce 0xf427c821d10da) (w 0x24da149c0bf0aa6 0x2fc2a98293073e 0x8ec24a88ce817f 0xf9c49b83bf0bba)) (q (w 0x21b419780bf007a 0x16c419740bf94fe 0x24dc05f839f0527 0xe9413b836e817f) (w 0x24c42d885b9092a 0xfc41df821d065e 0x21b401e85dd017e 0x1fc201eca7f126e))) (q (q (w 0xf419c81a50cae 0x9de07683ee817f 0xfd401e83390d45 0x1e6c3ca875b0e26) (w 0xd2c10e879d0f2e 0x20e21b7c03d10da 0xa7c1d0407380e6 0xed65bb879a8743)) (q (w 0xe841dcc5f50efd 0x1e7c3cb87130e8a 0xf041df83a70672 0x24dc1a487990696) (w 0x1e621d0c03d10da 0xeee01e886d0692 0xeec10e8a8f06dd 0x24dc2ae85b10b5e))))))))) (q (q (q (q (q (q (q (q (w 0xdbe1d08937073e 0xf443683e90619 0x8bc05f430d8b66 0x1e6439687130eb6) (w 0xd241a5879f0f2e 0x2fe436803d043a 0x205a10ec30d126d 0xee2186c19f0052)) (q (w 0x84449b40bf817e 0x2fc1b589368743 0x1d14044868c817f 0x1e7c3cb83a50eda) (w 0x24dc1e083bf074e 0xfbc10e83bb0742 0x3b41b785dd0712 0x24da05fc86d017e))) (q (q (w 0x21b41a480bf125a 0xd7c49b403d807a 0x21b405f803d0aaa 0x1ca40678740807b) (w 0x171c2df87d0817f 0x5d60ba87ac843b 0xd7e2df85c10f9d 0x1c5a1b5c2cd1419)) (q (w 0x26e04d873101b2 0x63a1b7c1ad1641 0xf408b85190c46 0xee611389968743) (w 0x2c821ddc43d1671 0xf8e2ef825b124e 0x1eca200c21d0fad 0x4cc3dd4015802a)))) (q (q (q (w 0x316457b88028267 0xb9a202c03d0f42 0x14643af440b833a 0x10be2e4879c885b) (w 0x17243d844418f26 0x98e131814d11f6 0x2c82223c8f305d9 0xb2443144578356)) (q (w 0x10061af840088d3 0x11ce38c81170e19 0x1eba1ddc5db0775 0x543dc442d885a) (w 0x1ef408b8764802b 0x317460c87b888f7 0x12a601e89568933 0xf82258c03d0fed))) (q (q (w 0xf41ee43e1807a 0xe5e01e839687bb 0xf6a1efc03d07bd 0xf41ec43db807a) (w 0xdde01e837687b3 0x200a1bac03d06e9 0xf444744db807a 0x13de01e894c89d3)) (q (w 0x260a283c03d12a9 0xf44c2452d807a 0x159e01e87fc8a63 0x20022b7c03d1361) (w 0xf4308457f807a 0x167601e87008b2b 0x207a2cfc03d12e1 0xf42d245a3807a))))) (q (q (q (q (w 0x179e01e87f88b4b 0x1522fac03d1301 0xf44164055807a 0x17e601e8a2c8bef) (w 0x27ba308c03d145d 0xf44024617807a 0xb1601e82c48c47 0x2032150c03d0541)) (q (w 0xf450a4625807a 0x190e01e8af88c5b 0x2d32327c03d1311 0xf45234653807a) (w 0x17ee01e85fa8cab 0x21fa32bc03d1055 0xf4057465f807a 0x199601e8bd8815f))) (q (q (w 0x1f72344c03d1225 0xf45fe468d807a 0x1a5e01e86fa8d2b 0x27e2351c03d1821) (w 0xf443d46b1807a 0x10ce01e84328d6b 0x2992361c03d13c9 0xf461946c5807a)) (q (w 0x13d601e84f48dcf 0xaa007c03d001d 0xf4042402b807a 0x1bb601e88d2810b) (w 0xbc2379c03d12e5 0xf401042f1807a 0x8de01e82368043 0x1020ccc03d0331)))) (q (q (q (w 0xf41844041807a 0x21e01e80868613 0x293a01ec03d0091 0x96c5294049887a) (w 0x1bd60088109087a 0x12ea37dc5531595 0xc0c29783eb02f6 0x93c2d985b10352)) (q (w 0xfac31d84de87d7 0x1474127854b087a 0x1c0628e84de87d7 0x3cc2d989cb07e1) (w 0x147438088110a96 0x16f456883eb0abe 0x1e7c2e2877e8e07 0x19f608b867c8e0b))) (q (q (w 0x1c0e56687030e09 0x16f44628c4f0e09 0x1c1c3fa87048e0f 0x13ec56685b10ab6) (w 0x150638185450a82 0x16ec16882d303a9 0x123c28e85bd0e0a 0x1e6c48c8541159a)) (q (w 0x4dc23c84be8a83 0xa643b94703820e 0x3cc38247078e96 0x1c3635f879b159a) (w 0x13ec2a2894b0219 0x14742dc836f09b2 0x1c7616a85ba8e37 0x2b34382851d0e36)))))) (q (q (q (q (q (w 0x1c341f385bd0f36 0x1c341f282930a82 0x123c38e42938a82 0x16f431945418b7a) (w 0x1c362a085b70e0b 0xfcc50b84b30aa1 0x1c340798303073e 0x16dc14984c10b7a)) (q (w 0xa9c558470d8a82 0x7b41f2810d12ca 0x4417f839f06de 0x1c6c1f3839e8e37) (w 0x123c2de870d0a7a 0x7da1f3c5410b6e 0x96c12b853f01e6 0x15042db848f07ce))) (q (q (w 0xf9e12b810c83ef 0x2ba2150c85b0541 0x7d412f453d8ab2 0xf7c19484a28a7f) (w 0xca619d868f0d82 0x259a19dc1250311 0x4b44ef45418aca 0xc7619d831c8e1b)) (q (w 0xcee32d86271855 0x414114828905cd 0x4540a2814b0bde 0x189c0c6818b0222) (w 0xf62163c2c70cb6 0x17241bf85a3109a 0x1c76440859e8e37 0x17d2362c2c90d89)))) (q (q (q (w 0x176448e471f829a 0x1d5607588468e73 0x2b3a362c4830d89 0x1774564477981ce) (w 0x1f1e293841e8f53 0x286a3e6c3590951 0x17443bf47d38a42 0x173c3cc47d58f26)) (q (w 0xd243ea47dd8efe 0x226404483968fab 0x1f563ea87dc8fc3 0x1f563ea823b0fb9) (w 0xdd23eecae71425 0x45c035840d114a 0x83a3f3c5930b22 0x39c1f747f18382))) (q (q (w 0x122c22a47f3878a 0x27b222ac7970aaa 0x1ad43ab47f78ace 0xe5a3fcc9910ee6) (w 0x66c35a47fb86b2 0x1e543bf875b0e26 0x1bac3a447fd8faa 0x20063ea87830ee2)) (q (w 0xd343fec9bf0ff9 0x200e24785d31592 0x1ff61a6848f0ff9 0x26c28b83810c45) (w 0x1e4c39686a50592 0x1534129877f0f2a 0xd3419c85d30faa 0x200c2aa85af0692))))) (q (q (q (q (w 0x89c0cc409b8ffa 0x1c4c28b842501be 0x1dfc3ca87930d4a 0x1ff41dd809b09fe) (w 0x16cc2ac85550aa6 0xd341a488030b5e 0x26e53987d50476 0xd2626786d30b39)) (q (w 0xe5a1ddc6c70b49 0x2aa42cf4425874e 0x12ea401c3590ffb 0x1652402c34d091e) (w 0x2f6c56f4807935a 0x205e1d683dc901b 0x12f240cc5590b19 0x25ea25ec439091a))) (q (q (w 0x7c45be481f8556 0x209e12b8c4283e3 0x14fe2a4853f0a9d 0x1bfa414c6c90b49) (w 0x1bfe23185c10ace 0x17fe31386390bfd 0x1f72415c34707bd 0x15640b58177162a)) (q (w 0x42c27f8b22905b 0x10c60958430905f 0x55a418c1ff0869 0x15645f98ae708e2) (w 0x20de0ab827e9067 0x205241cc2d105f9 0x11c422a48158912 0x11c638e857688ab)))) (q (q (q (w 0x19a222cc14308b1 0x3122334c37b06fa 0x1c7618082ff026e 0x17ea41dc5b50831) (w 0x15ba422c5c3077a 0xa3c238456f89ce 0x1f542de894888e3 0x18a62a986289093)) (q (w 0x18b2429c5631409 0x20a4228485f87ea 0x16f42ef80209053 0x5ec2c2847890c7) (w 0x219629080208b0b 0x21b628a81c10be9 0x2baa439c19d0311 0x8d4390487b88a6))) (q (q (w 0x86c181487f8e12 0x1e6a10dc24f146e 0xd9427948878a22 0x1bbc14784710ae6) (w 0x235438e44f38ace 0xa0c2ec80e512de 0x222604b82b505b2 0xb6415a80970505)) (q (w 0x222e2ea8b3a856b 0x294a25dc48b0975 0x28041e8488d8a42 0x15042ac8791175e) (w 0xb5c0da85210b76 0x74c3cd821300ca 0x1e441c083d08a83 0x169c2ee83a50f26))))))) (q (q (q (q (q (q (w 0x107c3ca83f50a82 0x86403281b50a42 0xfca2a0c1d30f36 0xde41c08793065a) (w 0xcb62d583f507a2 0x1e4419684950f29 0x6d42a085b1074a 0x2f40e9879b00ca)) (q (w 0x1e5a060c6070182 0x27ca196c0c10926 0x282419687d30ba6 0x148406087970ac6) (w 0x9cc17f40c185ae 0x1e4c196cb6b01e6 0x15062de87d50b9a 0x1e4c2cf832d1841))) (q (q (w 0xf44269838111ca 0xcb628981b506b2 0xcb43c888910749 0x1e5c3cc83f50a82) (w 0x1254249848f0f2a 0xcdc2d8847d0b56 0x1e6c109806505ae 0x30630380c103a6)) (q (w 0x29a2109c8ad0f5d 0x1e6a196c2eb10ae 0x30842d143d18a26 0x57c3d945418faa) (w 0x223e1d785fa90af 0x10f6128843d1119 0x10f4111888317e1 0x74c290810d04a2)))) (q (q (q (w 0x73606081cd05ae 0x1e4c3ce85c9001d 0x9461e687a683a7 0x3c3b886890f61) (w 0x98c2e48770887b 0xc54386426391f6 0x13ee27d84de8e1b 0x94c2ee838914c5)) (q (w 0x223653987989107 0x22561c0806b06ed 0x86a452c68b072d 0x86e4318a37055a) (w 0xb0c166876d0482 0x165c00785970042 0x1ac2161cadd1842 0x1f643d8814d0a2e))) (q (q (w 0x229e3d787710f66 0x25b41818a8901e6 0xb4c23e8493092a 0x3c010824f10c6) (w 0x3ec45348a9821e 0x41c59582c10ab6 0x25144ca857b0606 0xb4c3ef8cb312da)) (q (w 0x3c127886510c6 0x271a453c219021e 0x93c169811d017a 0x7e445348ad90c6) (w 0xb4c4568cb3132a 0x864127886510c6 0x22b60b9810c914f 0x218c16982f50606))))) (q (q (q (q (w 0xcdc01788a6916b 0x219416988a90b76 0x320a453c8630042 0x6ac0d38a370c76) (w 0x218c1698a8901de 0x2a5231dc043049e 0xb4c1438c830da2 0x18ea454c77110c6)) (q (w 0x294231dc02110ca 0x28d2460c55309f2 0x292436686f911da 0x1d243dc80150532) (w 0x1ecc3d8814d01ca 0x219443182d30ee2 0x14bc0c8800f049e 0x295445b88c101e6))) (q (q (w 0xb4c2978c6316ae 0x84431824f10ca 0x248a00ac8a70c76 0x18a45bb87b91176) (w 0x39428b87af092a 0x22a421e88090dde 0x295407987b30f62 0xb4c00a82871906)) (q (w 0x3c127886510c6 0x229c0108043036a 0x105c2318186802b 0x2174377859f0ae6) (w 0x118c3cb44179012 0x1db22b9c5730f32 0x1bbc2b381870da2 0x1a220c3c4170ae6)))) (q (q (q (w 0x1df43e587c30a2e 0x139426b8c97030e 0x29542a585a1116e 0x271c1438c830276) (w 0x18ec00a8a370606 0xb4c4538043036a 0x218c010824f10ca 0xc0c09788ac802b)) (q (w 0x3cc51b413b81e6 0x61c0f5813a830f 0x2194110822310c6 0x5401082d3049e) (w 0xc0c09789c68277 0x105e1a5832e830f 0x195c32484c31149 0x1ed414c80910db2))) (q (q (w 0x29543dc88bb0f42 0x1d2443285051516 0x1ee2261c2d310c6 0xa6404887a1112e) (w 0x187c42e826904de 0x130c3d8814d0312 0x1d2443282d3092a 0xa643dc44c3801e)) (q (w 0x221c42e89fd04d2 0x5340c486b10c3e 0x1ebc3d98483021e 0x2a6452a8b2a89af) (w 0x26540f784d70f62 0x1f6407287490986 0x88c0878863030e 0x219400a8221036a)))))) (q (q (q (q (q (w 0x1dc41698021049e 0x3c09d87b30906 0x4ec077811a8277 0x7ac4564015802a) (w 0xb4c51b830305ea 0x5209dc24f10c6 0x22d451b40158586 0x125420b42f5872a)) (q (w 0x218c07f8303035e 0xe561698521049e 0x1264077824f05e9 0x1e7217ac015072a) (w 0x4ea1cac7990b8e 0x541ca82f501de 0x4744fe81d88277 0x42416982230442))) (q (q (w 0x2e1217ac5210496 0x5341d18a490d06 0x1f643b887b10172 0x160c1bc8a9901e6) (w 0x27f459c82870af6 0x4d40c382fd132a 0x218c169812f023a 0x1484125813b0b26)) (q (w 0xbd403280150b9a 0x2e437d8b568173 0x1484125810905a6 0x17043cf40b98f32) (w 0x2e4097c799023b 0x2e600a8395002a 0x271a09ac3950029 0x9044e3418781e6)))) (q (q (q (w 0x4ec169824f10c6 0x1e642e681350172 0x1fc2974015802a 0x22cc2a5848f17f2) (w 0x218c02182d312fa 0xcda03fc015049e 0x1fc0868849017a 0x54247824f0446)) (q (w 0x2fe417f407f85a6 0x2e643182d3048e 0x1fc09ac92f113d 0xc0a03fc015091e) (w 0x218c16980b9024e 0x1ebc28b843c8173 0x295429783eb050e 0x218c08681d90352))) (q (q (w 0x93c32681b5001e 0xb4c4be88b3134a 0x12cc20941278042 0x2e40938bf90a5e) (w 0x10c11188b30a96 0x218c03f8021049e 0xb4c00a897d091e 0x7bc32682248087)) (q (w 0x93c1698219039e 0x1fc44681ae80ff 0x1fe12782d3092e 0x7ac0fc864d1289) (w 0x93c169807f0a5e 0x2e6257810c80ff 0x25f408686710fe9 0x1fe03f824f05a6))))) (q (q (q (q (w 0x10c03f81350041 0x2192021c015091e 0x123c0218521026a 0x227c4324043802a) (w 0x227c010407f8a42 0x1bd452a8b32824f 0x4e407d807f024e 0xb4c021815b035a)) (q (w 0x10e00a848f10c6 0x110203fc01103a5 0x1fc02140fb8022 0x54247892f002a) (w 0x10e05e8220802b 0x1fe29088a110c9 0x6d427282130691 0x1ebc52888870f6a))) (q (q (w 0x325c2498843035e 0x84007824f0a5e 0x1fc2dd847d055a 0x542ac82d310c6) (w 0x17343cc407f8586 0x1fe03f80bd8f26 0x1fc24c800f0f25 0x861ca8020801f)) (q (w 0x86a03fc0c10445 0xb4c007802101e6 0x25a4247800f802a 0x2e22010c01510c6) (w 0x1d9c25b81af177e 0x844a1810d054e 0x93c0088b43039a 0x5443182d30a42)))) (q (q (q (w 0x7f42f54021801e 0x2e6c5c9810d048e 0xab43f18979005a 0x54093848f0ab2) (w 0x3cc0108863001e 0x272443180ac8043 0x5443180210272 0x157c4be4021801e)) (q (w 0x5400780210a4a 0x12240cc400f85a6 0x1e2c1778780802b 0x8661d87870f0a) (w 0xf72016c10b0a79 0x1fc10f40ad86fe 0x317a03fc52105ae 0xe9c1ee40c1833a))) (q (q (w 0x4d616a8868824f 0x1ce209cc2d912b5 0x4404d413b8ab2 0x56e07987d48137) (w 0x222a0d7c5590569 0x159409c41cd8aaa 0x73e1688ac28273 0xdaa0e9c48d1979)) (q (w 0x173c23441d98b8a 0x84e2eb87f283fb 0x1f5210ccbc90fa9 0x156444441f783ee) (w 0x87e16788148437 0x209a110c5cd1055 0x170c40b42238bbe 0x91e28d88948483)))))))) (q (q (q (q (q (q (w 0x103a125c2cd12e9 0x1424477424f8902 0xb4e2e68328856b 0x21ca17ac2cd0dd5) (w 0x16fc2b743298592 0xdae2e9882e8693 0x23e21d1c5d31181 0x12241d043eb8bc6)) (q (w 0x103e2e484b08743 0x1f32209c13d0e05 0x143438d443d8a26 0x12be2428c4c88d3) (w 0x11c2258c5190cf9 0x42c4194471859a 0x130e0b9882c896f 0x1bca26bc877173d))) (q (q (w 0x16fc11b45058b86 0xc262e38308846f 0x1a52196c5d10659 0x8740154317862e) (w 0x2163ef80848057 0x21a10ec2c90675 0x1f5417540878b96 0x86420042c985ba)) (q (w 0x88e28e82228433 0xca2127c50b049d 0x158456242dd8906 0xca616783a085d7) (w 0x12c219dc519095d 0x171423843a18912 0x12be23f86fe88e3 0xbba258c5d5096d)))) (q (q (q (w 0x120c18442ef8a22 0x12de2aa883e8613 0x49a015c52b0055 0x139409d41278d1e) (w 0x2f6c07a871c8a5f 0x14f611a840e81eb 0x188c63c88450ea1 0xd161a2810c8a97)) (q (w 0x15be394823f0ef5 0x15ce28782350afd 0x1f3a2bdca1f0b0d 0x160e3b287890462) (w 0x161e3ab85190ee5 0x25da2d0c23103b1 0xc8418f45c1851e 0xca40148330863f))) (q (q (w 0x121c38f45c58672 0x9de2ee82768b97 0x25922e7c9210d2d 0x12d62d884b50afa) (w 0x179a2bec2d1154d 0x94c3df45d186b2 0x17742dd45eb8a42 0x2a43ef463b8a3a)) (q (w 0x175c1a7858e8153 0x12ce259843e869f 0x1e1c3b188ff0f91 0xfd43ea862c8ce3) (w 0x153c352879505ee 0x290a33ec797082a 0x150c20f83370086 0xb341e8867d0966))))) (q (q (q (q (w 0x1db428080d506b2 0xfb41f787910f36 0x16c42a985550aae 0x163c2c6881909ca) (w 0x42c2eb85ad150a 0x10e0b98177020e 0x35602183e90715 0x3c1f4c495151d)) (q (w 0x2862259c7d507db 0xfcc19c84b30ca6 0x1e5c23f80d50586 0x29cc28f87990f36) (w 0x2c5421085d70322 0x10fa06ac17302ee 0x35608380d50136 0x5ac06a855508b9))) (q (q (w 0x2c543cd40d582ee 0x22ba21fc17302ee 0x1cfc03581c111a2 0x117616687250e8e) (w 0x1e443ad86870e59 0x1524272845d0967 0x14ec2c445438bae 0x89c12e85430b5e)) (q (w 0xefc1e283a70bae 0x2c541e880d50086 0x150e007817302ee 0x150c2a785b7030d) (w 0x41c2eb8011034e 0x11720c3c43f01aa 0x1d0c392873f045e 0x1a5c067872c88bb)))) (q (q (q (w 0x139422e877f051a 0x97c28f85510152 0xefc1e285d70a7e 0x4a12fc7d5059a) (w 0x4e03183f3008e 0x159c23e84150151 0x89c29d82e70ca2 0x42c2eb81910026)) (q (w 0x35402183c5020e 0x5cc0bb8b1507a2 0x4e14680ed059a 0x11e2c485af0a91) (w 0x175c02380130efd 0x3541e8825f0faa 0x10c0b98177162a 0x1d140c8810b020e))) (q (q (w 0x10a009c043078a 0x11f43d4406387fe 0xe9c048843d04bf 0x97c3fb43ff859a) (w 0xffc3978781019e 0x220c531822700c6 0xb340c387d50026 0x35402385790322)) (q (w 0x2c5421f83d10bae 0x10c1df817302ee 0x10c1df87908027 0x2fc40d877680c7) (w 0x224141809b0ed6 0xb0c2ca84a90cb6 0x1f5416d87a908fa 0x5ac0318359001e)))))) (q (q (q (q (q (w 0x11c2bc83c5074e 0x5dc58a83d10086 0x298c113888302e6 0xb2021c5d701aa) (w 0x5dc58a816b05b2 0x4c021876d02e6 0xc0449f8013887e 0x3c2eb810b057a)) (q (w 0x11e0a684328087 0x22ba031c1ad0979 0x239442e890d1202 0x1e44401879a817f) (w 0x175c1618b3f1876 0x15ec272800f0faa 0x16340b8827f036a 0x175c16b85210566))) (q (q (w 0x14042ac839f0ab2 0x15642eb857b0216 0x33c64b8820819f 0x175c508858d08ea) (w 0x33e15982d70ab2 0x1e443cd82ef0f29 0x30ec2ce86d30f2e 0x156464b80a9077e)) (q (w 0xb0c06782d70bae 0x9fc0da800f0faa 0x156416b81710566 0xd6461d885e81ab) (w 0x1e443cb879b0f2a 0xefc05484e50586 0x162400787d5019e 0x156464b82b301aa)))) (q (q (q (w 0x2b82054c2d70bae 0x175c05484930fa6 0xde412040a992a6 0x1cfc0078742819f) (w 0x3563928235047e 0xa0414181d10e39 0x2c720c3c55f05a2 0x2fb42f8423f84ae)) (q (w 0x97e114822d14da 0xdd20dfc06d037d 0xa0e33c862f0cda 0xace19083270895) (w 0x1ac432881ff0cdd 0x53410185670d12 0xfd43b94203851e 0x2c5c3b143218eea))) (q (q (w 0x10fe1bf862287ff 0x832225c14d043d 0x1a842cd86ed06da 0x1694354840d07f6) (w 0x71a1b6c5950c72 0x11a20e3c4e70382 0xeec59643fb875a 0x3c3bf43bb8906)) (q (w 0x24843ef87f6881b 0x11d6340837488bb 0x314a254cb4f10e1 0x12f63ea85c90b86) (w 0x12e625f85ab0971 0x1fda25fc0dd0c0d 0xe5a280c19d0906 0x213c0ec43979136))))) (w 0x1e5c18b877e8a77 0x1eba18bc79f0f32 0x1ffc3db453f98fa 0x2a1c75f0e62)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2596433187516747244206932338868256),(6,693282995252667918627511648273),(7,1581239),(8,139104932995265),(9,9335174021313803460781),(10,38689980123176028550201361),(16,916148777717380262760439873586),(17,1117015865373171770),(21,41875590804629670256966441835554127928),(22,76473487170543716475969706),(29,4990007610026047866330494159470736),(30,1117019163707048033),(31,8486484144393913065499),(32,9150666050926625685601),(33,626465669925618481025858666648),(34,1153054011261526161),(35,38689980154724315954634778),(36,77380440041902988519284905),(38,70427603630808318149271692),(42,846853145456902605433167577158),(43,6368958884011645846577117779017768),(45,316947410253449497209351675926),(48,56826155070416369027842188),(49,9445818460257039949993),(51,100615851294873),(52,1053968769125048378),(57,1013416031245500558),(63,1121499123901980838),(64,1080987065535692849),(65,869298644482097320),(66,614090803521065507914196385848),(67,2854839792710081049850178147159657059080142880),(73,1824007880823758854),(77,139104932995288),(79,517290349550174368700421426915617247027244),(84,1139534413333717165),(86,12987084355170791555104),(87,15643401989337891323963),(89,8117288054694580748432),(90,1540294300586934294),(91,1080990364070625329),(92,9187564043223831052456),(94,16107962497),(95,69291202203620500561953163356907429914),(96,8855491099952333332523),(103,12987485177736650776608),(106,702645112874147868),(122,77378373754336013838426265),(123,9150593952648576835612),(124,9445818456959310078097),(125,1139543211909849217),(126,77379554359468630516039833),(128,7464818089662154145023577603678253),(129,1884271),(130,222104838832168),(141,100616052588689),(142,16912490609),(145,316941969865886788397945847837),(147,15201112482629573869600),(151,16913399937),(153,1117021365884346474),(154,9335178522163108225184),(156,120409141239986),(157,1139544860908855483),(159,15703957547),(160,128658296397926),(164,264944558653512676857186967592),(167,3947837442596651810822),(173,15100813441),(175,1080947480969617497),(186,9298140883638609731611),(190,1053944579600334891),(193,9150693078025169600678),(195,77380218442254184749465754),(204,38689980154701225941794833),(208,1842034374364004401),(215,139100771664029),(219,11585118260682304167978),(223,93696104730990772675198995),(227,916113412467674401410923323447),(228,8043483056850581823504),(229,34456525915544702910005266),(230,1139544862318485692),(231,9445602263283321274513),(233,9298244509318174482601),(234,1126035163081818294),(236,11806479192865622130720),(239,15839617194),(242,297140974715081595626671513649),(246,72846562326901722696753312),(248,9445854497302006702261),(249,85768417058849),(251,9224493565668243497089),(254,1441214007528095776),(257,2596457947526643094736113693548592),(258,133606435250349),(259,139102919041178),(264,1794235),(265,139103322177693),(266,1080990366889271354),(267,1117024664016519257),(268,1135039059909247105),(269,139101174456477),(270,589409937122046760969293539332677043486734),(271,1360143716006101034),(272,12987016787981905428497),(273,1121529913448865973),(274,74357867166363750051012758),(283,309521584070576447957808676896),(285,1974480),(287,77380439803184168775884960),(288,12987070831177367224352),(289,1076461478293586070),(291,1540284403572727833),(292,76473745650164369345388712),(293,3947873480190435049486),(294,72544035543926356335853600),(295,13208413754460270542886),(296,39881261755788483058145475530374512662),(298,8301904132363603320985),(300,77378373754329416634466457),(303,7870322675248434889565073431781414),(305,9150639026030527914027),(308,1414163272303001642),(309,1414163272303001626),(310,1414163272302936090),(311,1414162721943142426),(315,1121520017039098009),(321,8376927355522734606050803359080470),(322,1974414),(329,1121528813466951794),(333,12550627356),(336,11621863147636018077725),(337,8855139796093801996316),(338,37478951172067865624117276),(344,1139547609687875765),(345,13355938164155175542861),(346,13651153631026661179442),(347,100616052588686),(349,9335147008513608761527),(353,63),(354,37783285789990254262239274),(355,8782600304279088732794036334772238),(356,11806208975238779502624),(357,50180588059459978794679206346320134150),(361,124523528879916753845878816),(366,1360149214235279398),(373,15772377274),(375,13651108587333000847410),(376,69288605738238684702111506438522888274),(378,96718788228419618752167965),(380,1117024664957018295),(381,1974353),(386,1360145915297792014),(387,137454927306938),(388,4464621029225822404656),(390,43223710246207007517794321),(395,76171182126824891022270496),(398,50180588158495484353459000928144556074),(399,3911088090530378743818),(400,8634112156672665083962),(404,576517380843585550),(406,2535588431865381737061420299059232),(409,15772287118),(410,94909974701381909932892210),(413,13208386729564038815799),(415,633900262407333434452151173229),(418,77380587633858429349888168),(420,37783396492986989851140125),(423,626472924218550063431046078624),(425,8892199942721302167709),(429,136355549864119),(431,136355549028477),(432,7545972485668620737230982064013362),(433,63140926257734053179022696360545189960),(435,16980386011),(437,76473782584190414391574709),(438,11693362454363955365279962504471359643203223781414),(439,9187564022333177143456),(441,1540294300586934342),(442,1540295949653000214),(443,1540295949652901910),(453,1892560),(456,11437814574651831443511),(458,16644964481),(459,1544785255830536218),(460,869298093987987513),(461,2105552),(462,93696215650149293718151206),(464,3800277004654282457102),(465,76473745663680669208248497),(472,114852565058373786924490781),(474,9445840982104205672562),(475,1837521980522823709),(476,63143522713210535262155011774134845497),(477,38689980168233466911506480),(481,77380587633867228127395997),(484,77380550627779194217824412),(485,138555042824411),(486,316947410253454002462004609046),(487,284755528881373899097089769497),(488,1982583),(490,12618689958979406340118),(492,12987084341976316444752),(493,12986944727638820388896),(494,12987084341976316444704),(495,12987084341976316379168),(496,12987084341976047943712),(497,75264709041978566361030816),(499,1121502422503882920),(500,16510673078),(501,623994624701762438604952772764),(502,16510673089),(509,37783396470472290853322814),(511,8634112154473641828406),(512,138555110064257),(514,337597330791468883114376955295886846967840),(517,96718788444595699803717688),(518,1499200),(519,299617157098822182934153723936),(521,77380550699845583812108457),(523,15973752977),(530,1558366973212639258),(534,1035951071812313184),(535,16644055137),(536,33853797224871843798065196),(537,38689980154698477364133914),(538,59822521210100598451419113466395688998),(542,38689869474251629440516122),(543,316949224417027743592858763296),(544,16644833409),(547,6490985146439753263439996122431520),(549,11142315362309506523184),(554,139104396075114),(555,9187347847900386558097),(556,130857723322411),(557,1126030764498305133),(558,4868347800820524580743808159252512),(563,111225787599531549473382477),(564,4464607515129210863678),(565,33853944816845430664527916),(568,37783285790013895976951867),(569,1035927979517337616),(570,1932109117234233366),(573,1080990366620844071),(588,138554573062273),(596,37221467107854556593889088921569329177),(599,37783285817038243526852668),(600,9335137973273384919221),(601,539796868861546428429813350429),(602,77380513806357438003912912),(603,139104396099819),(604,1085497268139327664),(605,9445818463007631081648),(606,1053913238821748833),(607,824241751446790177),(609,626472922521278452622071046317),(610,16980336794),(613,77380587633871627583570140),(619,7626800101776549144912080545464376),(621,316948317427456577898226892832),(622,139104933011634),(628,240188176162134634838995894304),(633,4148112852270181040298993277063341814290276404),(634,174245177351909006016300147748378201538592),(635,12987016787981636993041),(637,1121531563454406834),(640,38689980168212025226756128),(642,309520677191744294048063815709),(643,37783396492997435614281784),(662,316948317427298932117844934678),(663,1139531664957333621),(664,38690090835164018864701465),(669,13023964301730452537376),(670,2454463750953551322596587239374873),(671,1035951069798907993),(672,235308374212718),(673,5030592233854947294684041630433318),(677,41873846299495481579966380559103934496),(691,1860057022767939646),(695,9150422813657874776121),(697,316949224343240762349010214937),(698,16779010141),(702,1153056760309227707),(703,316949224417054772337985437752),(704,12483125291),(705,9150666030035837517881),(706,130307833176253),(707,1035930181091385402),(714,1945625415687979070),(718,1891582220159533118),(719,1873567821650051134),(720,96718677800160054364004384),(721,1927611017178497086),(722,1909596618669015102),(736,316950432973831394360954322976),(738,576517382588522538),(741,4722897966453506850842),(743,4868134870297695245967737601097760),(744,38690090862214756103020569),(755,4722911482201734832153),(756,213856219643910),(757,1121530462734835865),(758,213310893555784),(759,222652312666118),(760,213308745809960),(761,224853617901608),(762,38689980154697927004340250),(763,7708172398800220013494626989596701),(764,279807698323468961896357691409),(765,316948317427456577897690021920),(766,3547451),(767,4828451649421758940414780694609203714278604822),(768,1949777),(769,3514649),(770,3514653),(771,12282159128),(772,216057524879400),(773,220455571390504),(774,37480722275684918531293224),(775,179775788908616),(776,103375185385667690094018632),(777,9445872510051651403959),(778,15680227917992938979370),(779,37783285789990254262222880),(780,32038674276311596202786826),(782,316945897915443724627462062094),(785,316948317427456575698666766368),(786,38689869460746876463071270),(787,3547439),(788,9445872510051651739838),(789,837753100084912186),(790,316948317648898581472310083646),(793,9445746381771073093816),(796,3547447),(797,9224493566768627589310),(798,1139547611231649980),(799,3350841),(800,8634112159971199967296),(801,36574175471427282584936465),(805,13872496542762679066649),(806,1121530463808970936),(807,292187098310471877026743042073),(810,316948317427312444565524578333),(811,38689980154698477364199450),(813,3547457),(814,3187043),(815,4464607497534541529120),(816,3187015),(817,218258695880776),(818,37783285803524145505853482),(819,222656742391880),(820,224306882355276),(821,3318099),(823,11806479192865622130736),(824,53174150448392314070508254043566374944),(825,9335169527061300125869),(826,1540284404378034201),(827,11437526296992653131814),(828,3383639),(832,3514711),(834,3383643),(836,4722897966453574033458),(837,3514715),(838,37783285803524144297918512),(842,4612217505310187151392),(843,316948317427312446215597457440),(844,111228259602855062919766096),(846,309520677191744295699076333600),(849,1860057022566588478),(850,15705358447),(851,3449191),(852,3481959),(856,38689980154699576137564198),(857,3416427),(858,576517380843634702),(862,15053101672080754696236),(863,132506252411040),(865,544997681681326112),(866,531486882799255584),(867,3481969),(868,3481963),(869,986392782737481870),(871,13688047119174080364604),(872,1414189110893436978),(873,3449203),(876,11585118278274758623261),(878,9335174003719671251113),(881,15973072977),(882,864793390217691179),(883,38689869474234035106930714),(886,316949224417027747441686331448),(888,11437499272096421175334),(894,3383667),(896,136905574211762),(898,8301904132363603345537),(899,8486340029207381065789),(902,36271648864106050285371436),(910,77378373754336014442520736),(936,702645111263797276),(938,106113208098966),(956,1013414382313644182),(995,130857387352230),(1002,1572993),(1005,131954281414705),(1006,619043166665386350070960930986),(1007,16108011631),(1008,1878086262939410514),(1010,2941231),(1011,319419966007408771614181351449),(1012,9150621011629736509529),(1013,8486340029205837258813),(1014,9150666047626010296409),(1015,3449209),(1016,767558491911644794567489011734),(1019,316948317427312446215329021984),(1020,747786514375157185347024453646),(1021,1558308699163549722),(1022,316948317648898581471236177970),(1024,6490925728341436618938218147414048),(1026,1153054011597127825),(1027,316948317427312446215597522976),(1028,3383611),(1029,8855473062466563088465),(1030,42539210840644854047182071949927071897),(1031,1117027963626176743),(1032,102266998014131),(1033,1139547610694869182),(1036,9445872506202152730811),(1037,1441214007528063008),(1038,8855419025868775497821),(1039,9224241334398605303962),(1040,131957100691567),(1041,16644882551),(1042,16644489335),(1044,316948317427501617192095957034),(1048,4014621440025756487794895892616926210143182888),(1050,9445872513900344615083),(1051,75566497657928115333513388),(1052,9445602263834016809136),(1053,135805257179302),(1054,1917039),(1056,106115288629401),(1058,309520677191744289650017304605),(1059,106113610760342),(1060,855785095881293953),(1061,96718788228420168709439520),(1062,3514721),(1064,309514329630138468605683433504),(1065,9445854491254625648827),(1066,3449143),(1067,1080987066072694873),(1068,316941969902793790644325449754),(1069,2842939),(1070,3416379),(1072,9298280542513239957673),(1075,77380550695343632445587616),(1077,3481903),(1078,38689869474233485082574874),(1079,1843345),(1082,3449175),(1084,11437499272096421175318),(1085,1139544862184284331),(1086,1035947768780996691),(1087,9150269686871960772624),(1088,3416445),(1090,9150593955393597546551),(1094,16711999600),(1095,2596440616365724281634277032198173),(1096,12550627418),(1097,133053792837696),(1100,3416411),(1102,127243796441494256620191782),(1103,138555109933185),(1104,136355549806721),(1105,1117015865105063990),(1109,1130532711971840064),(1112,41875103907923088516607593784292130848),(1115,16108044399),(1116,128657893744736),(1117,1135030266030686301),(1118,3911169165215450349574),(1119,1116994424628682904),(1121,9445818464103182475369),(1123,5192920853161189796093568453279913),(1125,1035947773277192231),(1132,2393596698779956380774731251761166),(1133,11474370243894031204366),(1134,17833685210871661313736710),(1135,1918659564040838266886),(1136,102264178425872),(1137,108203214782563297027211319),(1138,3416435),(1139,91277958146519967740510222),(1141,2941243),(1144,77380439803184168842993824),(1146,13577348635934797389872),(1147,13872496536165609381943),(1149,1117021362931564587),(1150,134706416238771),(1154,136352327213111),(1155,9335169529810549293227),(1157,9445872513896586059869),(1159,1053968763755880487),(1162,130857386713127),(1163,1008889885857603607),(1165,130857387212905),(1169,14020088508102268911676),(1170,13577366650333239574576),(1173,9298275989428407902297),(1176,1974497),(1177,130857723322555),(1178,15435489319),(1181,9076834016645281628310),(1182,9445602264933125718176),(1183,5192910935131994583077511188709528),(1189,1076466426163077280),(1193,16308986039),(1196,309520677191744295698673778750),(1202,77380550699847784580579536),(1207,139101174431901),(1212,1139545961628442811),(1214,1126035162947657918),(1215,131956429430927),(1221,1139540462862344379),(1222,9445602264931715457073),(1223,1153027619291472025),(1228,1135044561695850739),(1230,12685099179),(1232,1121528814205984976),(1233,11806425149669825052697),(1236,137453719216155),(1237,1153054010859290784),(1239,9445602264933595349049),(1245,200666509836360),(1246,916111296663022635073577566279),(1247,1949711),(1249,136905372844263),(1251,633897842784590576046266646672),(1252,1085473625619144864),(1254,66497856865312223794495628),(1257,37480832969660159670714408),(1260,8892199942722308800657),(1262,222108463186019),(1269,75566792805832744594915482),(1272,15704924331),(1274,123707608768654),(1277,8892199942722040340625),(1284,9224493568418096439486),(1285,9187347847900856320153),(1289,619043166665386350070759588010),(1294,9445818464103182442577),(1299,104464141992081),(1301,104464343318673),(1308,297140974715045566830726447156),(1309,103916332564659),(1310,1153027620096835741),(1311,130857655820397),(1313,12215263399),(1320,633901773896676373164606324913),(1322,1153056760846442686),(1323,1925262),(1324,132506252443793),(1326,1153055111042097342),(1327,104464343285905),(1328,37783396502006285545832488),(1329,9445854489604351525047),(1331,114852675792881974466011165),(1334,213309618290737),(1335,13429788193594314203180),(1336,222105711312945),(1337,16712081639),(1338,16779010235),(1339,9224227823600461496474),(1342,120409141239978),(1344,13651108582384392953911),(1347,136905506644149),(1349,1153056760309440702),(1350,792357796103220073476047437872),(1351,135255904018614),(1353,1053965470590042155),(1356,1153060609338466494),(1357,1139545961830113470),(1358,3800263490556664102922),(1359,633901773896676364367439560860),(1361,1080966174814453809),(1363,1153056760309203131),(1365,1139544861982597307),(1368,137455128633530),(1371,1139516821147680944),(1372,11806479192865621934097),(1373,16980336797),(1374,1035951071812124711),(1375,132507124244622),(1376,16175186065),(1378,16779141306),(1380,1153058960272375991),(1382,16980582643),(1386,986392784549593258),(1389,316947410253454002462004609050),(1390,1491007),(1395,9224227823600730022058),(1398,1135026963334570077),(1399,1013414380031885454),(1400,34156139337730742043279377),(1402,9150287705671201398812),(1405,8265123232005697019962),(1406,9335137998015349260457),(1410,619043166665386350070960930970),(1411,119858981978175),(1412,123157516910655),(1417,131953610063935),(1421,100065222320144),(1422,77378373754335464955224224),(1425,633901773896676373164606324908),(1427,1630362445917470779),(1433,76171514199768713148104873),(1434,1153058959869665470),(1439,1153058960070992062),(1440,1153054011328954544),(1443,9224241334398806737050),(1445,16644243545),(1448,136354475475033),(1453,137455665569970),(1455,9187491964739139371161),(1458,886400735683257500131486654502),(1474,103372086810108639601950742),(1477,9335137998014611202235),(1481,1139516821147631786),(1489,9445872510601272983739),(1490,633901773822880387468403105972),(1493,633901773675297426579960324268),(1494,42540427928838440158665487058615042220),(1497,609123930167856348504951930995),(1505,9445827471306397302967),(1507,1121502422503948460),(1509,123159933321309),(1512,85771571437601),(1513,104466155282577),(1517,9445602264933125562521),(1519,14314948153214964662301),(1520,11806479219254303875128),(1523,503638508511104933169824711686965493596200),(1525,9445840984854260048065),(1529,9445872513899807842485),(1536,9150404801458388541468),(1542,3911088090530378743835),(1552,1572927),(1565,16242229367),(1567,633901471333153051284107403440),(1571,9445602264933595545753),(1573,126456051982451),(1575,1085473625149415596),(1583,1080992565912535083),(1585,131953543487632),(1587,1966191),(1588,9335137974922652352681),(1589,9335137974922853679277),(1591,9150422813660022513722),(1594,9298275991627162722397),(1596,1134990677303369817),(1600,8855139800492855271457),(1607,8892199942722308776081),(1608,16980517099),(1612,9076892591481473736894),(1614,136355684073591),(1617,1135035761441079339),(1629,9445854491254625886398),(1634,1080994214576455824),(1639,61149356153906950567452909233089814576),(1641,2031735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577719 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca2a4c52317d5 0xb140d084c70db6 0x1b2423181b7089a 0x11fc2ca85fd015e) (w 0x686166828f095e 0x6842638a390941 0x1b1c0db844d058a 0x16542fe80af0d92)) (q (w 0xb3414784af06ca 0x11fc2318471064a 0x68418a81488343 0x1a34250822d064a) (w 0x196c05786c70cde 0xa3c25783650b2a 0x11fc2318471059a 0x125c1af819d015f))) (q (q (w 0x6da0a4c77b0f92 0x16542fe814911f6 0x11fc166849706be 0x3f20a4c77b0f92) (w 0x23c438e40fd8bca 0xb3614389ae8343 0x5ec0bc804d0971 0x5e62b08a08809b)) (q (w 0x136a192c3270c19 0x35c447435f874e 0x10fe286843e81af 0x134a226c7db0609) (w 0x17a433181bd06ae 0x11bc4e986b70d72 0x240b2812b0936 0x63c35883110036)))) (q (q (q (w 0x1aa42ca862716ca 0xc8c2cf88e50b4a 0x4ae24383f51052 0x7620b2c47f0ca9) (w 0x1ac20dec28f0772 0x17b2191c43305c6 0x1e6a1abc3a90756 0x5fc13443ab959a)) (q (w 0x1cda1dcc1c10de2 0x17242e6873b0022 0x131e4d4886c88df 0x13ce2e1846f0e79) (w 0x27434287fb0e5d 0x1c243cd82210d1e 0x1d7a110c089019a 0x1cc22a8c7650b9a))) (q (q (w 0x2c1441c44f389e6 0xb42ec82ad02d6 0x15e62ac800f05a2 0x29c2bdc09d078d) (w 0x5c44c5871d0af2 0x3c168802d0216 0x1c7407982ad0bb2 0xab4168800f005a)) (q (w 0x20e2016c10b0bb2 0x5ac27c8579917e 0x15642ec800f106a 0x130c49f416b855a) (w 0x176400782ff0602 0x163608582ad05a2 0x262c31e8cc50af1 0x41c15685d9001e))))) (q (q (q (q (w 0x106c18487948af3 0xce43cc879d023e 0x171c2bf441b95ba 0xfcc1bc87990f3a) (w 0x13542dd847d0836 0x20942218ba309ca 0x644261817704fe 0xc044e4871d044e)) (q (w 0x3c0798add05fe 0x1764156855905a2 0x5de01681070216 0x86c09a857b030d) (w 0x1764156855901d6 0xf1a09ac177005a 0x69c2bc80a714fa 0x16340bb8ab718d6))) (q (q (w 0xb409a816b168e 0x29e15682d10ab2 0x4d40538acd04c1 0x3c0858107005a) (w 0x6840798a9e805b 0x1564168827f0272 0x29e2ec82ad0436 0x1c740798211153d)) (q (w 0x86c168800f1426 0x4d62ac85d9055a 0x2adc17f80ef1989 0x29c09a810903d2) (w 0xab416885d91556 0x4e41e340a78022 0x284c38e80f311fa 0x3c10d80a709fe)))) (q (q (q (w 0x1764156855905a2 0xe0439340a7959a 0x2c4c58d82cf15e2 0xebc11041359612) (w 0x215c1c087510e5e 0x17e423986b082d7 0xf440b587990b9a 0x4d43c980cd08c2)) (q (w 0x3cc09c88530fbe 0x50c23080110436 0x6ac0c8871d019a 0xa042ec810d0dba) (w 0x284c4c5802d106e 0x3c2ac80a70562 0x23f415682d1159a 0x3c56680a70276))) (q (q (w 0xc04631893e814f 0xb442ec80f3001e 0x24fa09ac0a7055a 0x4d407982ff0962) (w 0xab416885d9001e 0x14a44bc4135814e 0x7a4591845309c2 0x24fc0fa8bf315ce)) (q (w 0x4d407f89d905fe 0x156416885d9001e 0x4d6053802d055a 0x114c27085290b75) (w 0x2fcc57381e91646 0xbfc49f84b103ea 0x156416885d9001e 0x5ae053802d055a)))))) (q (q (q (q (q (w 0x156427e81d109c1 0x1ecc211854282ef 0x22843db8abd0f5e 0x74626a8528830f) (w 0x20dc110c0bb14ad 0xab42ac82d10502 0x7442be84768563 0x1764007813b1316)) (q (w 0xb4158835f005a 0x22840668b51104a 0x29c09a81870fbe 0x1d920c3c16b001e) (w 0x61a0e8c73700d6 0xebc26d41878586 0x122453a872f078f 0x1564399872508de))) (q (q (w 0x2d4416180cd104a 0x3c10d8135014e 0xf1c3ae43d182d6 0x1cfc412855914ea) (w 0x3c3b084890436 0x3341e8806b1146 0x4d40538b510586 0x1d7a1e3c16b001e)) (q (w 0x4d400783c7122e 0x87c01883a0878f 0x20dc3d881b5029e 0x1c5c02e800d096e) (w 0xb4410d80ef0e92 0x1ebc01682ad0ab2 0x1d7c11a807b00f2 0x123c06687b7001e)))) (q (q (q (w 0xddc1ba804f0006 0x180c340807900f6 0x83431a863710d6 0x2af43af8731046a) (w 0xb0c06688250f6e 0x29c5a8816b030e 0xe1e3800f026a 0x4344be81770a51)) (q (w 0x3c1138ab7035a 0x36016855905a2 0xce409d83a707b5 0x4f441b8b4109aa) (w 0x4340d68839096e 0x123c4be852902ee 0xab42ac82d1001e 0x14ba018c02d0bb2))) (q (q (w 0x2134018404f874e 0x45c006820d0c6e 0x61c16180cd104a 0x3c09a80a716a2) (w 0x360b58003078e 0x192c0da84e509c1 0x14a431c87ef0416 0xc44be869b0d26)) (q (w 0x3c412855905a2 0x33400687c1046a 0x2d440b581870586 0xc1e38135014e) (w 0x4341138c68801b 0x14a431c8177041a 0xb44018897d0d36 0x334412802d0ab2))))) (q (q (q (q (w 0x1ccc08b8003078e 0x5ac0c382c3001a 0x3c09a80a716a2 0xc42b3868e801b) (w 0x3445187610912 0x3340c382c30006 0x209409a8b5102d6 0x2eaa001c00f014e)) (q (w 0x156441b8bad03de 0xc6007875a801b 0xf8202ec0ef14bd 0x20ec20e40798b92) (w 0x13c1e6407b891a 0x1d4c3a385c90ba2 0xa0c093813a809f 0x2e2c3d2412789ca))) (q (q (w 0x15cc2078487074e 0x16c3d58235024e 0x13c217805b160e 0x1cba027c21b001e) (w 0x13c237872500b6 0x10945c5404f8436 0x6d414088370112 0xd6431c88990416)) (q (w 0x2e143d086830cf6 0xb440278b09110a 0x209401682ad0ab2 0x2d440668031001e) (w 0x29d40bb879b014e 0x4c403d404f8ab2 0x4340d684391072 0xb415685d9009e)))) (q (q (q (w 0x121c311404f8006 0x18c57e83390e6a 0x16e23785d9035a 0x1cd41a2848706bd) (w 0x1cba031c559106e 0xa0409c808915b6 0x2e2c0e683a703de 0x4340bb879b00c6)) (q (w 0x1cc423782cf00b6 0x17645a8804f00d6 0xb4156855905a2 0xc00780a7104a) (w 0x13e07980cd0062 0x16e27b81c907b9 0x18e398806b1709 0x18c1ee805b1039))) (q (q (w 0x94203dc681109a 0x49e3d981d1103a 0x4c658384830809 0x1b4392808f1179) (w 0x19d442c84d300de 0x20940988359016a 0x1eaa047c79b16a2 0x13441ac872f0c96)) (q (w 0x23c1d3813b09ca 0x209402d868f0cf2 0x34222800307fa 0x176416882ad005a) (w 0x3bc03d86d50dd2 0x22843cd81270062 0x13c07980a716a2 0x14c2006c00f019a))))))) (q (q (q (q (q (q (w 0x1edc58487310906 0xac40da8127001a 0xc4007802d0436 0x3cc4508b51019a) (w 0x29d43cd804f014e 0x15641688b350ab2 0x1062006c0030bb2 0x2fcc43d8443023e)) (q (w 0x2b9c09b84b103ea 0x3417f8301127e 0xb4400780a70006 0xe2ec82ad0ab2) (w 0xb40018841188d 0xe2ec82d1055a 0x4462f85cd1525 0x173425e400d84c6))) (q (q (w 0x1dc42e18ca2805b 0x1e5c0a687d5001a 0x13e16a87d4801b 0x1f5400185810f2d) (w 0x1e7c2df879c80f7 0xa9c12a838e811f 0x104c18140a78faa 0x2724053810d035a)) (q (w 0xf943ea85bd0802 0x10841ac87e6814f 0x16f42b284b50f22 0x19ec3f085fe824f) (w 0x1e441ac80b50d06 0x45c1fa812703ee 0x2684396879500d6 0x164c2c882930eb6)))) (q (q (q (w 0xe9c3ea800f0b2e 0x11e409781278322 0x1e5c2de83031092 0xe241f287d506f2) (w 0x4c6027807b014e 0x1e644b284a7024d 0xf941bc87970b7a 0x29c09885470712)) (q (w 0x1ec08e804f00f6 0x161425c8218823b 0x151c08e83010552 0xf943ea85bd0262) (w 0x29e027807b014e 0x1ec08ec931025d 0x29c4d5812e824f 0x29e35f85bd00f6))) (q (q (w 0x4540e181b9029d 0x1644106820b0222 0x29c09741318b2e 0x1e5c0a6876d00f6) (w 0xdbc11f810c80f7 0x29e3ea89c90b7a 0xc0457381370219 0x227c2ac82ad05fe)) (q (w 0x1f542de89c9014e 0xc041d18a12814f 0x22842ac82ad06d6 0x1ec00680a70932) (w 0x1f5400785bd009e 0xc24c407b8286 0x157c3cd40a78faa 0x1f5407980a6826b))))) (q (q (q (q (w 0x1e5c0a6876d00f6 0x1ebc2e187c2814f 0x1aac0ee86088273 0xfd4107812d086a) (w 0x29cc3e181170676 0x164c2c8879b0262 0x125c3cb81470b2e 0x1f5405380110a56)) (q (w 0x4c65398138825b 0xc43ea413b822e 0x34001889e8063 0x20e209ec7d5024e) (w 0x16f4139827b0fba 0x5ae3ea82d1001e 0xb4453b8b470219 0x95c0eb41778faa))) (q (q (w 0x3c2de82751072 0x50c0b589eb0faa 0x4f4093800d05a2 0x1220b5c7d5001e) (w 0x1f542de8177071a 0x157c28e897c8093 0x34168816b02ef 0x1f54053813d024e)) (q (w 0x34168817682d7 0x1f54053813d024e 0x1f54154808282ef 0x61e27987d48107) (w 0x9f41e780bb0dc5 0x1e6c04188bb0f5a 0x5ac0bb8b3315aa 0xb440a18031019a)))) (q (q (q (w 0x3ac0c380e5001a 0x4424785c300f6 0x49c3ea80a7027a 0x18e4354812c8177) (w 0x1e6c05a86830cfe 0x29f408687ad150e 0x3417981ad0352 0x50c018818700d6)) (q (w 0x4f400880eb18f2 0x1f5403d8127014e 0xa12006c0bb0b86 0x49c3c9407b8052) (w 0xb43d8400d801a 0x87c3f2833a805b 0x1d7c2e18768814f 0x104205dc7d5001e))) (q (q (w 0x164c1fa84d306e2 0x83c353861f11ca 0x164410f862110aa 0x311a093c1170b2e) (w 0x16f4035818705aa 0x215410780bb0faa 0x2ec10f81170c42 0x95c0f7864d0272)) (q (w 0x165c2c8889f021a 0x6a40d68191036a 0x1f5400680fb0faa 0xbfc0f4810c81f7) (w 0x3ec2de804f02b6 0x3ee3ea81ad0352 0x4ba096c00f1021 0xc3ea413d81f6)))))) (q (q (q (q (q (w 0x16f407982ff025a 0x2942096c13d0faa 0x3c2de855911fa 0xe8c0ed83a30faa) (w 0x1f54007812d1142 0x1f5416a813d01f6 0x3c001881081f7 0x3ec3ea804f05fa)) (q (w 0xa1424c412d8b7a 0x1f5407d830102b6 0x4f6014812d0b7a 0x165c2c9859111b1) (w 0x227c05d813d0276 0xbf4113815b0932 0x343ea85bd0602 0xb5409680fb036a))) (q (q (w 0xab451d40fb8faa 0x4ee3ea800f025b 0x1f54007812d025d 0x13040eb413d81f6) (w 0x7ac3ea800f0526 0x4b4047813d01f6 0x4f607d87d5001e 0x56e3b885c30ef9)) (q (w 0x1f54007812d0931 0x1f540e980b8825b 0x3c51d40b9913e 0x16d4024416b8faa) (w 0x20c0d68b33131e 0x5ac138827504e6 0x4f4096813b113e 0x1263ea85bd01f6)))) (q (q (q (w 0x227c0d6848f1665 0x1245ad40fb8faa 0x170c3c9412d913e 0x187c42e826d02ea) (w 0x165c2c989bf031e 0x2ec08b8287001a 0x16c42ae808302b6 0x1f5407280fb025a)) (q (w 0x123c2108c3e825b 0x9a432386a90676 0xbcc096879b0382 0xb400687d50b7a) (w 0x20c0ad80bb050e 0x2634378412d81f6 0x19144358855043e 0x16f40e082690c8e))) (q (q (w 0x83209dc1170faa 0x1644322885500d6 0x236c106413d8b2e 0x211c06380650052) (w 0x89c09e826d0112 0x165c2c985910606 0x4b40c381170b7a 0xa1c07d808302b6)) (q (w 0x3405d87d505aa 0x4340fc84de827b 0x1e6c28e813d02e6 0x124006812d0276) (w 0x1f5416a80bb113e 0x3ec041815b050e 0x1e6c0fc8700825b 0x3ac424813b021a))))) (q (q (q (q (w 0x20c0ad812d04ba 0x227c024800d01f6 0xa1c3ea82d50176 0x10dc0f880b88107) (w 0x16f404181390a3e 0xe342a74083913e 0x227c12b82ff01d6 0x16f43ea82d50106)) (q (w 0x56c03587f08173 0x1e6c05c85af106e 0x1242cb85910446 0xbfc07581870216) (w 0x87c3108855022e 0xbf40c88a730272 0xb54041889f04ae 0x2ec00685bd0faa))) (q (q (w 0x1e6c28e84fa8173 0x4e405c8421014e 0x95c17e819114e6 0xb4024800d0b7a) (w 0x1f5416a80bb113e 0x1ac05d402d8106 0x21ac03d818e814f 0x61c053820d0c6a)) (q (w 0xc0417e80eb044e 0x45c07d810d0352 0x16f42cb85930b22 0x1f5416a80bb001a) (w 0x227c098802d0106 0x1ee0798300805b 0xb2041c2d11639 0x138c3cd402d9262)))) (q (q (q (w 0x2d944758268814f 0x2e62c985910382 0xb400889310881 0xb5403d402d8faa) (w 0x1e6a03dc7d50b7a 0x17343c940bb8c52 0xb43cc40fb80f6 0x27c45c940fb81f6)) (q (w 0x1ddc2e68770825b 0x3c03585508263 0x17343a441398faa 0xa5446f413b8e9e) (w 0x78c4b7813b011a 0x82c0888115044e 0x188442a8591041e 0x1f54007802d0aa2))) (q (q (w 0x187c42e826904de 0x164c00685970316 0x1d5409c81868277 0x4ec03280890faa) (w 0x70413784d100b2 0x15441d1879b0262 0x139400785911142 0x16f42d8802d14a2)) (q (w 0x62c30f88e510ba 0x164c00685970322 0x1f5402480fb025a 0x4ee01683948273) (w 0x4ec2a280130219 0x3cc17f813703ea 0x16f407d8a510272 0x16e42d8802d0faa)))))))) (q (q (q (q (q (q (q (w 0x4ba009c02d025e 0x13743cd40fb805a 0x16c42de8b3e8273 0x92a09ec5b90b6a) (w 0x1e5c3ca81c1022e 0x13743cd876d0eb6 0xa1c024800f027a 0x1f5400980fb055a)) (q (w 0x3ee07983028027 0x4e01680130729 0x1f5412d85b90e09 0xe24039413d8276) (w 0x16d400782f307c6 0x1f5400980290b72 0x96c09e80fb0276 0x4ec2dc87d50b7a))) (q (q (w 0x43415c836a8027 0xb43ea8013025e 0x2942009c13b0b62 0xaf402183010a8a) (w 0x4bc3ea825d0b7a 0xb43ea80f31296 0x4c09d85b90b62 0x49a009c02d017a)) (q (w 0x17343de40438382 0x147c20a40738f5e 0x1f54007811e81f7 0x4c07d843b083e) (w 0x4c402180730a3e 0x1e6c3ea8049025a 0xb400681910746 0x1d14259876c80e7)))) (q (q (q (w 0xd3c1d383bf078a 0x89c17b8137198a 0x16f431987d5001e 0x4b401683a30f36) (w 0x1f540398b5f0092 0x6ac1f382fe81f7 0x1cc07d80ff034e 0x18ea039c7d50b7a)) (q (w 0x1cc03d40fb8aa6 0x1f5416a802d017a 0x1f54007875b0f2e 0x10c24e80b880e7) (w 0x1e5c3b68795022e 0xa1c016800d0f32 0xc43ea8073055a 0x3428f8a8e801b))) (q (q (w 0x4e400987d5001e 0xb4097813b0092 0x682009cac5001b 0x272422f810d054e) (w 0x1f542de848b06de 0xb4001812e805b 0x4e00687d50026 0x3400985550239)) (q (w 0x4e3ea80f3009e 0x23c2e384550f31 0x3400984450f3a 0x1e4c2e1879e801b) (w 0x2f400687d50022 0x360068441001a 0x1dfa009c0db0e59 0x34205402d83e6))))) (q (q (q (q (w 0x95c2ef80828063 0x15cc48584da8087 0x1e6a024c00d070e 0x15743cd404f8a4a) (w 0x1ee28e879a80e7 0x140a041c55b0f35 0x34176408f8982 0x2f600682e68173)) (q (w 0xf7207fc00d07c1 0x154c3cd411d801a 0x4b627c879a824f 0x14e2097c00d0a6d) (w 0x342994131801a 0x4ee00685348273 0x127a09ec00d0945 0x342b8415b801a))) (q (q (w 0x5ce006857682d7 0xf7a0bac00d0941 0x341ec4177801a 0x686291879a830f) (w 0xba20d3c4c10a51 0x3425241a9801a 0x726006884a8357 0x241a0e6c4c11125)) (q (w 0x3426d41d18982 0x75e4a9879a83a7 0x14b20edc9990f35 0x342b341dd801a) (w 0x7ae006857e83d3 0x16720f7c00d0b29 0x342cf41f3801a 0x7de00685a283eb)))) (q (q (q (w 0x179a0fcc00d0b49 0x342fa420b801a 0x86e00685f68433 0x1e6a111c00d06c5) (w 0x29743cd423f94aa 0x600680008497 0x892128c00d0c39 0x3431142258982)) (q (w 0x96e006862484ab 0x1952131c00d0c59 0x342fd4271801a 0x9d65e1879a84e7) (w 0x218213dc4c11749 0x7543cd427d8982 0xa06006865683ab 0x1a5a141c00d0d11))) (q (q (w 0x184c3cd4293801a 0xa9e5f5879a852b 0x1a8a080c00d0201 0x3435842a9801a) (w 0xac600686b4855b 0x30ea15cc00d0865 0x3426b42bd8982 0x816102879a859f)) (q (w 0x13d2173c00d0dcd 0x130401542e9801a 0xbb62608c9c8057 0x1e6a17bc4c10ce5) (w 0x3404242fd9932 0x48e0068122810b 0x299a181c00d0dd9 0x341784345801a)))))) (q (q (q (q (q (w 0x666006819885e3 0x1e6a020c00d0081 0x3401e42bb8576 0xca60068328807b) (w 0x10f21a7c00d088d 0x343fb435f801a 0x876006821c86c7 0x1fe2163c00d058d)) (q (w 0x13643cd436b801a 0xdde006886c86eb 0x20a217ac00d05e9 0x34056438d801a) (w 0x862608020815b 0x1ff21c7c00d0a95 0x342e24395801a 0xe8e00685ce8743))) (q (q (w 0x17021e3c00d100d 0x342e543cd801a 0xf460068572879f 0x11a1ecc00d0ce1) (w 0x342804047801a 0x56006801487b7 0x2ba1eec00d08b9 0x341dd40af801a)) (q (w 0xf7e2a4879a8777 0xdb2101c00d0405 0x3406b436d801a 0xf86006843e81af) (w 0x592095c00d0255 0x340de4165801a 0xc8e0068322837b 0x16a1f1c00d098d)))) (q (q (q (w 0x1304031400d801a 0x18e07d879a80b7 0xf1a07dc107118d 0xa8436c422f845e) (w 0xf9609381d48543 0xf9e0fc83f50c29 0xfce3d0837f0f55 0x10063ba825b0ee5)) (q (w 0xe521f3c51107cd 0x17f40dd86d103ce 0x1c340ba41e783de 0x155c3c84405827a) (w 0x42608482488817 0x1dd43b9833b0ead 0x103e19d87588493 0x10463b88afb03a5))) (q (q (w 0x1e1a209c6d706c1 0xf3a207c785081e 0x2441af441b8382 0x3460688504883b) (w 0x9a220fc3ad04e5 0x684547442591f6 0x10ce04482e6885f 0x1b5c357883106c1)) (q (w 0x8a4116860b0be6 0x10d603d81d486c3 0xee221cc1a103a9 0x24c43cc443b85c6) (w 0xd641cb80b4887b 0x10fe1ac8610872f 0x48a220c09506ed 0x139c105412386b2))))) (q (q (q (q (w 0x1db45e5841c8417 0x1072223c7450f22 0x1cc43978729075e 0x1ac43c43af8e4a) (w 0x71e36781c6883b 0x1c4c3c980df0efd 0x11561458be688a7 0xcf41d4860f087d)) (q (w 0x9540e986810686 0x16a19ec5130a82 0x16e340884d023a 0x6a21a1c3590ce9) (w 0xd641ca43a98462 0x7bc32d80bc88bb 0xd7c2b68394817b 0x7041ac851505ce))) (q (q (w 0x248c44081f488df 0x118c1f3447788fe 0x126616c8bd288f3 0x1dac3b9851107b5) (w 0x70415a449d8eee 0x1e5c08b825a893f 0x2032250c75b0f2a 0x3d615582d101ea)) (q (w 0xa0c2f4829117bd 0x106c0e0808d0116 0x11a045c111022a 0x2ea046c2870112) (w 0xd940f240bb8bb2 0x12bc23b83c70526 0x57430c41e588fe 0x177c03d85ba8523)))) (q (q (q (w 0xd961bc81bc8557 0x10c2067c0cf0379 0x6f6098812f09d6 0x19440fe8583078d) (w 0x1e2251cc2103d2 0xe0407f407986fe 0xef414c823681ff 0x6a40948056846f)) (q (w 0xb0c32d85fd0392 0x1ec2ef82a680af 0x72628f8b3e8353 0x10ea117c2c3045d) (w 0x30c01482c705ca 0xbc06142a7819a 0xd6415040e981d2 0x17616a805c8877))) (q (q (w 0x129640e8c810239 0x62a0c6c2c30319 0xb0c0c4418b8586 0x63e161818e8313) (w 0xb2205cc2c30171 0xb0c10642c98586 0x8261618208841b 0x74a107c2c3041d)) (q (w 0xb0c27441d38586 0x12be1618958894f 0x1a72258c2c30a0d 0xb0c0ee44b38586) (w 0x7a616181e883bb 0x7ba0f5c2c303d5 0xb0c0f941ef8586 0x7d616181f483e7))))))) (q (q (q (q (q (q (w 0x7e20fbc2c303ed 0xb0c12a41f98586 0x96e161825a84ab 0x193a131c2c304c5) (w 0xb0c13944b58586 0xb2e16182ca84e7 0xaa2149c2c30525 0xb0c15642a98586)) (q (w 0xba616182e8855b 0xc0a015c2c30055 0xb0c28243038586 0xc2616183088973) (w 0x22c2043c2c3010d 0xb0c1a744bd8586 0xd7e161835e869f 0x11a218ec2c30639))) (q (q (w 0xb0c1b144698586 0x1306161880086c7 0x21121c6c2c30719 0xb0c1c744c38586) (w 0xe561618394871f 0xe8a196c2c30659 0xb0c1e343a38586 0xf4616183d0878f)) (q (w 0xf620dfc2c3037d 0xb0c12f43d98586 0xf6e16183da84bf 0xfea1eec2c307b9) (w 0xb0c1dd43fb8586 0x12a616184a88777 0xdb2101c2c30405 0xb0c06b436d8586)))) (q (q (q (w 0xc8e161832281af 0xf82095c2c30255 0xb0c01843e18586 0x12616180488063) (w 0x111a250c2c30941 0xb0c19e44478586 0xea616183a8867b 0x34223cc2c308f1)) (q (w 0xb0c20840d18586 0x107e161841e8823 0xeba23bc2c308ed 0xb0c1f343af8586) (w 0x131e16188e687cf 0x79a200c2c30801 0xb0c05e41e78586 0x11be161846e817b))) (q (q (w 0x79224ec2c30939 0xb0c22e41e58586 0x117616c87788587 0xf9a0dfc51b037d) (w 0x120423c43e7890a 0x106e28a841a88f3 0x122015c5090055 0x7141e740498a1e)) (q (w 0x120619c8272838b 0x1a9207dc0fb07d5 0x15841cf43eb85d6 0x1c4c0cd82c889a3) (w 0x132423a42c98efe 0x1ac1e881dd03ee 0x741354475846a 0x142c09844c984d2))))) (q (q (q (q (w 0x135637287868263 0x982009c0130e25 0x178c0078075008a 0xd4c4fd893d178e) (w 0x120c3cc85e30362 0x2ac025404585aa 0x323c0178a27069a 0xb5402287df0362)) (q (w 0x12c0268026808b 0xbc1a681b113b2 0x33416a80451902 0x1e22013c48300ea) (w 0x37423e80271582 0x36c38940278906 0x1e72013c72d004e 0xc045058287038e))) (q (q (w 0x1e443cf83ad189e 0x1db417580459922 0x92c5ed835301ea 0x3c24187990bc6) (w 0x1db2026c4890f2a 0x13404b8099008a 0x178c1a98bdb0496 0x1d6c01387950f32)) (q (w 0x122424180cd001e 0x962013c4870f2e 0x9a022c5e3035a 0xf4c2298bd105aa) (w 0x21e41708268804f 0x7cc0f788550bfa 0x16bc547404d8382 0x564248830700eb)))) (q (q (q (w 0x24c422140db83f6 0x1d143c989cd0bd6 0x3761d383b3075a 0x6b6136885b0ff5) (w 0x1d12030c06700c1 0x6b404480610122 0x3c3bf828f01ba 0x39c254872c80cf)) (q (w 0x139c1a4874501c2 0x33434a888d0f3a 0xa3c289835900ce 0x15543c8879f011e) (w 0x5bc0b684150ac2 0x1244183810b020e 0x149c3bf815902aa 0x50c06d875b001e))) (q (q (w 0x8140aa40678eda 0xcf2033c06702b2 0x1cb43c987130702 0x1e4407080e701c6) (w 0xa7c164408f819a 0x1dfc05480f10f3e 0xe2a048c0cd001e 0x35e3c980d70672)) (q (w 0xff404787450122 0x144c243800f0efe 0xaa432882110f22 0x1d1406b8790811f) (w 0xecc1d8843c8123 0x1d1404880a90f3e 0x1e44243800f0efe 0x24404b80608123)))))) (q (q (q (q (q (w 0x144c15486ef011e 0x63a030c10b0422 0xcdc3e38029021e 0x1843cb408f892a) (w 0x75c0a9816f02da 0x12ac2dd406180ce 0xab2048c491082a 0x2443cc8483033a)) (q (w 0xb5c0eb81430a26 0x24cc2b1800f0efe 0x1f1c033810f0a4e 0x18603081570922) (w 0x55c083811f0305 0x246c0ba4091891a 0x7a415686c1021e 0x11843cc8483033a))) (q (q (w 0x1dfc0e88933096e 0x50c54781a10006 0x1d6c3ce850f00ce 0x124404840d780c2) (w 0x24603080d70b6a 0x24406bc51f07d1 0x11fc21e409180c2 0x376108806681b7)) (q (w 0x117403e834b0165 0xecc1f887450536 0x1cb407685a9074e 0xd6428f879d0416) (w 0x28fc3cb407d8eb6 0x2ce44082f102d6 0x241420c8a4301f9 0x4e40978421044e)))) (q (q (q (w 0xde403e80b30dc2 0x1cb427382d90a2a 0xd6428f879d0416 0x2454106407d8eb6) (w 0x1b8431889050276 0x117405980f500ca 0xfbc1e483a7012e 0x16a428a80ed00fa)) (q (w 0x1e74105872d09ce 0x1e7c3c883590a3e 0x18040c3407d8eb6 0xeb41bf80b30d22) (w 0xd64273807d0f26 0x1e7c3c8851f0f3a 0x10bc547875b0a2a 0x244030806701ba))) (q (q (w 0x1940654061892a 0xca408b8029041e 0x11f40f988550b72 0x1d6c0da82790a32) (w 0x1e540a181d7014e 0x19e2da85b100c2 0x16ac2dc85b5154d 0x24609583e680fb)) (q (w 0x15a403e87970942 0x1e54288811703f6 0x2ce2478798814f 0x1e5406ec79708f2) (w 0x50c053879f154e 0x1842d585b90b6a 0x1f406e40a780ce 0x12d203ec7950f3e))))) (q (q (q (q (w 0xe9c129872d0702 0x48440c879300fe 0x5c40b680a904f6 0x16ac23e810b020e) (w 0x3c3bf87950a22 0x19c053875b00fa 0x55a033c14300c2 0x16e42da8067154e)) (q (w 0x124c0ac40678b56 0xc1c0ac406780ce 0x50c4df832880fb 0x1e543ad8067014f) (w 0xbc38940a980c2 0xcdc014818b0336 0x3c3bf81f910d6 0x122403381430152))) (q (q (w 0x2a603087950a22 0x376041813502b1 0x1d6a076c0290651 0x37403e81d7014e) (w 0x1843ca80a900ce 0x19e07380c880c3 0x26415c82990e89 0x14f4394407d8112)) (q (w 0x21a04cc77b18de 0xe1c18140a7874e 0x772054c72110fe 0x14540e082e7059a) (w 0x39e31c820e81bb 0xae40a2814b11b9 0x3d60f785fd04d6 0x10b455e80e703dd)))) (q (q (q (w 0x3f6032820c81cf 0x1c72083c4210775 0x1eba08fc2d5133a 0x4863c2871901be) (w 0x752097c1490fad 0xabc05841358106 0x22740f9405f80be 0x58c0b940b186da)) (q (w 0x56c0ba810507ae 0x13bc2338a610cce 0x11a42b5815a8277 0x8ac09c813b0682) (w 0x220436086df0466 0xdfc0fa81e90606 0x95450e83028273 0x52660684ae8277))) (q (q (w 0x26003800904b5 0x7600e801f0719 0x49609481250311 0x74a094c28f045d) (w 0xa2c18e40a7814e 0x55e29d824082a7 0x139c00089bd06e5 0xeb428684b306b2)) (q (w 0x90434786fd0cf2 0x10fc330835682b3 0x9543408373061e 0x10ca0adc1f703a6) (w 0x64409d4163850e 0x5b6030845e82d7 0x4e20b7c28f03c9 0x3040c641398846))))))))) (q (q (q (q (q (q (q (q (w 0x20c0ed40c1831e 0xc540de41718342 0x1e841f988f700f2 0x186a03cc7ab0462) (w 0x10c418141838bde 0x64c0a68056830f 0x27e14b809e80af 0x4be2c18231025d)) (q (w 0x63e3de86c30ec1 0x17cc59386bd0719 0x1d343a583f5029a 0x3e62f080f8835b) (w 0x23d40d581670649 0x108c11c823d05be 0x29bc1c289ba82cf 0x9cc0e982b30626))) (q (q (w 0x6f6189846a8357 0x59e362816707b5 0x1342043c379010d 0x2b605681c7874e) (w 0x2e20b9c45b02e5 0x145420f40b98346 0x68e3b7877d0eae 0x1f0a05cc22d0171)) (q (w 0x139c3d541d1858a 0x2fa0f2c4cf0f5a 0xc143cb40bf8aaa 0x1f442ec80be840b) (w 0x1ecc05a83ad0cf6 0xe5205fc3a7042e 0x19943b4420b89ca 0xffc3b1876502fa)))) (q (q (q (w 0xe64106422b9896 0x8be22581170322 0x53a048c4790121 0x70c0dc80910616) (w 0x9241078401084e 0x1dd43ab8773022e 0x1a40f986a710aa 0x4e43be40698b0e)) (q (w 0x4e638387c28123 0xdda119c2d51455 0xe4417f42398296 0x1b440448287108e) (w 0x8f616a81c10836 0xca2095c12b11c5 0xde0a6844b006e 0x211a12cc359095d))) (q (q (w 0x89c03282ff02c6 0x70416a86f1041e 0x2a0404989dc82c7 0x584058425b88de) (w 0x2ea0b0c8f5043e 0x23418040bb892a 0xab40148191018e 0xb540f78627098e)) (q (w 0xdfc0ac408d829a 0xcac0b481bc82b3 0x29408e8177068a 0xd54302884d0dde) (w 0x1b6415086491012 0x1dcc3a58707007e 0x5ca052c7a3075a 0x1c1c01f826d0286))))) (q (q (q (q (w 0x5643c841438ee6 0x8dc3a341598f3a 0x5a63b787ab07e6 0x6ec0f3839304dd) (w 0x7120b9c1ef0bfa 0x5cc0828a9d0126 0xf9c22884650636 0x44c0fa86b307fe)) (q (w 0x58a089c7610232 0x14543ca876d022e 0x47c08581548233 0x145454081e48217) (w 0x7c417f411f8382 0x10dc0f6810d04ae 0x5562f1851f06de 0x232095c12b164d))) (q (q (w 0x5ce3ca808d822e 0xcda0bbcc6f0821 0x6ee249832f12fe 0x8cc11e83510735) (w 0x7bc04486390bfa 0x1e6423f85150836 0x176405d8172838b 0x1f41d2417385aa)) (q (w 0x27c111407380e6 0xc641a083a108ee 0x1e4420f83ad0482 0x1e7c231844f00e6) (w 0x1b0437786b302e6 0x7dc0f481f5109a 0x1e4c0e2814d08fe 0x6ec3cb87990a36)))) (q (q (q (w 0x40c20f40738eda 0x16bc2568791082a 0x2ac40ef82eb0f3e 0x18428d8793096e) (w 0x1cc247832f0672 0x1e5411e842e80fb 0x7bc19486390bfa 0x1f43cb883d029a)) (q (w 0x3c142848f0052 0x1cc2f1876d0a36 0x3600684a480e7 0x107203ec381075d) (w 0x27e3d5872f046a 0xe0463c843b0e5d 0x1d1a0e2caed0ea2 0xef41a240018002))) (q (q (w 0xcec24d844a83cb 0x7bc31383f5164e 0x7d435981f30d4e 0x202c12a41e78a2a) (w 0x2d442ba81d283db 0x155c28a807301d6 0x1c3c1a380fe83e3 0x7dc42687770e52)) (q (w 0x14fc0f640ff8a2a 0x74c1d384ca83db 0x133c0af822389ca 0x7240f683f503ce) (w 0x155c0f880ff0382 0x3bc16a80eb0f2e 0x7cc36985d900e6 0x3207fc5150376)))))) (q (q (q (q (q (w 0x7dc42680ff00fa 0x39407780eb0a2a 0x118c0f2407d80e6 0x1d041a384c281ff) (w 0x7263bb877d0e1e 0x7961a380ff0e45 0x57e3e8815f01a1 0xe3c15181e50e6e)) (q (w 0x7a403e86ef0392 0x6ec3cb8515116e 0x1cc07280ef01d6 0x53404582ac80fb) (w 0x1dc43a488b90102 0x1e5c07780e500fa 0x1f628a80730376 0x32040c3f709a5))) (q (q (w 0x3945a881d3038e 0x7dc42680eb01de 0x354321400d80e6 0x1c2c392874b0ea6) (w 0x71e11083a48117 0x79e12a84c31255 0x1c8438484230151 0x22c0f3880b068e)) (q (w 0x1f443f680d08117 0x22c39b874f0153 0x3628d800c8117 0x3c00684390fbd) (w 0x3c21a807d0106 0x363c9807d0106 0x13dc40582e90e41 0x7dc4268b5104aa)))) (q (q (q (w 0x3ac00688210a36 0x1f42b4807301de 0x1f3c11183d081a3 0x49c06887370fda) (w 0x208428d807d0bb2 0x22c03980eb001a 0x208407580ef01ca 0x22e28d800d00e6)) (q (w 0x22c03e82d50175 0x1bbc0f281e68117 0xa8c12a40d183d2 0x2a439b40f781ee) (w 0x3940e480f701a2 0x1cc04580eb01de 0x22dc28d800d0f2e 0x3c1f2408b801a))) (q (q (w 0x1f603e808b00f6 0x7a437781e5071d 0x1c2c3a884f68117 0x22e0fb884d0116) (w 0x22c39b815f0e9d 0x3ac07780e50392 0x1e5c039807d0a36 0x343cb8487001a)) (q (w 0x1f6648800d8f26 0x4741d384d11175 0x2d44045c1f7109a 0x146c03980e501d6) (w 0x12243f440a980fa 0x262068c07301d6 0x1d043bd83bd09ce 0x100c37840998efa))))) (q (q (q (q (w 0x1f0c3eb82350262 0x1fbc34d86390e7a 0x101c1b940f78d26 0x19e40b480a5023e) (w 0x16c34780f70daa 0x69c5458aed023a 0x178c24b800f01a2 0x2a416a8445001a)) (q (w 0x146c03e80990382 0x34603980eb01ca 0x50a07bc4890f85 0x17f444081c70912) (w 0x122c08e869b0d22 0x2d4407b808301ca 0x1f405480d101d6 0x22ea054c073001a))) (q (q (w 0x39405483a7073e 0x344041807d00e6 0x1c9410d872e8153 0x70417581c481a3) (w 0x3ac045862b01ef 0x1f428d807301ca 0x3dc075862a8117 0x1f403980e501d6)) (q (w 0x4c6244877281ef 0x50e39e83430f59 0x1ac1238409041d 0x1a140a180a501a2) (w 0x18dc32486f70cf2 0x2bb408e805b0d1e 0x3dc09881c105d6 0x111400684970116)))) (q (q (q (w 0x146c03980e501d6 0x1ec17e407d80fa 0xb5400680a900fa 0x15841e58b3e80fb) (w 0x18dc091809e8117 0x2645a8800100b6 0x14541fe80eb088a 0xb540458aed0496)) (q (w 0x39403e8c910bc6 0x122c4e1800d00e6 0x122000c00d00fa 0x8d42ab813b05e6) (w 0x1ca43bd8c6f02ee 0x3400885e300e6 0x21fc0b587208093 0x9540a68037043e))) (q (q (w 0x1e5401bc1ef0c4e 0x445a884870092 0x146c00087970bc6 0x3bc075800d091e) (w 0x130a024c07301ca 0x146c3be874105f6 0xf9c0c888c280b7 0x4e40a6844b0676)) (q (w 0x178c02d81c10506 0x394006848f0f2e 0x1a9c0f7862700e6 0x4024851b03e6) (w 0x1d0463784b880b7 0xcfc1a2407d8efa 0x24ac57a80fb077a 0x178c22580370322))))))) (q (q (q (q (q (q (w 0x7a437781ef0c4e 0x1f0a01bc51b00fa 0xdc3a587e90972 0x34247851b0f2e) (w 0x39407782d501d6 0xde000804900e6 0x6a4576860104e5 0x123c28d805b006e)) (q (w 0x12403980e5001a 0xde0008797090e 0x2d44024c60104a9 0x1cc07580110a36) (w 0x121c0068037091a 0x1c92008c0010f2e 0x106c14180a308ea 0x22ec63a83df0382))) (q (q (w 0x146c5a8807d03a6 0xdc24680110f2e 0x3ac00685e30002 0x34539807301ca) (w 0x43cb8487006e 0x3604182aa8003 0x2b12000c0010f25 0x243c0b140118aaa)) (q (w 0x7bc2fe8639047a 0x146c41085e50eda 0x5cc3cb403781e6 0x3cc28d80370eda) (w 0xde00080111042 0x1dec551842302c1 0x1b040f786270eee 0x77a02dc11703d2)))) (q (q (q (w 0x127c3e1407390ce 0x1f63b987c110fa 0x3cc16a806100e5 0x224237408b8bca) (w 0x1e5c079808c8133 0x22c410876d0f2a 0x146c00085e5006e 0xdc4988000806f)) (q (w 0xe401a818c806f 0x1dec04887768073 0x6ea045c51b0ee2 0x2ac16040919922) (w 0x24f402584bb02f6 0x8cc1a681b113b2 0x12e2f182d5005e 0x27e3c883fb0f3d))) (q (q (w 0x1e7201cc0390e25 0x45c0258039013e 0xbac24481ef0c4e 0x146c04880cd0376) (w 0xe63ca87930002 0x1943ef80dd0ed9 0x8cc02e804b0112 0x400885df019a)) (q (w 0xb5401c8493001a 0x177c06681188123 0x18e416a8493001a 0x428d803903de) (w 0x122401387ae801b 0x360008091001a 0x333a01cc34d0475 0x2343b64091816e))))) (q (q (q (q (w 0x3343ca84870a36 0x23600687970002 0x8ba045c08b0ee5 0x2240328047050e) (w 0xca401480c70192 0x7bc31c862705aa 0x75204fc14d090e 0x3c01786cb00fa)) (q (w 0x177c2d485a705aa 0x3fc3a280910bb2 0x27c3d787c30f7a 0x1b0437786d30116) (w 0x177c2ec81e903e6 0x1e5c243808d0bc6 0x428d80cd001a 0x19402e81b2801b))) (q (q (w 0x89c51e8879026e 0x1db4223896f057e 0x7bc31c82f71922 0xbac16a800d0496) (w 0x804161407d8a36 0x1dbc27384b1016a 0x21d4011877b0efa 0x8e2045c51b03e6)) (q (w 0x1b406285ef0112 0x24c3c8408d80ca 0xfdc34f808d01ba 0x22c0b1811f022a) (w 0x7cc31c86d300fa 0x3341fe851b03de 0x92c17584450002 0xe5a03ec2d5001a)))) (q (q (q (w 0x1740448065017e 0x1ecc10b80270466 0x406687a70eee 0xb54006824b05d6) (w 0x9a02ec07d0906 0x32443c980cd0096 0x9e03e805d0002 0x1ac06280990e5d)) (q (w 0x97443c814300ca 0x8ca025c2d5044e 0x271c14382810112 0x21d416a804b05fe) (w 0x7bc31c81c103e6 0x96c3dc404b8a36 0x58c08a804b0f42 0x7cc31c86d30eda))) (q (q (w 0x11141fe851b03de 0x4066849102aa 0x92c409827d1976 0x319c006802705aa) (w 0x334248802702aa 0x9e16a800d0002 0x17f4025c23d0ed9 0x146c06681ef0c72)) (q (w 0x4013883d0f2e 0x40d083ec8003 0x16ac4074001801a 0x42f185df0b52) (w 0x6007875b001a 0x18e42fe804b0f2d 0x5b2006c51503de 0x12e24a80278aaa)))))) (q (q (q (q (q (w 0xb542f2810b00e5 0xdc000804b01e6 0x2ea025c0011262 0x179401b804b001a) (w 0x3600080f305aa 0x1e7c3cb83390619 0xcdc21e876d0e26 0x12c20b800d065e)) (q (w 0x360008037092a 0x1ca013c493004d 0xb5401380611262 0x3406680010bca) (w 0x1e540d083e8806f 0x1db43cb809f047a 0xdc0f786390bfa 0x3c00680cd0a36))) (q (q (w 0xf92006c0010bca 0x1d40b640378342 0x36c3cb800f0097 0x4006847d0206) (w 0x622000c00f0eb6 0x2c43138145032a 0x3608b842303de 0x1a3c1bf80ad0979)) (q (w 0x443c1851b03d2 0x43c284890002 0x545608722801f 0x176118851b0f86) (w 0x1c3c470834d0665 0x1e8a00ac773002a 0x12241bf80ad02ae 0xa3c32c83c7109a)))) (q (q (q (w 0x146c02e80150b42 0x8c40dd848b0022 0x30a007c793001e 0x56044826701da) (w 0x3d202ec0010efd 0x1bc00a832304ca 0x10ac33b820d00ca 0x12240f783030c72)) (q (w 0x146c3be87c3022e 0x2f2035c231019a 0x14c0e5829d0326 0x10ac2788677041a) (w 0xc0c25881eb0c72 0x1dcc08b848903de 0x3d2039c2310a36 0x1940378075802a))) (q (q (w 0x18e408b8677041a 0x8c405e819703de 0x19ac1fd805480fb 0x10c45388311062a) (w 0x13bc278819300fa 0x12c40f580bd0d02 0x8c41bf81f70606 0x1ac0398103051e)) (q (w 0x33424b80110a36 0x6ec007805d06fe 0x1ae244807c80ab 0x1e0c3d787b9051e) (w 0x3c06680550ee2 0x3e008851b0002 0x156044806501d1 0x194037819700e9))))) (q (q (q (q (w 0x18e410680bd0412 0x1e72039c48903de 0xf14043400f801e 0x83a03ac5d70426) (w 0x18e40e082b506e2 0x1a9c12786d303de 0x1e3c08b800d03e6 0x43b587850f12)) (q (w 0xb3a006c7df0a36 0x1f0a03ec77d09ce 0x21e408b8369056a 0xac03e86f10382) (w 0x7bc31c81e90dbe 0x146c3ef81f30da6 0x2f413281888057 0x189c00087db00b6))) (q (q (w 0x7bc31c81170412 0x16c249841680b7 0xac28d87df001e 0x44222800d0462) (w 0x1ef45f087c2801f 0x34118800f0ee6 0x146c22281e90ca2 0x1db2006c7df0022)) (q (w 0x45c02e82310de2 0x146c24481ef0c72 0xae041816c801f 0x1e54006848b001e) (w 0x1bc165400d8f3a 0x3e08b820f037e 0x64148405b84ca 0x1f63b982b1043e)))) (q (q (q (w 0x704145800f17cd 0x2e41ed81e300fa 0x7a4328819d0d8a 0x1b4c0f786390c4e) (w 0x5b2007c51b03e6 0x14c0c140838926 0x64002815d02a2 0x87c3788209041a)) (q (w 0x2f9a00cc1170562 0xa2c37882890222 0xc400c87730382 0xc2043c19d0a36) (w 0x1f200cc19d0032 0x67436280b90452 0x43b58777093a 0x7bc31381e90ca2))) (q (q (w 0x17a203ec51b0fbe 0xac40df820f000a 0x5145f385f1022e 0x8b411484c904d2) (w 0x7040ce808705c2 0x1a5400740058a36 0x1cda043c51b0a56 0x83c1d182e700aa)) (q (w 0x1f4423d828f0252 0x7ec000877f010e 0x111403e81c1004e 0x343ef81ef0c72) (w 0x16cc18340558a36 0x1e042378089018a 0x83c032849305d6 0x1dac0e08785022e)))))))) (q (q (q (q (q (q (w 0x146c0f786390002 0x9c000878f00fb 0x21e3ef8055019a 0x7a432880050fa1) (w 0x7bc2fe86390c4e 0x146c3ef81f30da6 0x19403682a68117 0x202046c5fd0c72)) (q (w 0x17c42f486a106ba 0x8a408b81150be6 0x2340ee820f045a 0xb9c26481450112) (w 0x704045828f058a 0x17f436980870eda 0x1f7c0f781f30c72 0x14ac28d844500aa))) (q (q (w 0x232013c027001a 0x13242f440558112 0x97c10781bf00de 0x21e23084588103) (w 0x9c045c07b0269 0x1f2013c00d03f6 0x1dc3a1872b01c2 0x1e04378820f0436)) (q (w 0xbac08b878f097a 0x1e143c181c11922 0x1bbc01380010ed6 0x7bc2fe863903d2) (w 0x1de28d81f70d16 0xd641af837b0291 0x68c1d684b30626 0x1dc43be82eb0ede)))) (q (q (q (w 0x324428d844503f6 0x52c2204091804e 0x97c0df806f0bd2 0x1eb408b86f1041e) (w 0x7bc31c86270f86 0xd9425940998382 0x7a43778651075a 0x14403785e8813f)) (q (w 0x13240bf85f1041e 0x64c0cb822905ce 0x185c0ec828f058a 0x2440e082eb0132) (w 0x194401380771922 0x7bc2fe863903d2 0x8b402d40778a36 0xa4c1b1821f03c6))) (q (q (w 0x16e0f786390c4e 0x340fd80770115 0x194437780ce80ef 0x2463248809109a) (w 0x6f2051c5af060d 0x129c1e6832709da 0x6040a28851065a 0xeb4051809104d2)) (q (w 0x1f0c3d181c1051e 0xfac3b987850f5e 0x11140008c910912 0x9c2ed848b092e) (w 0x7ec0458077001a 0x122412c4077801a 0x1dc43b9877d0ede 0x1f0c24480988123))))) (q (q (q (q (w 0x238455f40998f1e 0x1dc43b580df0e1e 0x21c23840a38002 0x704066807d058a) (w 0x28c04c8791075a 0x1dc64882eb0916 0x40c000851b004e 0x7bc02a80e680fb)) (q (w 0x1ebc147848905ce 0x70404c807d0f06 0x146c64882eb0146 0x7ec01380770916) (w 0x340fd808b0002 0xd8a006c0271262 0x6141634027834a 0x224140837705c6))) (q (q (w 0x19403686f1054e 0x7bc0ee86390bfa 0xee433740778382 0xa3c32d86390bfa) (w 0x1bc08a820e80fb 0x12440fd804a810f 0xa240c3400d801a 0x197c1e382170326)) (q (w 0xc0a025c23107b6 0x1ecc10b83e1062a 0x12e11883db0096 0x1152045c19d02e9) (w 0xf6c36280b90452 0x28e0c787c08133 0x7a432883a90849 0x3428a81ef0bfa)))) (q (q (q (w 0x70401040a58382 0x8600680010ed6 0x53c30581c30825 0x30416e815d0012) (w 0x108c21381fd0452 0x1dac3bb849d022e 0x1dcc19082490eea 0x7a432881fb0002)) (q (w 0x1b4c35381ef0c4e 0x1454006882103e6 0x112c24d8b268013 0x1e243c38641081e) (w 0x1f12054c1fb0f0a 0x1acc00480a9001e 0x189c0f986a703ea 0x3428a882103de))) (q (q (w 0x1b0c3e4852b0002 0x1acc00480a90f8a 0x189c0f986a703ea 0x3428a882103de) (w 0xb7c378400f8002 0x145414181170896 0x102c1e140ab8382 0x45423080931196)) (q (w 0xb742e98405020a 0x1fac0ce83db0172 0x2ac3de818f0146 0xa0c14382890516) (w 0x2a4007814d0836 0x7ec00080090382 0x189c0f486c10ca2 0x7cc35381ef0c72)))))) (q (q (q (q (q (w 0x145441081f50d66 0x1daa004c569001a 0x7bc31380010152 0x7d435981f30d4e) (w 0x3e00685151042 0x53c26981e104c5 0x1bc03682dd06e2 0x1a408b88e3084e)) (q (w 0xc8412487750eee 0x7bc31381fb0ee6 0x20840f986d30d4e 0x1a60078515001a) (w 0x1eec00282310031 0x189c0f486510f8a 0x1b4c0f785fd0c72 0x1454006882103e6))) (q (q (w 0x240348569001e 0x106c02a804c800b 0x1a4002814d0033 0x3441081ef0012) (w 0x742002c00f0a2a 0x70428a814d0156 0xa3c08b80808013 0x243e587bb00fa)) (q (w 0x3c00280690382 0x7bc31386390bfa 0x1600685151042 0x262ab83bf07c5) (w 0x3e3e2819d07b1 0x31c24a85b7151d 0xd3c600802901c2 0x19440ce881b060a)))) (q (q (q (w 0xa340f7862703d2 0x1f3a02ac1fb0946 0x106c04480550096 0x19441fe81fb001e) (w 0x12e28a88b703d2 0x7a432880990f89 0x22dc0f986d30382 0x82c2c440558a2a)) (q (w 0x24c2f4840b00b2 0x101408a801708c2 0xb7418281050be2 0x19440ce80b91036) (w 0x7bc31381e90d82 0xa24143841b029a 0x70428a82830516 0x15602a879900b3))) (q (q (w 0xff4025852b0ba6 0x162034c569116e 0x7ec00787990d86 0x145445b81e90ca2) (w 0x14ac02a400f8bae 0x17403485d7001e 0x141fe80010ad2 0x3e3b6800d116e)) (q (w 0x1563e286950f95 0x35c02540598a2a 0x174000800503f6 0x9da002c00d0eda) (w 0x4bc39e83c10712 0x45404987ad000a 0x206c4d182dd020a 0xa2414587d10172))))) (q (w 0x106c1418335058a 0x3c02e8059029a 0x7ec000876d0382 0x17f431381e90ca2) (w 0x145400688b703de 0xb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581242),(1,16980123835),(2,1080966172868272160),(4,626465670035947620709064695850),(6,15772106807),(8,16980467898),(9,83572548182049),(10,48362567271710480757317659),(12,71946858880951260961601446631335870497),(14,4353927056184913911819),(16,111834124798514086120259639),(17,1117015865373171770),(19,35667481138223915909513233),(21,15973834866),(22,105563586043937),(24,1441214007528095800),(27,1139537711801483378),(28,1974417),(29,4990007610026047866330494159470736),(30,136354878382177),(31,8486484144393913065499),(32,1117024664419754081),(33,1121502422638174368),(34,8892199942721033732249),(35,4353927056182364037146),(36,8781181664321426096160),(38,2393609092687791129363504399917078),(39,16577388658),(42,623994323982616245830219685920),(43,8782565641051294381941166331797536),(45,292187098531711192777728852000),(46,1523776),(47,56523960509000859153277068),(48,171),(49,9335174028461233127538),(51,1013414380300320910),(53,396177386931260538395482873911),(57,3245477721565776819631136883269670),(58,42041906526219349879673434065143791648),(59,292188609947240128096198123553),(60,2305136713789156526455547332428924847961561172386016231456),(61,16712130674),(63,1121499123901980838),(65,2048235),(66,74962256289192566212722744),(67,1396180759362289671),(69,13577312605488510992449),(70,8782664678673949081077048674623511),(71,1360214093340721194),(72,5111736740246181738330941664346170),(73,1824007880823758854),(77,139104932995288),(79,348490520938192075268542397591603223420960),(82,5030498130160904316984950755090464),(83,348491185633309702620771248147073908277280),(87,20771621615479754088222715326321033264),(89,1958000),(106,702645112874147868),(109,15100403819),(124,1085491220019650705),(126,11437661434118599532582),(128,911232676665532743879649370157),(129,1884271),(130,222104838832168),(131,1049403591947321392),(132,9335174029561080242357),(137,21377026279407457764528108314767686278650150600743),(141,100616052588689),(144,8486511185785705512993),(146,1360147564430966825),(147,16980598898),(149,33070466546801877944373493191886871586850275147814),(150,139104933027954),(151,343045836792533022413230432043712215719991),(153,1117021365884346474),(157,348489191548063284314452810347251111493664),(158,13577312605488510795824),(159,15703957547),(160,128658296397926),(167,3947837442596651810822),(169,411079378194402436672882157461673076981802),(172,74961444159536328650530848),(173,292188609947406782175480840224),(178,292188005373649856338816401437),(179,61147003124514139948907967216695648288),(182,16779165931),(183,2535598341733405339505334759677984),(184,1135043461311684722),(188,9187586566722613371070),(190,1053944579600334891),(197,1360147563826987022),(198,1360147563826954254),(204,4353927033092351197201),(213,33067857355530261397567443744943948948328570781728),(214,270901936495702889560130361162943926999015863869571100),(215,139100771664029),(219,11585118260682304167978),(221,16108052704),(223,1396148323769171987),(229,34456525915544702910005266),(230,105561103163456),(231,9445602263283321274513),(235,12550856818),(236,11806479192865622130720),(237,1135044561695850610),(238,4353927028144481910806),(244,27716927598),(245,4464643554372798316600),(247,28991996014),(249,28186689646),(250,27918254190),(251,28723560558),(252,28455125102),(257,37782990628574276027342896),(258,1360215734286155790),(259,139102919041178),(262,11437512781245968597014),(263,11437512780695877238806),(264,1794235),(265,139103322177693),(266,1080990366889271354),(268,4353927029793413742618),(270,71949455215093598751053375717125652494),(271,1360143716006101034),(274,74357424264359796702101619),(277,5111761502069724716865965984800822),(287,1153056760309203058),(289,1076461478293586070),(292,886435798775119776134854410298),(294,72544035543926356335853600),(296,33247858386374253286260750),(303,960732748443412460455709827110),(308,1414163272303001642),(312,35667370255094191348776989),(313,4353927050686953553952),(314,9445804951655973052530),(321,531483583928819762),(330,9445872507299651051634),(338,37478951172067865624117276),(342,531485232390815782),(344,56628540211214),(347,100616052588686),(349,9335137999661865295986),(350,15436013683),(354,37783285789990254262239274),(361,124523528879916753845878816),(366,1360149214235279398),(371,4243246565901516333082),(373,15772377274),(374,136354877857907),(375,13651108587333000847410),(378,11806208973589243494429),(380,1117024664957018295),(386,1360145915297792014),(388,544997684231667760),(395,76171182126824891022270496),(399,3911088090530378743818),(400,8634112156672665083962),(404,56628540162062),(429,136355549864119),(431,517974436461895706),(432,276899572657911085230767239659328762657109962889027628),(435,16980386011),(437,91282533493061179851276302),(442,137455464251506),(443,4243246565351491977242),(454,4353927056184914296874),(462,93696215650149293718151206),(469,16980582514),(474,9445840982104205672562),(475,1837521980522823709),(483,4353927033092619829280),(487,531483583861637146),(490,12618689958979406340118),(493,531486882799222816),(494,72544035327734878766039072),(499,517973337956999210),(512,70730646787462470421659686),(517,16980598874),(518,1499200),(525,517972784979566618),(527,37783285790007848596013088),(535,130857387343986),(542,1843312),(549,11142315362309506523184),(550,91282754682830183748558862),(553,123158188392481),(555,9187347847900386558097),(558,123707608768662),(569,1035927979517337616),(576,7711270508046272135200),(588,12550643857),(599,37783285790007848596029514),(601,37783285790007848596078624),(607,824241751446790177),(608,792349332072929274772731658272),(610,16980336794),(611,11142328875307411750926),(612,1414163272303001611),(618,1053947878403735595),(672,235308374212718),(695,9150422813657874776121),(756,213856219643910),(760,213308745809960),(761,224853617901608),(766,3547451),(768,1949777),(771,12282159128),(779,37783285789990254262222880),(787,3547439),(796,3547447),(799,3350841),(800,8634112159971199967296),(813,3547457),(814,3187043),(815,4464607497534541529120),(819,222656742391880),(820,224306882355276),(823,11806479192865622130736),(827,11437526296992653131814),(832,3514711),(837,3514715),(842,4612217505310187151392),(844,111228259602855062919766096),(850,15705358447),(851,3449191),(857,3416427),(865,544997681681326112),(866,531486882799255584),(867,3481969),(873,3449203),(888,11437499272096421175334),(1005,131954281414705),(1007,16108011631),(1013,8486340029205837258813),(1021,1558308699163549722),(1026,1153054011597127825),(1037,1441214007528063008),(1039,9224241334398605303962),(1041,16644882551),(1054,1917039),(1062,3514721),(1079,1843345),(1084,11437499272096421175318),(1094,16711999600),(1096,12550627418),(1109,1130532711971840064),(1115,16108044399),(1134,17833685210871661313736710),(1135,1918659564040838266886),(1147,13872496536165609381943),(1149,1117021362931564587),(1170,13577366650333239574576),(1176,1974497),(1178,15435489319),(1181,9076834016645281628310),(1247,1949711),(1252,1085473625619144864),(1274,123707608768654),(1324,132506252443793),(1329,9445854489604351525047),(1334,213309618290737),(1337,16712081639),(1350,792357796103220073476047437872),(1356,1153060609338466494),(1357,1139545961830113470),(1372,11806479192865621934097),(1373,16980336797),(1374,1035951071812124711),(1376,16175186065),(1380,1153058960272375991),(1399,1013414380031885454),(1445,16644243545),(1497,609123930167856348504951930995),(1509,123159933321309),(1512,85771571437601),(1573,126456051982451),(1583,1080992565912535083),(1617,1135035761441079339),(1641,2031735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577719 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xa2c036811111bd 0x5c02682dd0512 0x8140a6841b0506 0x70404386270f2e) (w 0x145400681ef0c72 0x317c00c400f833a 0x1743b6800f0f8a 0x145400688b703de)) (q (w 0x3e1d58005800a 0x1e5a00bc1150419 0x1b0c3ce401981b6 0x3c025c05d0f32) (w 0x1e7c0b78798801f 0x14ac007805d00aa 0x343b680050096 0x112c3ca400f8a36))) (q (q (w 0x143cb80370097 0x7ec0f786270eda 0x67400688b70a36 0x862026c79900ba) (w 0x23742f481dd00a2 0x1a841fc838d0036 0x1c08885f30be2 0x328c225830505ba)) (q (w 0x19bc54682890516 0x14000819d0062 0x189c0f486510eda 0x22dc28d804d03de) (w 0x5a00dc05d001a 0xfe400e88dd00de 0x64c0cb8a6d0cba 0x6dc162806b008e)))) (q (q (q (w 0x317c3e7828f0406 0x4bc00d87d10f8a 0x1db400281fb0002 0x7bc2fe8639019a) (w 0x22dc007851b009a 0x1e5a002c05d001a 0x6c114879f015e 0x146c026876d033a)) (q (w 0x14295805d001a 0xf1407c40058f32 0xa9408b839c801f 0x16cc05340178ee6) (w 0x38c04480c506fe 0x2af40bf847306ee 0x5c43c86f100ca 0x6642ea856903f6))) (q (q (w 0x7bc31c8231078e 0x65c0c980050a36 0x5e050805d0cbe 0x6e3b880230275) (w 0xff424b84c500f1 0x4141bb80890126 0xa24378811502fe 0x175400b848d0036)) (q (w 0x1b7c0008541109a 0x6440f7863903d2 0xf1c32f81970326 0x17411880050a36) (w 0x53c0d583e6802f 0x17cc214800b076e 0x92420080530372 0x19dc3ba83210e82))))) (q (q (q (q (w 0x1fac08b86f1041a 0x1424b800d03f6 0x7bc31c8231078e 0x7d435981f30d4e) (w 0x2e32f81970326 0x2c246837f0275 0x17542b480170982 0x7a432880010462)) (q (w 0x197c0c880050a36 0xdfc053400b80ba 0x8c4002851b0baa 0x1c5a00bc12700ba) (w 0x8c40cc80170072 0x2c02e80050a36 0x2e006883d0f3a 0x1dc406f80390e1d))) (q (q (w 0x3441e800500ee 0x53c0c982ac802f 0x784029806f0396 0x7ac2158677041a) (w 0x1dcc01188f7022e 0x7a436f82310ee2 0x6e28d81ef0c72 0x33401c806b0241)) (q (w 0x74171804a803b 0x6c0f786270002 0x1428d8231002e 0x2c3cb805d107a) (w 0x112c3f5401b801a 0x1dc01b401d85c6 0x8c400d876d0047 0x20f428d805d03f6)))) (q (q (q (w 0xa0a005c00d0016 0x2c3ce401b85c2 0xf1452c84728017 0x125c0fd81ad0de2) (w 0x1acc0f786390ad2 0x1d43a2403183ea 0xbd41448031024e 0x8c41e381990eda)) (q (w 0x64c28d81e90ca2 0x34005865f032e 0x1c52018c05d000a 0xddc0498747001e) (w 0x4540bf81050012 0xdc0f786390de2 0xc43b682f50512 0xf1c3288193032e))) (q (q (w 0x146c0f4865f0332 0x8c400281fb0016 0x34005801900ba 0x1ac3ca40098f3a) (w 0x7ac272858b050e 0x17541e2821306f2 0x52007c1270462 0x11c01f811701fa)) (q (w 0x3c3cb801d0506 0x3341b3876d00ee 0x189c02e82310012 0x2c28d81ef0c72) (w 0x146c0118005001a 0x8c4004876d03f6 0x2c00c879d00ba 0x64c10f4009801a)))))) (q (q (q (q (q (w 0x45c095400b828e 0x1e1c3c28641029a 0x7cc0fa86b30d4e 0x18e449a86f0801f) (w 0x563b6851b03de 0x16c2f482df0991 0x83c12f806f037e 0x17f431c8627022e)) (q (w 0x1e8a00ec1c103de 0xab40038093040e 0xb7c3f58105060a 0xf3c14180890516) (w 0x8b400e87bb029a 0x70400780150452 0x189c2b4800d0002 0xeac3b6851b03de))) (q (q (w 0x1424b888d0012 0x3435240078012 0x1424b888d000e 0x2c1b040078012) (w 0x1dac1908773002e 0x15a400284970002 0x189c00687970a56 0x7cc36986a703de)) (q (w 0x2e003851b0012 0x42b4800d001d 0x146c00b851b0016 0x6c3bf400f800e) (w 0x400581c1001e 0x1c00687970a36 0x2c24281408017 0x1db2005c00d0f2e)))) (q (q (q (w 0x7cc369802100ee 0x1c00583670a36 0x83c0c2836a801f 0xb9c1348089011a) (w 0x70400782e505c2 0x17f436980210eda 0x7bc0f986270c72 0xd9c28d800d03f6)) (q (w 0x2c00c80070016 0x223400483ab001a 0x1e00284970012 0x1c052828f0f3d) (w 0x66c01c87228013 0x189c3e587c30896 0x34003851b03de 0x2e002805d0eda))) (q (q (w 0xa0c0ff89bf098d 0x7bc313848f0f2e 0x7a432881d9051e 0x1ec404f87a4801f) (w 0x14007800a802b 0x1743b6800d0a36 0xcc01c87108017 0x1e140a6844b0652)) (q (w 0x189c00280010ed6 0x343cb851b03de 0x45c039400f8016 0xb940394017819a) (w 0x1f0c225811705c6 0xe438c4019819a 0x80c172819b002e 0x3c3b68019051e))))) (q (q (q (q (w 0x7bc31380050f2e 0x2c00680070a36 0x10ba003c00d0d4a 0x7ec02e876d0012) (w 0x260028007091a 0x8c43b68077085d 0x2428d848d03f6 0x1e74002800700ba)) (q (w 0x140038497111a 0x14006883c800b 0x1e2e98294800b 0x854387856f004d) (w 0x26000876b0eee 0x59a005c0050eb5 0x16bc0b6400d8d2a 0x1941ea8606801f))) (q (q (w 0x5c0078224802f 0x7dc340849305d6 0x2c16d87df1046 0xcc2007c4930056) (w 0x1ebc0ce83090672 0x43c187b30f6e 0xcc419c86988033 0x1e243c2878d10de)) (q (w 0xbb40f486c10002 0x343dd401b8fbe 0x7a436087750f8a 0x9c406a400d8fbe) (w 0x3c400487db07ba 0x415b806715de 0x93200ec2db0fbe 0x7403880219696)))) (q (q (q (w 0x6400d82ed0002 0x663ce800b0082 0x1db200dc00109a9 0x23ec00d800d060a) (w 0xa401787db0316 0x189c00780010032 0x663ef82ed03de 0x24ec04481b5079d)) (q (w 0x113200dc2db0196 0x32011c029005e 0x15ba006c7c90266 0x1dc41ed801d00e2) (w 0x8200ec7770ef6 0x7400d80710002 0x3c02e800d0082 0x1e740058019009e))) (q (q (w 0x24038821c8037 0xa401780230fb6 0x40f786270036 0x6402782db0fbe) (w 0x3c005805d001a 0xe0c04240099046 0x11c17086070f3a 0xadc06380890eda)) (q (w 0xb6c41180cd0fbe 0x2c004805d0f2e 0x8c3b64009801e 0x7bc31387970012) (w 0x400787df1046 0x3601e800a8013 0x2400689310f25 0x189c14481528013))))))) (q (q (q (q (q (q (w 0x6740f786c507b6 0x11140ac879e801b 0x2429382db1536 0x1e4c0dd800b05d6) (w 0xb6c54d8170801f 0x2c00780090a4e 0x121c024400f8376 0x3c24a837f0f2e)) (q (w 0x3e3c9879d0012 0x66004835b0015 0x1e0c3d9814d0019 0x22dc00280010f62) (w 0x3e669800e801b 0x3c00cc9310031 0x114c56082f8801f 0x143ad8019092a))) (q (q (w 0x260008009001e 0x2a62007c07b047d 0x49c1ba40198ba6 0x1e4a00dc521025a) (w 0x144434a401d862e 0x1c4a010c7950f3e 0x2012011c79f1572 0x185c1f3819108c2)) (q (w 0x19443cf87950046 0x942013c14d03d2 0x2aec3ae402b8052 0x594156873f0226) (w 0x312c0be8763033a 0x43ac87650456 0xb72018c7df000a 0x89c5d9810f027e)))) (q (q (q (w 0x148416d879907b6 0x7bc31380310212 0xc602e80090fbe 0xce15e876d0376) (w 0x1db40dd80010039 0xeac00440338066 0x400e876c806f 0xcc0dd8037003b)) (q (w 0x494224846c8067 0x91404584cd0202 0x108427286ad0d76 0x298c2a686670c7e) (w 0xdf41bd83810cd2 0x78c1ac815b06f2 0xf6c36282d3044e 0xff42958005033a))) (q (q (w 0x189c0f486c10a3e 0x240f986d303de 0xb6c00385690f32 0x2c2e98ac90816) (w 0x22dc02e8033092a 0x1dc201bc0090376 0xcc1fe8037001a 0x2400385130376)) (q (w 0x2c16d8033092a 0xc7a003c1bb003a 0x254006c37d06f6 0xd7c259841f095e) (w 0x29cc3c2401d875a 0x734455801d0912 0x43b5878f0f02 0x640bc84451592))))) (q (q (q (q (w 0x2c16d82750a42 0x2400385db091e 0x107c00f800c803b 0x12241d6835f0966) (w 0x1dcc3be876f0122 0x148400c8179088a 0x2c16d82750a26 0x2400385db091e)) (q (w 0x1e7c04f8790801b 0x6424782750a26 0x2c29082db02f2 0x3400480070bb6) (w 0x1c5398103003a 0x122006c7930012 0xaec00686a5057a 0x2c16d809b06f2))) (q (q (w 0x29cc003848f0012 0x1db200ec009000e 0xaf43528797004e 0x1c00680090bb6) (w 0x1c539801d00ba 0x743cf401f8012 0xa3c02b8616803b 0x7bc00e876d002a)) (q (w 0x3435280050efe 0x148416d801f076a 0x123c004800b0bb6 0x1e52006c001000e) (w 0x29cc00680158a2e 0x1e3c98009000e 0x44006c0210f31 0x1db4018876d00ba)))) (q (q (q (w 0x3402e4011857a 0x8a006c76d0022 0x194402e876d10de 0x24003801b03d2) (w 0x3400580150023 0x3600389310fbe 0x1db43cc86950f3d 0x2c16d851f0032)) (q (w 0x174004800d0a26 0x1e5c0a6808e802b 0x22dc0f786270eda 0x34289800b002a) (w 0x3c45b8010802b 0x1c2ee800b05b6 0xaa008c0150012 0xcdc0ce814d051e))) (q (q (w 0x1db43cc87970f3e 0xb6c031800f00ba 0x5400885990016 0x3424a80070bba) (w 0x1e00389310012 0x114c3c984bf0235 0xea005c0cd0efe 0x1cb4303838904a6)) (q (w 0x174437871301b2 0x2c29082db019a 0x2400080050eb6 0x162b18001800e) (w 0x2003c09d0001 0x9fc0004009812e 0x3616c80008017 0x2007c2d10001)))))) (q (q (q (q (q (w 0x75c00040119122 0x664e48000802b 0x200dc9f50001 0x6bc000401d839e) (w 0x8640f8000803f 0x2011c2110001 0xc000402780fe 0xae02180008007)) (q (w 0x2018c4990001 0x17c000403388ba 0x2e143800a8003 0x2240088bcb0ff5) (w 0xce408340118012 0xe62d88336806f 0x432003c0070021 0xac007801d08ae))) (q (q (w 0x14248816c801f 0x144c00a875a800b 0x7c3cf40118a36 0x2f2c240401d9796) (w 0x8c01780310662 0x74139401f8f26 0x1e4c0118791083e 0x2cc197401d80c2)) (q (w 0x1c4c00e8339068e 0x1e5a00ec793003e 0x12242438795000a 0x94000810c800b) (w 0x114c00c80450012 0xbc1a8801317a2 0x1e4c0068337065e 0x240104001819a)))) (q (q (q (w 0x16c43c98bd108a6 0x76a004c0610002 0xb40038003001e 0x240178031018e) (w 0x42d885b50b56 0x343c9801d019a 0x4400281f70d16 0x106401b832e8003)) (q (w 0x1c4c0cf8011092a 0x1e000843d10de 0x5c18482430c01 0x206c11380270f3a) (w 0xac43ad8015081a 0x63408780070f2a 0x189c32d81f70d02 0x8c008800503de))) (q (q (w 0x10f44378713033e 0x2c36240098002 0xc177877f036a 0x24943ce879f0756) (w 0xce43cb87950612 0xcdc1988083092a 0x3400480290072 0x1b1c0f986d30f22)) (q (w 0x44011800503f2 0x10f44378713033e 0xca004c0610002 0x34c06c87450c0e) (w 0x44378713081a 0x1c3ca400b8012 0x189c0c682b1021e 0x67c008800503de))))) (q (q (w 0x421e886f0e26 0x1e7a003c00b0eb6 0x34c231877f0006 0x4f404187450f2e) (w 0xa401a80390036 0x1c4c0cf8009000e 0x1b1c000843d10de 0x8800503f2)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h39 h43 h61 h67 h69 h79 h97 h99 h101 h103
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u111 := (R u127 (R u103 (R u79 Z2428 79) 103) 127)
  have good : Claims4 f s2577719 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1344,Z2598,Z3399⟩,⟨Z612,Z1496,(R u63 Z2811 63),Z3722⟩,⟨(R u18 Z890 18),Z1656,(R (R Z3015 u106 106) u114 114),Z3883⟩,⟨(R u23 Z1133 23),(R u43 Z2230 43),Z3221,Z4069⟩⟩,⟨⟨(R u1 Z213 1),Z1390,Z2647,Z3539⟩,⟨Z671,Z1519,Z2881,Z3774⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u34 Z1906 34),(R u127 Z3051 127),Z3916⟩,⟨Z1197,(R (R (R Z2324 u101 101) u105 105) u111 111),(R u63 Z3245 63),Z4124⟩⟩,⟨⟨Z389,Z1414,(R (R Z2697 u100 100) u114 114),Z3589⟩,⟨(R u79 Z761 79),Z1551,Z2912,Z3826⟩,⟨Z1021,Z2028,Z3111,Z3945⟩,⟨Z1248,Z2359,(R u63 Z3266 63),Z4156⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1444,Z2753,Z3633⟩,⟨(R u79 Z804 79),Z1618,(R (R Z2963 u105 105) u113 113),Z3859⟩,⟨(R u18 Z1083 18),(R u34 Z2125 34),(R u127 Z3164 127),Z4044⟩,⟨(R u18 Z1297 18),Z2460,(R u127 Z3298 127),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1363,Z2613,Z3488⟩,⟨Z618,Z1501,(R u63 (R u23 Z2824 23) 63),Z3737⟩,⟨(R u82 Z907 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3019 63),Z3895⟩,⟨(R u23 Z1151 23),Z2268,Z3225,Z4075⟩⟩,⟨⟨Z300,Z1395,Z2655,Z3553⟩,⟨Z703,Z1528,Z2892,Z3789⟩,⟨(R u18 Z981 18),(R u34 Z1922 34),(R Z3068 u107 107),Z3924⟩,⟨Z1223,Z2330,(R u127 Z3249 127),Z4130⟩⟩,⟨⟨Z400,Z1424,Z2707,Z3595⟩,⟨(R (R u79 Z775 79) u111 111),(R u63 (R u23 Z1562 23) 63),Z2922,Z3830⟩,⟨Z1032,(R u103 Z2045 103),Z3118,Z3952⟩,⟨(R Z1259 u17 17),(R (R Z2380 u102 102) u106 106),(R u63 Z3270 63),Z4160⟩⟩,⟨⟨(R u43 Z521 43),(R Z1469 u61 61),Z2768,Z3641⟩,⟨(R u79 Z808 79),Z1629,Z2968,Z3863⟩,⟨(R u18 Z1095 18),(R u43 Z2174 43),Z3177,Z4049⟩,⟨(R u82 Z1316 82),Z2476,Z3317,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1369,Z2620,Z3495⟩,⟨Z628,Z1506,(R u127 Z2843 127),Z3759⟩,⟨(R u23 Z922 23),(R u34 Z1802 34),(R u63 Z3029 63),Z3903⟩,⟨Z1182,Z2276,(R u63 Z3233 63),(R u97 Z4084 97)⟩⟩,⟨⟨Z359,Z1401,(R Z2670 u50 50),Z3574⟩,⟨Z718,Z1533,Z2901,Z3801⟩,⟨(R u82 Z998 82),(R (R u103 (R (R Z2006 u99 99) u101 101) 103) u111 111),Z3091,Z3931⟩,⟨Z1228,Z2338,(R u127 Z3254 127),Z4136⟩⟩,⟨⟨(R u1 Z417 1),Z1429,(R Z2726 u61 61),Z3614⟩,⟨Z790,(R u127 Z1583 127),(R Z2935 u61 61),Z3835⟩,⟨(R Z1048 u17 17),(R (R Z2063 u100 100) u102 102),Z3123,Z3958⟩,⟨Z1268,(R u63 (R u43 Z2394 43) 63),(R u63 Z3274 63),Z4164⟩⟩,⟨⟨(R u79 Z544 79),Z1478,Z2781,Z3651⟩,⟨(R u79 Z812 79),Z1644,Z2978,Z3874⟩,⟨(R u82 Z1109 82),(R u43 Z2185 43),(R Z3198 u61 61),Z4056⟩,⟨(R u82 Z1325 82),(R Z2485 u111 111),Z3327,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1381,(R (R Z2643 u99 99) u113 113),Z3517⟩,⟨(R u79 Z648 79),Z1510,Z2871,Z3763⟩,⟨(R u23 Z936 23),Z1860,(R u63 Z3036 63),Z3912⟩,⟨(R u23 Z1189 23),(R Z2300 u61 61),(R u63 Z3241 63),(R u97 Z4096 97)⟩⟩,⟨⟨Z373,Z1407,Z2680,Z3579⟩,⟨(R u79 Z751 79),Z1539,Z2908,Z3813⟩,⟨(R u82 Z1008 82),Z2011,Z3096,Z3937⟩,⟨Z1239,Z2343,(R u127 Z3261 127),Z4140⟩⟩,⟨⟨(R u1 Z424 1),Z1437,(R (R Z2749 u101 101) u113 113),Z3618⟩,⟨Z794,(R u127 (R u79 Z1595 79) 127),(R (R Z2959 u105 105) u113 113),Z3848⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),(R u43 Z2076 43),(R u127 Z3154 127),Z4035⟩,⟨(R (R Z1286 u73 73) u81 81),Z2456,(R u127 Z3294 127),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z588,Z1490,(R (R Z2804 u102 102) u114 114),Z3716⟩,⟨Z818,Z1651,Z2992,Z3879⟩,⟨(R u82 Z1119 82),Z2223,Z3209,Z4062⟩,⟨(R u82 Z1332 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3335,(R u82 Z1332 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z1345,Z2601,Z3437⟩,⟨Z614,Z1497,(R u63 (R u23 Z2815 23) 63),Z3724⟩,⟨(R u18 Z894 18),Z1657,(R (R Z3016 u106 106) u114 114),Z3884⟩,⟨(R u23 Z1140 23),(R u43 Z2233 43),Z3222,Z4070⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1392,Z2652,Z3540⟩,⟨Z681,Z1520,Z2883,Z3784⟩,⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R u34 Z1911 34),(R u127 Z3055 127),Z3917⟩,⟨Z1200,(R (R Z2325 u105 105) u111 111),(R u63 Z3246 63),Z4127⟩⟩,⟨⟨Z394,Z1415,(R (R Z2699 u100 100) u114 114),Z3591⟩,⟨(R (R u79 Z772 79) u111 111),Z1553,Z2915,Z3827⟩,⟨Z1023,Z2029,Z3112,Z3946⟩,⟨Z1251,Z2365,(R u63 Z3267 63),Z4157⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1447,Z2755,Z3635⟩,⟨(R u79 Z805 79),Z1620,(R (R Z2964 u105 105) u113 113),Z3860⟩,⟨(R u18 Z1087 18),(R u34 Z2131 34),(R u127 Z3165 127),Z4045⟩,⟨(R u18 Z1299 18),Z2461,(R u127 Z3299 127),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1364,Z2615,Z3489⟩,⟨Z624,Z1502,(R u127 Z2834 127),Z3739⟩,⟨(R u82 Z910 82),(R u43 Z1766 43),(R u63 Z3023 63),Z3896⟩,⟨(R u23 Z1153 23),(R (R (R Z2270 u100 100) u106 106) u107 107),Z3226,Z4076⟩⟩,⟨⟨(R u23 Z303 23),Z1398,Z2656,Z3559⟩,⟨Z705,Z1529,Z2896,Z3794⟩,⟨(R u18 Z983 18),(R u34 Z1924 34),Z3071,Z3925⟩,⟨Z1225,Z2331,(R u127 Z3250 127),Z4131⟩⟩,⟨⟨Z403,Z1425,(R Z2721 u61 61),Z3596⟩,⟨(R (R u79 Z776 79) u111 111),(R u63 Z1566 63),Z2928,Z3831⟩,⟨(R u23 Z1037 23),(R u103 Z2046 103),Z3119,Z3955⟩,⟨(R Z1260 u17 17),(R (R Z2381 u102 102) u106 106),(R u63 Z3271 63),Z4161⟩⟩,⟨⟨(R u43 Z522 43),(R Z1470 u61 61),(R Z2776 u50 50),Z3642⟩,⟨(R u79 Z809 79),Z1630,Z2969,Z3866⟩,⟨(R u82 Z1103 82),(R u43 Z2175 43),Z3194,Z4050⟩,⟨(R u82 Z1319 82),Z2479,Z3318,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1370,Z2627,Z3496⟩,⟨Z637,Z1507,(R u127 (R u103 Z2846 103) 127),Z3760⟩,⟨(R u23 Z924 23),(R u34 Z1810 34),(R u63 (R u43 Z3030 43) 63),(R u97 Z3905 97)⟩,⟨(R u23 Z1184 23),Z2294,(R u63 Z3234 63),(R u97 Z4086 97)⟩⟩,⟨⟨Z361,Z1403,(R Z2671 u50 50),Z3575⟩,⟨Z719,Z1535,Z2904,Z3803⟩,⟨(R u82 Z999 82),(R (R u103 (R Z2008 u101 101) 103) u111 111),Z3092,Z3934⟩,⟨(R Z1231 u87 87),Z2339,(R u127 Z3256 127),Z4137⟩⟩,⟨⟨(R u1 Z420 1),Z1430,Z2730,Z3615⟩,⟨Z791,(R u127 Z1586 127),(R Z2938 u61 61),Z3837⟩,⟨Z1058,(R u43 Z2065 43),(R u127 Z3151 127),Z3959⟩,⟨Z1274,Z2435,(R u127 Z3291 127),Z4165⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u107 107),Z1479,Z2788,Z3661⟩,⟨(R u79 Z813 79),Z1646,(R Z2989 u50 50),Z3875⟩,⟨(R u82 Z1113 82),(R u43 Z2191 43),(R Z3199 u61 61),Z4059⟩,⟨(R u82 Z1328 82),(R Z2486 u111 111),Z3328,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1383,(R (R Z2644 u99 99) u113 113),Z3524⟩,⟨Z654,Z1513,Z2872,Z3764⟩,⟨(R Z941 u17 17),Z1872,(R u63 (R u43 Z3037 43) 63),Z3913⟩,⟨(R u23 Z1190 23),(R Z2302 u61 61),(R u63 Z3242 63),(R u97 Z4098 97)⟩⟩,⟨⟨Z378,Z1410,Z2682,Z3585⟩,⟨(R u79 Z752 79),Z1540,Z2909,Z3816⟩,⟨(R u82 Z1009 82),Z2025,Z3101,Z3938⟩,⟨Z1242,Z2344,(R u127 (R Z3263 u111 111) 127),Z4153⟩⟩,⟨⟨(R u1 Z426 1),Z1438,(R Z2750 u101 101),Z3619⟩,⟨Z795,(R u127 (R u79 Z1598 79) 127),(R Z2960 u113 113),Z3849⟩,⟨Z1076,(R u43 Z2077 43),(R u127 Z3161 127),(R u97 Z4037 97)⟩,⟨(R (R Z1287 u73 73) u81 81),Z2457,(R u127 Z3295 127),(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z590,Z1492,(R (R Z2805 u102 102) u114 114),Z3718⟩,⟨Z819,Z1653,Z2995,Z3880⟩,⟨(R u82 Z1120 82),(R u43 Z2224 43),Z3210,Z4063⟩,⟨Z1341,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3337,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1350,Z2604,Z3456⟩,⟨Z616,Z1499,(R u63 Z2817 63),Z3733⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1658,(R (R Z3017 u106 106) u114 114),Z3885⟩,⟨(R u23 Z1141 23),Z2235,Z3223,Z4073⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1393,Z2653,Z3542⟩,⟨Z695,Z1525,Z2884,Z3786⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),(R u127 Z3057 127),Z3918⟩,⟨Z1202,(R (R (R Z2328 u101 101) u105 105) u111 111),(R u63 (R Z3247 u61 61) 63),Z4128⟩⟩,⟨⟨Z397,Z1418,Z2700,Z3593⟩,⟨(R (R u79 Z773 79) u111 111),(R u63 Z1557 63),Z2916,Z3828⟩,⟨(R u23 Z1025 23),Z2030,Z3113,(R u97 Z3948 97)⟩,⟨Z1254,Z2371,(R u63 Z3268 63),Z4158⟩⟩,⟨⟨Z512,Z1452,Z2757,Z3637⟩,⟨(R u79 Z806 79),Z1623,Z2965,Z3861⟩,⟨(R u18 Z1089 18),(R u34 Z2134 34),(R u127 Z3166 127),Z4046⟩,⟨(R u18 Z1303 18),Z2472,(R u127 Z3300 127),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z158,Z1366,Z2616,Z3491⟩,⟨Z626,Z1503,(R u127 Z2837 127),Z3756⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1769 u33 33) u39 39),(R u63 (R u43 Z3024 43) 63),Z3901⟩,⟨(R u23 Z1154 23),(R (R (R Z2271 u100 100) u106 106) u107 107),Z3227,Z4077⟩⟩,⟨⟨(R u23 Z306 23),Z1399,Z2664,Z3560⟩,⟨Z707,Z1530,Z2897,Z3799⟩,⟨(R u18 Z985 18),(R u103 Z1994 103),Z3086,(R u97 Z3927 97)⟩,⟨Z1226,Z2332,(R u127 Z3252 127),Z4132⟩⟩,⟨⟨Z405,Z1426,(R Z2722 u61 61),Z3602⟩,⟨Z777,(R u63 (R u23 Z1568 23) 63),(R Z2933 u61 61),Z3832⟩,⟨(R u23 Z1038 23),(R u103 Z2047 103),Z3120,Z3956⟩,⟨Z1262,(R u63 Z2385 63),(R u63 Z3272 63),Z4162⟩⟩,⟨⟨(R u43 Z528 43),(R Z1471 u61 61),(R Z2778 u50 50),Z3644⟩,⟨(R u79 Z810 79),Z1631,Z2971,Z3868⟩,⟨(R u82 Z1107 82),(R u43 Z2179 43),Z3196,(R u97 Z4052 97)⟩,⟨(R u82 Z1322 82),(R Z2482 u111 111),Z3324,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1371,(R (R Z2641 u99 99) u113 113),Z3498⟩,⟨Z638,Z1508,(R u127 (R u103 Z2849 103) 127),Z3761⟩,⟨(R u23 Z934 23),(R u34 Z1811 34),(R u63 Z3031 63),Z3908⟩,⟨(R u23 Z1186 23),(R Z2297 u61 61),(R u63 Z3235 63),(R u97 Z4092 97)⟩⟩,⟨⟨Z362,Z1404,(R Z2673 u50 50),Z3577⟩,⟨Z720,Z1536,Z2906,Z3806⟩,⟨(R u82 Z1000 82),(R (R u103 (R Z2009 u99 99) 103) u111 111),Z3093,Z3935⟩,⟨Z1235,Z2341,(R u127 Z3257 127),Z4138⟩⟩,⟨⟨(R u1 Z421 1),Z1432,(R (R Z2747 u101 101) u113 113),Z3616⟩,⟨Z792,(R u127 (R u79 Z1589 79) 127),Z2942,Z3840⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2070,(R u127 Z3152 127),Z3960⟩,⟨(R (R Z1282 u73 73) u81 81),Z2446,(R u127 Z3292 127),Z4166⟩⟩,⟨⟨Z565,Z1480,Z2794,Z3670⟩,⟨Z815,Z1648,(R Z2990 u50 50),Z3876⟩,⟨(R u82 Z1114 82),(R u43 Z2193 43),(R Z3200 u61 61),Z4060⟩,⟨(R u82 Z1329 82),Z2499,Z3331,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1388,(R Z2645 u99 99),Z3536⟩,⟨(R u79 Z660 79),Z1515,Z2877,Z3765⟩,⟨Z952,(R (R Z1874 u33 33) u39 39),(R u127 Z3045 127),Z3914⟩,⟨(R u23 Z1191 23),Z2312,(R u63 Z3243 63),(R u97 Z4100 97)⟩⟩,⟨⟨Z382,Z1412,Z2691,Z3586⟩,⟨(R u79 Z755 79),Z1541,Z2910,Z3817⟩,⟨(R u82 Z1011 82),Z2026,Z3105,Z3939⟩,⟨Z1245,Z2345,Z3264,Z4154⟩⟩,⟨⟨Z471,Z1439,(R (R Z2751 u101 101) u113 113),Z3620⟩,⟨Z796,Z1606,(R Z2961 u105 105),Z3854⟩,⟨(R u18 Z1081 18),(R u43 Z2080 43),(R u127 Z3162 127),Z4040⟩,⟨(R u18 Z1290 18),Z2458,(R u127 Z3296 127),(R u18 Z1290 18)⟩⟩,⟨⟨Z595,Z1494,Z2806,Z3719⟩,⟨Z822,Z1654,Z2998,Z3881⟩,⟨Z1126,(R u43 Z2228 43),Z3211,Z4064⟩,⟨Z1342,Z2594,Z3339,Z1342⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1356,Z2606,Z3458⟩,⟨Z617,Z1500,(R u63 (R u23 Z2821 23) 63),Z3735⟩,⟨(R u82 Z906 82),(R u34 Z1719 34),Z3018,Z3886⟩,⟨(R u23 Z1145 23),Z2242,Z3224,Z4074⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z1394,Z2654,Z3543⟩,⟨Z701,Z1527,Z2889,Z3787⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),(R u127 Z3062 127),Z3923⟩,⟨Z1222,Z2329,(R u127 Z3248 127),Z4129⟩⟩,⟨⟨Z398,Z1421,Z2706,Z3594⟩,⟨(R (R u79 Z774 79) u111 111),(R u63 Z1560 63),Z2921,Z3829⟩,⟨(R u23 Z1027 23),Z2031,Z3117,Z3951⟩,⟨(R Z1256 u17 17),(R (R Z2377 u102 102) u106 106),(R u63 Z3269 63),Z4159⟩⟩,⟨⟨(R u43 Z516 43),Z1464,Z2767,Z3639⟩,⟨(R u79 Z807 79),Z1628,Z2966,Z3862⟩,⟨(R u18 Z1094 18),(R u43 Z2171 43),Z3175,Z4048⟩,⟨(R u18 Z1306 18),Z2474,Z3316,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z159,Z1367,Z2619,Z3493⟩,⟨Z627,Z1504,(R u127 (R u103 Z2840 103) 127),Z3758⟩,⟨Z917,(R u34 Z1800 34),(R u63 Z3025 63),Z3902⟩,⟨(R u23 Z1155 23),(R (R (R Z2273 u100 100) u106 106) u107 107),Z3229,Z4078⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z1400,Z2665,Z3572⟩,⟨Z712,Z1532,Z2900,Z3800⟩,⟨(R u82 Z997 82),(R (R u103 (R (R Z2005 u99 99) u101 101) 103) u111 111),Z3089,Z3930⟩,⟨Z1227,Z2333,(R u127 Z3253 127),Z4135⟩⟩,⟨⟨(R u1 Z415 1),Z1427,(R Z2724 u61 61),Z3613⟩,⟨Z789,(R u63 (R u23 Z1571 23) 63),(R Z2934 u61 61),Z3833⟩,⟨(R u23 Z1039 23),Z2057,Z3122,Z3957⟩,⟨Z1265,(R u63 (R u43 Z2388 43) 63),(R u63 Z3273 63),Z4163⟩⟩,⟨⟨(R u43 Z532 43),(R Z1473 u61 61),(R Z2779 u50 50),Z3649⟩,⟨(R u79 Z811 79),Z1643,Z2977,Z3873⟩,⟨(R u82 Z1108 82),(R u43 Z2181 43),Z3197,Z4055⟩,⟨(R u82 Z1323 82),(R Z2484 u111 111),Z3325,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1375,(R Z2642 u113 113),Z3506⟩,⟨(R u79 Z647 79),Z1509,Z2859,Z3762⟩,⟨(R u23 Z935 23),(R u34 Z1813 34),(R u63 (R u43 Z3035 43) 63),Z3909⟩,⟨(R u23 Z1187 23),(R Z2299 u61 61),(R u63 Z3236 63),(R u97 Z4094 97)⟩⟩,⟨⟨Z363,Z1406,Z2678,Z3578⟩,⟨Z723,Z1538,Z2907,Z3810⟩,⟨(R u82 Z1007 82),(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u111 111),Z3094,Z3936⟩,⟨Z1236,Z2342,(R u127 Z3259 127),Z4139⟩⟩,⟨⟨(R u1 Z423 1),Z1433,(R Z2748 u113 113),Z3617⟩,⟨Z793,(R u127 Z1592 127),Z2945,Z3847⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2074,(R u127 Z3153 127),Z4034⟩,⟨(R (R Z1285 u73 73) u81 81),Z2450,(R u127 Z3293 127),Z4167⟩⟩,⟨⟨Z575,Z1483,(R (R Z2802 u102 102) u114 114),Z3704⟩,⟨Z817,Z1649,(R Z2991 u50 50),Z3878⟩,⟨(R u82 Z1115 82),(R u43 Z2195 43),(R Z3201 u61 61),Z4061⟩,⟨(R u82 Z1331 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3333,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1389,(R (R Z2646 u99 99) u113 113),Z3538⟩,⟨(R (R Z669 u69 69) u73 73),Z1516,Z2880,Z3773⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R (R Z1875 u33 33) u39 39),(R u127 Z3049 127),Z3915⟩,⟨(R u23 Z1192 23),(R (R (R Z2323 u101 101) u105 105) u111 111),(R u63 Z3244 63),(R u97 Z4102 97)⟩⟩,⟨⟨Z385,Z1413,(R (R Z2696 u100 100) u114 114),Z3587⟩,⟨(R u79 Z758 79),Z1542,Z2911,Z3823⟩,⟨(R u82 Z1012 82),Z2027,Z3106,Z3944⟩,⟨Z1247,Z2358,(R u63 Z3265 63),Z4155⟩⟩,⟨⟨Z497,Z1441,(R (R Z2752 u101 101) u113 113),Z3632⟩,⟨Z797,Z1617,(R (R Z2962 u105 105) u113 113),Z3858⟩,⟨(R u18 Z1082 18),(R Z2089 u33 33),(R u127 Z3163 127),Z4041⟩,⟨(R u18 Z1293 18),Z2459,(R u127 Z3297 127),(R u18 Z1293 18)⟩⟩,⟨⟨Z609,Z1495,(R u63 Z2808 63),Z3721⟩,⟨Z823,Z1655,Z3004,Z3882⟩,⟨(R u23 Z1130 23),(R u43 Z2229 43),Z3212,(R u97 Z4066 97)⟩,⟨Z1343,Z2597,Z3341,Z1343⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
