import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2577864 : Store4 := (node (node (node (node (node (lf 155655) (lf 122610110881943) (lf 3211577) (lf 155655)) (node (lf 3288670247) (lf 16712016103) (lf 3506559) (lf 3288670247)) (node (lf 31339772698647) (lf 16712130775) (lf 31339772698647) (lf 31339772698647)) (node (lf 106115557187765) (lf 9335178535360133824700) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 47832447000599) (lf 14564376728) (lf 3342661) (lf 47832447000599)) (node (lf 12684992683) (lf 1941613) (lf 133051376877596) (lf 12684992683)) (node (lf 1515577) (lf 113643749955258445950812216) (lf 1515577) (lf 1515577)) (node (lf 4362592311) (lf 2056415) (lf 4362592311) (lf 4362592311))) (node (node (lf 1269787) (lf 8389369947) (lf 3514795) (lf 1269787)) (node (lf 12953460905) (lf 111830139851395719213236274) (lf 133053390143546) (lf 12953460905)) (node (lf 136901614297241) (lf 8389615731) (lf 136901614297241) (lf 136901614297241)) (node (lf 106115557171361) (lf 2105593) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 19193643034) (lf 7718363235) (lf 3375481) (lf 19193643034)) (node (lf 133053390684339) (lf 136355885498548) (lf 133055269191766) (lf 133053390684339)) (node (lf 103916399583387) (lf 1135045111048782010) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826959) (lf 3359007) (lf 1826959) (lf 1826959)))) (node (node (node (lf 1376393) (lf 135254427492502) (lf 3506491) (lf 1376393)) (node (lf 11879653543) (lf 136355080093864) (lf 117657945423896) (lf 11879653543)) (node (lf 93696104730989123407855638) (lf 16577880247) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139100906021045) (lf 1056879) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 5838659591) (lf 50033349713947) (lf 3424599) (lf 5838659591)) (node (lf 8707709976289488486540) (lf 16980484269) (lf 1490998) (lf 8707709976289488486540)) (node (lf 66524816023607) (lf 136905775554745) (lf 66524816023607) (lf 66524816023607)) (node (lf 516151) (lf 1827007) (lf 516151) (lf 516151))) (node (node (lf 3959644179) (lf 8389369933) (lf 3342697) (lf 3959644179)) (node (lf 12953460905) (lf 1126035163149394098) (lf 117660629778496) (lf 12953460905)) (node (lf 136902151184553) (lf 1007731) (lf 136902151184553) (lf 136902151184553)) (node (lf 9445602264933595480224) (lf 3187075) (lf 9445602264933595480224) (lf 9445602264933595480224))) (node (node (lf 160532187676712) (lf 108203214782563847118798886) (lf 3539321) (lf 160532187676712)) (node (lf 7852204085) (lf 8121147507) (lf 133055537627226) (lf 7852204085)) (node (lf 9224227824150620029082) (lf 114852675792889672658419804) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852433491) (lf 3522847) (lf 7852433491) (lf 7852433491)))) (node (node (node (lf 1278093) (lf 5973401685) (lf 3408193) (lf 1278093)) (node (lf 15637881001) (lf 7315677259) (lf 138548666662936) (lf 15637881001)) (node (lf 101717107957911) (lf 9150697582724241866934) (lf 101717107957911) (lf 101717107957911)) (node (lf 106115557138589) (lf 1007679) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 14362787991) (lf 12765696388194831515674) (lf 3440987) (lf 14362787991)) (node (lf 104465417191590) (lf 2105577) (lf 133053121708086) (lf 104465417191590)) (node (lf 94300641436780481642561560) (lf 136905641238713) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12819325111) (lf 1056893) (lf 12819325111) (lf 12819325111))) (node (node (lf 120409073885339) (lf 16913244316) (lf 3285391) (lf 120409073885339)) (node (lf 11289920813158069854226) (lf 2007157) (lf 1753174) (lf 11289920813158069854226)) (node (lf 33539064487979) (lf 1007675) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286983) (lf 3482023) (lf 5973286983) (lf 5973286983))) (node (node (lf 12081004712) (lf 135255501365414) (lf 3391869) (lf 12081004712)) (node (lf 12685090997) (lf 7986896999) (lf 136354877866086) (lf 12685090997)) (node (lf 35738222026797) (lf 139105067180221) (lf 35738222026797) (lf 35738222026797)) (node (lf 48934106587207) (lf 3326245) (lf 48934106587207) (lf 48934106587207)))) (node (node (node (lf 10182981059645553156114) (lf 66526426882073) (lf 3547567) (lf 10182981059645553156114)) (node (lf 12483657899) (lf 6644391979) (lf 1277980) (lf 12483657899)) (node (lf 9076653869361651925158) (lf 66528440164409) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139100905906333) (lf 2105595) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 101715631349911) (lf 137453853434010) (lf 3375457) (lf 101715631349911)) (node (lf 4362477613) (lf 67627817787443) (lf 1523770) (lf 4362477613)) (node (lf 106115288719529) (lf 9445854497302812229816) (lf 106115288719529) (lf 106115288719529)) (node (lf 11806492703664705601592) (lf 1056833) (lf 11806492703664705601592) (lf 11806492703664705601592))) (node (node (lf 121506840682651) (lf 23623073880) (lf 3506547) (lf 121506840682651)) (node (lf 133603213615283) (lf 13724936103172250435636) (lf 2031736) (lf 133603213615283)) (node (lf 94905178124558541550600218) (lf 16980598971) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6107521035) (lf 3178773) (lf 6107521035) (lf 6107521035))) (node (node (lf 12282306727) (lf 1908841) (lf 3383707) (lf 12282306727)) (node (lf 1499191) (lf 7986798647) (lf 138555109113976) (lf 1499191)) (node (lf 68723570860061) (lf 9445872513900345131228) (lf 68723570860061) (lf 68723570860061)) (node (lf 65426781003799) (lf 3359031) (lf 65426781003799) (lf 65426781003799))))) (node (node (node (node (lf 141838208024582) (lf 135254830153943) (lf 3277113) (lf 141838208024582)) (node (lf 3825541159) (lf 15638257833) (lf 3539327) (lf 3825541159)) (node (lf 65424767508503) (lf 16712130743) (lf 65424767508503) (lf 65424767508503)) (node (lf 106115557187757) (lf 9445872510601273245884) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 3691175955) (lf 16644776088) (lf 3162451) (lf 3691175955)) (node (lf 15906218155) (lf 8389500973) (lf 136349911810076) (lf 15906218155)) (node (lf 35737953558581) (lf 113643491687329514818043960) (lf 35737953558581) (lf 35737953558581)) (node (lf 532543) (lf 2056383) (lf 532543) (lf 532543))) (node (node (lf 3959660571) (lf 6241869853) (lf 3539297) (lf 3959660571)) (node (lf 1450153) (lf 111830139851395168316571698) (lf 136351925076026) (lf 1450153)) (node (lf 106115288703129) (lf 1024123) (lf 106115288703129) (lf 106115288703129)) (node (lf 106115557105825) (lf 17249018049) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 19193643030) (lf 1892455) (lf 3424633) (lf 19193643030)) (node (lf 3825639475) (lf 138554908754100) (lf 136353804124246) (lf 3825639475)) (node (lf 102816351084699) (lf 2072701) (lf 102816351084699) (lf 102816351084699)) (node (lf 1818766) (lf 3408159) (lf 1818766) (lf 1818766)))) (node (node (node (lf 2885902347) (lf 1108007568621101206) (lf 3522875) (lf 2885902347)) (node (lf 12416524455) (lf 7449976931) (lf 119856968712216) (lf 12416524455)) (node (lf 93696104730989123407757334) (lf 16577781975) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103916399599773) (lf 1056831) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 5838921751) (lf 12765696388745191374922) (lf 3490135) (lf 5838921751)) (node (lf 11879669927) (lf 16913375404) (lf 117659958689846) (lf 11879669927)) (node (lf 66524279136281) (lf 136905775456441) (lf 66524279136281) (lf 66524279136281)) (node (lf 12953575611) (lf 1153058960070918334) (lf 12953575611) (lf 12953575611))) (node (node (lf 3959644171) (lf 8389369885) (lf 3391851) (lf 3959644171)) (node (lf 1466419) (lf 1126035163149394098) (lf 119859653066816) (lf 1466419)) (node (lf 136902151184537) (lf 8255332443) (lf 136902151184537) (lf 136902151184537)) (node (lf 9445602264933327044768) (lf 3326211) (lf 9445602264933327044768) (lf 9445602264933327044768))) (node (node (lf 1417385) (lf 108203214782563847118569510) (lf 3187075) (lf 1417385)) (node (lf 12416622771) (lf 8121147495) (lf 136354072559706) (lf 12416622771)) (node (lf 9224227824150619963546) (lf 114852675792889672658419772) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241853525) (lf 3178789) (lf 6241853525) (lf 6241853525)))) (node (node (node (lf 3422724115) (lf 5973401673) (lf 3440961) (lf 3422724115)) (node (lf 1400875) (lf 7315480619) (lf 100066027552796) (lf 1400875)) (node (lf 101717107859607) (lf 2039929) (lf 101717107859607) (lf 101717107859607)) (node (lf 139101174472885) (lf 974959) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 1253401) (lf 137453853442267) (lf 3490139) (lf 1253401)) (node (lf 104465417191566) (lf 1908913) (lf 136351656640566) (lf 104465417191566)) (node (lf 106115288719541) (lf 136904835801273) (lf 106115288719541) (lf 106115288719541)) (node (lf 1564859) (lf 8658067521) (lf 1564859) (lf 1564859))) (node (node (lf 12483526811) (lf 14967070935) (lf 3482023) (lf 12483526811)) (node (lf 11289920815357093109778) (lf 68727597867123) (lf 1785946) (lf 11289920815357093109778)) (node (lf 33539064487963) (lf 8255135803) (lf 33539064487963) (lf 33539064487963)) (node (lf 7047028807) (lf 3514795) (lf 7047028807) (lf 7047028807))) (node (node (lf 1368103) (lf 15571148966) (lf 3416479) (lf 1368103)) (node (lf 16443187381) (lf 7986896983) (lf 138553901154406) (lf 16443187381)) (node (lf 35738222026781) (lf 139104664527037) (lf 35738222026781) (lf 35738222026781)) (node (lf 65426915254355) (lf 3162407) (lf 65426915254355) (lf 65426915254355)))) (node (node (node (lf 1237015) (lf 8120901657) (lf 3178821) (lf 1237015)) (node (lf 1417261) (lf 13355992209000642658378) (lf 117658213859356) (lf 1417261)) (node (lf 9076653869361651925142) (lf 66528305946681) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9298010295745849426076) (lf 2105591) (lf 9298010295745849426076) (lf 9298010295745849426076))) (node (node (lf 119307817394327) (lf 1810525) (lf 3408225) (lf 119307817394327)) (node (lf 4362477609) (lf 64329148424243) (lf 117660227125306) (lf 4362477609)) (node (lf 106115288719513) (lf 9445854497302006923448) (lf 106115288719513) (lf 106115288719513)) (node (lf 11806492703664705601584) (lf 17249050873) (lf 11806492703664705601584) (lf 11806492703664705601584))) (node (node (lf 121506572230797) (lf 193522637176920) (lf 3277173) (lf 121506572230797)) (node (lf 133603213631667) (lf 139104933028083) (lf 2064508) (lf 133603213631667)) (node (lf 94905178124557991190806554) (lf 16846315739) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241755211) (lf 3277077) (lf 6241755211) (lf 6241755211))) (node (node (lf 15503532199) (lf 66527500755017) (lf 3408255) (lf 15503532199)) (node (lf 31339772796967) (lf 7986667575) (lf 31339772796967) (lf 31339772796967)) (node (lf 68723839311925) (lf 9445872513900345131196) (lf 68723839311925) (lf 68723839311925)) (node (lf 12618104419557713788998) (lf 3424567) (lf 12618104419557713788998) (lf 12618104419557713788998))))) (node (node (node (node (lf 2617319431) (lf 122060287959190) (lf 3359035) (lf 2617319431)) (node (lf 3825606697) (lf 136904835915945) (lf 102264782405656) (lf 3825606697)) (node (lf 65424633258007) (lf 16577880295) (lf 65424633258007) (lf 65424633258007)) (node (lf 106115557187741) (lf 1056891) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 5838659603) (lf 1794139) (lf 3342675) (lf 5838659603)) (node (lf 12685025453) (lf 68726792233005) (lf 138548935098396) (lf 12685025453)) (node (lf 35737953558569) (lf 113643749955258445145505848) (lf 35737953558569) (lf 35737953558569)) (node (lf 4228341815) (lf 2023647) (lf 4228341815) (lf 4228341815))) (node (node (lf 6107144219) (lf 68725718605853) (lf 3424615) (lf 6107144219)) (node (lf 1581233) (lf 135806129692851) (lf 138550948364346) (lf 1581233)) (node (lf 136902151184565) (lf 8389615707) (lf 136902151184565) (lf 136902151184565)) (node (lf 9445602264933595545776) (lf 2105537) (lf 9445602264933595545776) (lf 9445602264933595545776))) (node (node (lf 106113677893785) (lf 57731273252903) (lf 3449251) (lf 106113677893785)) (node (lf 7852171315) (lf 138555110105268) (lf 138552827412566) (lf 7852171315)) (node (lf 7010609527555859234970) (lf 68727732084845) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 63228026216531) (lf 3440927) (lf 63228026216531) (lf 63228026216531)))) (node (node (node (lf 5033385995) (lf 135254830145686) (lf 3350935) (lf 5033385995)) (node (lf 15637749927) (lf 7449976907) (lf 126454038577176) (lf 15637749927)) (node (lf 93696104730988573316399126) (lf 16577781943) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139100906021037) (lf 1007735) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 118209782161559) (lf 12765696388745191374874) (lf 3359067) (lf 118209782161559)) (node (lf 11476983951) (lf 909415) (lf 119858981978166) (lf 11476983951)) (node (lf 66524816023605) (lf 141303956283609) (lf 66524816023605) (lf 66524816023605)) (node (lf 12953575607) (lf 2105473) (lf 12953575607) (lf 12953575607))) (node (node (lf 6107127819) (lf 139103053766813) (lf 3457387) (lf 6107127819)) (node (lf 63225878470707) (lf 137455330025650) (lf 126456722931776) (lf 63225878470707)) (node (lf 9150418326558640242840) (lf 8255332411) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 178126521466952) (lf 3350935) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 1482921) (lf 108203214782563297027211302) (lf 3219847) (lf 1482921)) (node (lf 12685058227) (lf 8121147479) (lf 138553095848026) (lf 12685058227)) (node (lf 1548349) (lf 114852675792889672658288700) (lf 1548349) (lf 1548349)) (node (lf 7852433429) (lf 3195173) (lf 7852433429) (lf 7852433429)))) (node (node (node (lf 3422740499) (lf 8120901719) (lf 3506497) (lf 3422740499)) (node (lf 3959791659) (lf 7449894955) (lf 102265050841116) (lf 3959791659)) (node (lf 100617327796375) (lf 66528440393817) (lf 100617327796375) (lf 100617327796375)) (node (lf 106115557073053) (lf 974911) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 10330573028832560988180) (lf 122060556427418) (lf 3539291) (lf 10330573028832560988180)) (node (lf 104465417158798) (lf 140753327947952) (lf 138550679928886) (lf 104465417158798)) (node (lf 101717107974297) (lf 9445854497302812360920) (lf 101717107974297) (lf 101717107974297)) (node (lf 1564855) (lf 1056889) (lf 1564855) (lf 1564855))) (node (node (lf 14631010459) (lf 1827035) (lf 3391859) (lf 14631010459)) (node (lf 102816619602099) (lf 13724918087124272185396) (lf 1884262) (lf 102816619602099)) (node (lf 94905178124558541550665770) (lf 16980599027) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7047028745) (lf 3547567) (lf 7047028745) (lf 7047028745))) (node (node (lf 56628540153895) (lf 135255501365414) (lf 3506557) (lf 56628540153895)) (node (lf 16443220149) (lf 7986896951) (lf 136355683172466) (lf 16443220149)) (node (lf 68723839311931) (lf 139104664395965) (lf 68723839311931) (lf 68723839311931)) (node (lf 48934106587159) (lf 3162419) (lf 48934106587159) (lf 48934106587159)))) (node (node (node (lf 3691192343) (lf 136903762043033) (lf 3260741) (lf 3691192343)) (node (lf 3288703019) (lf 13355992209000642658346) (lf 119857237147676) (lf 3288703019)) (node (lf 9076653869361651826838) (lf 113643749955258445950943320) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1564735) (lf 2105567) (lf 1564735) (lf 1564735))) (node (node (lf 119309428072601) (lf 6241869909) (lf 3440993) (lf 119309428072601)) (node (lf 12953460909) (lf 111830139851395719213367378) (lf 119859250413626) (lf 12953460909)) (node (lf 136902151184567) (lf 9445854496202495295672) (lf 136902151184567) (lf 136902151184567)) (node (lf 11806492703664705568816) (lf 2105597) (lf 11806492703664705568816) (lf 11806492703664705568816))) (node (node (lf 19193348118) (lf 23623368796) (lf 3309941) (lf 19193348118)) (node (lf 102266796671155) (lf 139104664576181) (lf 119861129461846) (lf 102266796671155)) (node (lf 103916399648939) (lf 16846315707) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315497035) (lf 3293461) (lf 7315497035) (lf 7315497035))) (node (node (lf 15503646887) (lf 66527500754985) (lf 3441023) (lf 15503646887)) (node (lf 31339772796951) (lf 16712130803) (lf 31339772796951) (lf 31339772796951)) (node (lf 68723839311917) (lf 9445872513900345000124) (lf 68723839311917) (lf 68723839311917)) (node (lf 12618104419557713788950) (lf 3506487) (lf 12618104419557713788950) (lf 12618104419557713788950))))) (node (node (node (node (lf 2617434119) (lf 1108007568621101206) (lf 3391803) (lf 2617434119)) (node (lf 7046832169) (lf 16712016041) (lf 1245208) (lf 7046832169)) (node (lf 93696104730989123407855654) (lf 16577880279) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 139101174472891) (lf 1056887) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 3691175943) (lf 51133398212635) (lf 3359063) (lf 3691175943)) (node (lf 15906349229) (lf 1639378441399271468) (lf 102266795671606) (lf 15906349229)) (node (lf 35737953558553) (lf 113643749955257345633878072) (lf 35737953558553) (lf 35737953558553)) (node (lf 516155) (lf 2023615) (lf 516155) (lf 516155))) (node (node (lf 50031738724379) (lf 8389369941) (lf 3457383) (lf 50031738724379)) (node (lf 12953460909) (lf 137455464251635) (lf 1572928) (lf 12953460909)) (node (lf 106115288604825) (lf 8389615675) (lf 106115288604825) (lf 106115288604825)) (node (lf 9445602264933595545760) (lf 3162371) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 10805805208) (lf 108203214782563847118798918) (lf 3506553) (lf 10805805208)) (node (lf 4094107701) (lf 2023543) (lf 126458467762266) (lf 4094107701)) (node (lf 9224227824150620029098) (lf 68727329366109) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12470404365078758055954) (lf 3490079) (lf 12470404365078758055954) (lf 12470404365078758055954)))) (node (node (node (lf 5033517067) (lf 1777753) (lf 3375425) (lf 5033517067)) (node (lf 12416589993) (lf 7449976875) (lf 136349643374616) (lf 12416589993)) (node (lf 101717107957927) (lf 16577650871) (lf 101717107957927) (lf 101717107957927)) (node (lf 139100906021021) (lf 1007727) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12215058583) (lf 12765696388745191309338) (lf 3391835) (lf 12215058583)) (node (lf 12819193999) (lf 1941737) (lf 126456051843126) (lf 12819193999)) (node (lf 66524816023593) (lf 136905641238745) (lf 66524816023593) (lf 66524816023593)) (node (lf 1581247) (lf 8658067577) (lf 1581247) (lf 1581247))) (node (node (lf 6107389979) (lf 14832844956) (lf 3342701) (lf 6107389979)) (node (lf 11289668611578937106450) (lf 137455464243378) (lf 136352327729216) (lf 11289668611578937106450)) (node (lf 1531963) (lf 1007707) (lf 1531963) (lf 1531963)) (node (lf 56630687899719) (lf 3449251) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1482925) (lf 16510681319) (lf 3375485) (lf 1482925)) (node (lf 16443154611) (lf 8121147447) (lf 133056342933606) (lf 16443154611)) (node (lf 35738222026805) (lf 114852675792889672121417788) (lf 35738222026805) (lf 35738222026805)) (node (lf 1761367) (lf 3260709) (lf 1761367) (lf 1761367)))) (node (node (node (lf 5570453523) (lf 5973401625) (lf 3522881) (lf 5570453523)) (node (lf 12550774955) (lf 7449698347) (lf 105563585773596) (lf 12550774955)) (node (lf 7010591510958326464662) (lf 66528440393785) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139101174472877) (lf 14093889000144529899582) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 10330573028832560988168) (lf 1126021967399051418) (lf 3318163) (lf 10330573028832560988168)) (node (lf 104465014505614) (lf 1990771) (lf 105565599039546) (lf 104465014505614)) (node (lf 136901614297269) (lf 9445854497302812360888) (lf 136901614297269) (lf 136901614297269)) (node (lf 1581121) (lf 8658034753) (lf 1581121) (lf 1581121))) (node (node (lf 1286173) (lf 1827031) (lf 3424627) (lf 1286173)) (node (lf 133602945179827) (lf 13724936101522781667380) (lf 1982578) (lf 133602945179827)) (node (lf 94905178124558541550665754) (lf 16980599003) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6107537483) (lf 3383707) (lf 6107537483) (lf 6107537483))) (node (node (lf 1324114368224616454) (lf 16510673062) (lf 3359103) (lf 1324114368224616454)) (node (lf 16443154581) (lf 7986798679) (lf 138554706460786) (lf 16443154581)) (node (lf 68723570860077) (lf 139104127525053) (lf 68723570860077) (lf 68723570860077)) (node (lf 65426915254295) (lf 3309875) (lf 65426915254295) (lf 65426915254295)))) (node (node (node (lf 5838675991) (lf 16644776150) (lf 3293509) (lf 5838675991)) (node (lf 11879686315) (lf 13355992208999971373098) (lf 126454307012636) (lf 11879686315)) (node (lf 9076653868811560468630) (lf 113643749955258445950943288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 4362592315) (lf 2056439) (lf 4362592315) (lf 4362592315))) (node (node (lf 7969822186296669536392) (lf 6241869901) (lf 3490145) (lf 7969822186296669536392)) (node (lf 1450157) (lf 111830139851395719213367346) (lf 126456320278586) (lf 1450157)) (node (lf 101717107875993) (lf 2056315) (lf 101717107875993) (lf 101717107875993)) (node (lf 106115557171377) (lf 17249050817) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 157234323734550) (lf 23623368792) (lf 3342709) (lf 157234323734550)) (node (lf 133053122248883) (lf 139104933028021) (lf 126458199326806) (lf 133053122248883)) (node (lf 138001394393267) (lf 16846119099) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315628109) (lf 3375385) (lf 7315628109) (lf 7315628109))) (node (node (lf 126456052383911) (lf 1621361843598065704) (lf 3473791) (lf 126456052383911)) (node (lf 65424767508531) (lf 16712130791) (lf 65424767508531) (lf 65424767508531)) (node (lf 68723839311901) (lf 9445872513899808129212) (lf 68723839311901) (lf 68723839311901)) (node (lf 12618104419557713690646) (lf 3522871) (lf 12618104419557713690646) (lf 12618104419557713690646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x103c1f0c47907c1 0x13f6027805e89f7 0x13fe27584c30346 0x118a20bc3d5082d) (w 0x104e209850188ca 0x118c281c4650879 0x1416190825f08c7 0xe5a283c3e10871)) (q (w 0x11821ebc3d708ee 0x11e423b450988f2 0x97c23bc3970872 0x101623c84048a17) (w 0xfe21e8c3d1088d 0xf541f444478a12 0x120624083968a13 0xfa41cb83d50905))) (q (q (w 0x13f601584fc87d3 0x12f2286c01b0235 0x137a287c34f06a2 0x138a288c2eb05da) (w 0x144e28884f105ee 0x12ca28ac04f00c1 0x12aa28bc2ed05f6 0x145e28b84e305de)) (q (w 0x146617582ef095d 0x146425982f909e1 0xfd623583f48a33 0x34603480d107d6) (w 0x146e0d4801d00c5 0x147605080a306f5 0xb2a28fc405081d 0x50c038452185b6)))) (q (q (q (w 0x11c4239843a8a47 0x149e18583aa8a4b 0x10fa0ddc19f0375 0x14ae20a85298882) (w 0xfea296c0c90395 0x141c12e43cf879e 0x1042297c05d07f7 0x10b2298c47108e6)) (q (w 0x1312216c43908f2 0x101a299c4bd068a 0x14d61f1840788e6 0x14de25c805109a5) (w 0xfc40e683cd0841 0x11f623e83968a73 0x2c2291c1470a45 0x11e41fc453b80fa))) (q (q (w 0x14f6223810a87f3 0x103a29fc4130641 0x32c0ab43f987f2 0x42c1e983fc8a83) (w 0x1194214454387ce 0x7fc2a3c3e50a8b 0x109e23c842683ff 0xf3c1f2447988c2)) (q (w 0x152e0da83aa8a93 0x65c2a6c0bd0391 0x12ac10a84b28a9f 0x109e21384388aa3) (w 0xf9a2a9c47308e1 0x87419c43e787a6 0x155e04680708aab 0x1a4200846d07d9))))) (q (q (q (q (w 0xf4c21f825c87db 0x10061a0836c87a7 0xfc220dc41b0399 0xeaa1e6c069079a) (w 0x27c0b343f18612 0x5a221fc183038a 0x3140e2446d830e 0xefc1ab83aa8ab3)) (q (w 0x1576239842e8ab7 0x157e17e82db0669 0x9d603d828304e9 0xad22b0c30f0419) (w 0xbc427045638512 0x10c24f456585ee 0xfa40314567897e 0x1ac037814c8ad3))) (q (q (w 0x115e23284568ad7 0x5a2298c5310371 0x55a2b6c0eb01e2 0xc822b7c1b90a3e) (w 0x11cc22a45718436 0xf241e3800288ab 0x42c2238324878f 0x3240cd81c48793)) (q (w 0x102a0cdc06b00da 0x4ac2b843d587aa 0x15c623183248817 0x15ce263812909b1) (w 0xde2226c4530899 0x2ca229c37f01ea 0x2ca2bac0a1014a 0x3340ab45778112)))) (q (q (q (w 0x112e239844a8af3 0x5522bdc1390389 0xe7c11c457d87aa 0x11ac211457f874a) (w 0x16060c3837c8847 0x11122c1c35b0471 0x14f418f444588ca 0x72c07881c888cb)) (q (w 0xdd407a82e48a7b 0x14e629c806886eb 0x17c2c2c50704b5 0x102e177840a8b0f) (w 0xb3a2c4c01f00bd 0xf8a2c5c35d01b6 0x14d4030458d88e6 0x163e0d3817502ae))) (q (q (w 0x18a23bc47704b5 0x6e22c8c1090a92 0x17a1dbc3b70a7e 0x71a29fc04f034e) (w 0x163421741c780ca 0x163617f8336885f 0x164e07780f502cd 0x17a2cac50704bd)) (q (w 0xeaa2cbc1a70086 0x8322ccc35d0362 0x15dc05b459b84ae 0x8b4216825a8aef) (w 0x167606d82c8885b 0x96a2cfc5490211 0x18a214c4290a06 0x17a281c1fd0a8e)))))) (q (q (q (q (q (w 0x7fc02f45a18b2a 0xe5a0ffc1a90056 0x90423b45a388f6 0x169e0c281c68b4b) (w 0xe5c238847308f5 0x108621081cc88e3 0xeaa239c3450b49 0xabc19a447b8356)) (q (w 0x110421543358782 0x16961ea84828857 0x17a2d4c39702b6 0x10641ff45ab8a0e) (w 0xe5c084848307ff 0x16b60bc81568833 0x88a2d7c02b00bd 0x88e101820d005a))) (q (q (w 0xb9220fc41f0399 0x16c616382cf01de 0x10ca2d9c4630639 0x16941cb44338882) (w 0x169601581088883 0x712220c44102ad 0x6140b445b582da 0x16e613c82b48b6f)) (q (w 0xce22ddc3bd06fd 0xc242c545bd827a 0x16fe185859a8b17 0x1662205c3b50815) (w 0x6ac21f45998612 0x16be0d485ae887f 0x164227ec1a909f9 0xd1c2c745918352)))) (q (q (q (w 0xe1e580028b1f 0x1a21e5c3eb00d1 0x10740e6406987de 0xfae2418396839b) (w 0xfca1cbc47f072d 0x114403443ef88d6 0x73622881cc80d3 0x107a1eec43707b9)) (q (w 0x103400143f3886e 0x10360d385148007 0x16b220ec3b108e5 0x5cc0dc441f808e) (w 0x11461eb840e886f 0x11ae190847903f9 0xa239c0450b5d 0x11e60318029004a))) (q (q (w 0x6f20bec17d0799 0x4842da41bd88a2 0x12041f3805e88ff 0x11ae010846a8907) (w 0x8b228ac4510371 0xa441b445ad885e 0xa462a9822b057a 0x11aa1b4c0cb0a19)) (q (w 0xb4415e446b8256 0x16d618683aa8a1b 0x170606381830391 0xde41bf80f505c1) (w 0x171616e82c88b87 0x76e0ef81db0535 0xdb40efc52504b5 0x6e4295825a8a4b))))) (q (q (q (q (w 0x11ee1df847a8b8f 0xeaa2e4c0ef05c1 0xfec02f45cb877a 0x5d422881ba8b9b) (w 0x173e18d836c88a3 0x17a2e8c01f0ad1 0xf4c24045ad8b5a 0x4f41e181c487a7)) (q (w 0x47407580e08ba7 0x5d40dc411f823e 0x6ee0ba81ba8bab 0xaf206fc0df02cd) (w 0xdb22ebc47d08ae 0x29c1be45318a62 0x176e0a083388bb3 0x7122eec2a906f5))) (q (q (w 0xcda2efc1ab0306 0x3d40b445e185a2 0x100616984008bc7 0x9a2231c46304b5) (w 0x18a03ac27d00ea 0x38c068427d8056 0xfcc22e82d481c7 0x179607680dc85ab)) (q (w 0xb2a2f3c0a70391 0x32c16142cb85a2 0x16ce2d9825e8bd3 0x7f222cc42b08b1) (w 0x7940fd45eb83ca 0xb4c17483b683f7 0x7c0f28502876f 0x742c8450385e6)))) (q (q (q (w 0x17be1ea81588bdb 0xcda2f8c28104dd 0x92c29242e385c6 0x17d618283aa8be7) (w 0x17de024804b0005 0x17e6096817b0371 0x2da2fdc0bf0165 0xdaa05bc57700fe)) (q (w 0x3640b3428f851e 0x11461a384508aef 0x1fa2fec1470395 0xbcc2f545ff811a) (w 0x180602280608bd7 0x1174069834705ad 0xeaa16bc0e507ee 0x1cc1e4445d8366))) (q (q (w 0xf26137827704f2 0x180e03580bf0ac5 0xb3c16380ef01b9 0xa8e151836a81bb) (w 0xb02302c35b01b9 0x33408342c1819a 0x182606385de8c0f 0x9c22e5c3570b95)) (q (w 0x98415f460b8502 0xac17d81fc8c1b 0x1846125825a8c1f 0xfaa2c8c02b0b21) (w 0x15f61a381750afa 0x184e05880a10131 0x69625481a50971 0x12a230ac2150859))))))) (q (q (q (q (q (q (w 0x186609d86178352 0x186e058810f02c9 0x186430ec1a3098d 0xaae15582b48c33) (w 0x59a231c4630641 0x22c058461f81e2 0x79430a408f811e 0x37a1c8c3910716)) (q (w 0xaa43014615831a 0x3ac30f4621877a 0x90412184a48c3f 0x13ac10d848a8c47) (w 0x127412584ec8c4b 0xb6c1bd46238c46 0x10a621485ea8c4f 0x712314c261095d))) (q (q (w 0xad2315c1ab030e 0x524315462d8502 0xa1614282708c5f 0x177a235c21908d5) (w 0xed427c45df827a 0xd5429046318762 0x121c10c84d88c67 0x122610d84888c6b)) (q (w 0x18de06081390395 0x122631a848909c5 0x134231cc0ef0231 0x65c0e245618ac2) (w 0x38408c463b817a 0x3840af811881c3 0xb0a31ec3a3073e 0x11660f285eb08b2)))) (q (q (q (w 0xb3a31fc2870555 0xd543134641860e 0x1c404b861a8c4f 0x186e0e281390266) (w 0x78a321c30b04dd 0xefc315464584ae 0x18ce17e86328c57 0x11ea313c3bb0c4d)) (q (w 0x95c101447b86b2 0x17061e285c08c8f 0xb5a0ddc3b30375 0xebc20042b98572) (w 0x100618185bc85af 0x18ea2dec3c50ab1 0xd1420f463b877e 0x1d61778074883f))) (q (q (w 0x17e20fdc2f303f5 0xc1c30245f9875e 0x19261dc81b88c0b 0x18fa235c2fb08d5) (w 0xc3c111463f80d6 0x14c61d985308447 0x11422f9c3b10be5 0x67c2be4451833e)) (q (w 0x15f61da85b2833f 0x191a1e4c2ef0791 0x6ac2e045b38616 0x10061e184008b83) (w 0x18ea2dec1af0b79 0xc2c13b4647835e 0x9f60d4827c8c97 0x114231fc3c10c7d))))) (q (q (q (q (w 0xecc0cf44518766 0xb1616285c8833f 0x8da172c2e50591 0x98413445c98476) (w 0x193e294825a8c9b 0x1c409981930389 0x2c405180988ca3 0x195609981c48ca7)) (q (w 0x4cc038465780e2 0x9041c846598272 0x714076811a8723 0x180a32dc65900e2) (w 0x14ee05380a10a76 0x197603e80790ac5 0xeaa2f9c2d30be5 0x6fc1bd465f86b6))) (q (q (w 0x17161aa85c4837f 0x185c32c813d0a75 0x3140ce81cb0392 0x25c25c4661878a) (w 0x69c32c81130162 0x12e2331c19d018a 0x198c2de81a70306 0x199e0d384b88ccb)) (q (w 0x134c02282450a5d 0x136c24c81190afe 0x1e4058816102ba 0x18ac0c0818500e2) (w 0x198c2de86650cce 0x674062801b0716 0x196a0b0c1a90952 0x136a122c3030bbe)))) (q (q (q (w 0x13641c5c4d70722 0xd7403385370ac2 0x10415481670742 0x186c30c8659021e) (w 0x197433081a70b7a 0x2c40b08079048a 0xf14062819d0c2e 0x60c0c08070848b)) (q (w 0x2c403c82450723 0x91630b80c5033a 0x5741c88079022d 0x91404b86590b7a) (w 0x199c30b8161033a 0xf1406385de822f 0x676064857a82c3 0x1c2122c2e10bb9))) (q (q (w 0x95411c452f81aa 0x177e1ac837a8af7 0xa24155461785c2 0xd0423882d68513) (w 0xb2c1b642d7875e 0x11c614382e28597 0xeaa16bc2e905ad 0x163230cc30704ae)) (q (w 0x334084461b8292 0xd640c481688cb3 0xd742f1859c8cb7 0x10c24e459d8362) (w 0x1976030840d0bc7 0x19860d5835902cd 0x1c22f0c2790bc1 0x198e2de8193032e)))))) (q (q (q (q (q (w 0x199617e82db066d 0x98401580cd08b1 0x12a426b84d509a6 0x8cc28784b909a2) (w 0xb9c1808303041e 0xcdc30d833d074a 0xad41b9837706e2 0x199406485bd030e)) (q (w 0xcde1de8663050e 0x1c219ec04f0bc5 0xcdc0a481450552 0xdc40df82b486e3) (w 0xef41cf832b0652 0x61c33041bf866e 0xcae0c385de8653 0xdde0a4814500e1))) (q (q (w 0x8422c45e3866e 0x33413084d1042e 0x135c254820305ea 0x116626a848709a6) (w 0x9662f5842704b1 0xcfc1ab84590971 0xccc2ee832b0742 0xef415a83310502)) (q (w 0x6fc19b814b027a 0x178c0cb8627018e 0x90c26941bf86e2 0xed4285432b8932) (w 0xcce0d386068663 0x83219bc0450929 0xac085437184a6 0x11660d685d2884f)))) (q (q (q (w 0x11022e9c1ad0ca9 0x6c1064441834e 0x181e1e0862c8bc7 0x2c2160c1e50581) (w 0xfca30dc167021e 0x5ec0be43f3848e 0x924123842082f7 0xfce12483f282fb)) (q (w 0x9da316c2b701c1 0x1c03b465580fa 0x1986226829c800f 0x193a24dc24b0935) (w 0xdb429884750632 0xc542e34319871a 0xf1a18ac319062e 0xa042c6404b8096))) (q (q (w 0xa1603d8284862f 0xc6630380a30555 0x8ba23ac5ef07d5 0xb2a149c36f0526) (w 0x50c0e342cb8aa6 0x9c1e341c78322 0x16361f380608a63 0x3ae07680eb0b79)) (q (w 0xf2a16cc1e905b1 0xab426f45c787de 0x69c1a685788bdf 0x6e407f81568af3) (w 0x110c1ea857881ff 0x9b40e9827e8373 0x12402541d384d2 0x9a601185308097))))) (q (q (q (q (w 0x9b615f82d90585 0x15041a382410595 0x9fe1a381a7009e 0xdea05ac1e10169) (w 0xb0a165c0f301e2 0x26405842d984c2 0x138617484e08a63 0x9aa2a0c23b08ed)) (q (w 0x774153426b80e6 0x3b4078811883bb 0x193e184865e854f 0x3821f8c35507e1) (w 0x4a424940e180f2 0xbb417984f48cbf 0x13e412084ea8cc7 0xac2cf85ae8ccb))) (q (q (w 0x96c0fc85aa8b3f 0x16b20fcc38d085a 0x7ce0fc81f303ee 0x7de120834506d9) (w 0x7e605380a50c0d 0x161a2d5c25509d9 0xbdc2574587808a 0xb6c163466985f6)) (q (w 0x11cc12185848cd7 0x10cc0fa822c88e7 0x161623b84810906 0x7ce2c2838d03e5) (w 0xb5a2c2c2430b0d 0xd4c0f9458782fe 0xd4c24141f3809e 0x11e4210466d809e)))) (q (q (q (w 0x19c61a384ec8cdf 0x12b2044c0890569 0xf4a339c4dd0056 0xd242744675847e) (w 0x5ec0be4677869e 0x5f602784a682f7 0x3fa338c3530ce1 0xf8c1f08407081e)) (q (w 0xbd4066844081ff 0xea41d080de8cf3 0x185c07785de8cf7 0x138427145df873a) (w 0xd3c27644e18cc6 0x197c25146638686 0x137c17c84aa8cbf 0xbcc27744ab8cd2))) (q (q (w 0xb0a26fc56509be 0x4c22b2c0cd03ca 0x76411843ed87da 0x12ba0ecc34f009a) (w 0x1302334c2f505e2 0x91233ec34906a2 0xfec300467f832e 0xd4426146818486)) (q (w 0x3b407a82c88d07 0x1312076c3a50742 0x129a164c3510686 0x1034262468586a2) (w 0x19e61a686788d0f 0x13da299c6710a65 0x1302338c34d068e 0x130633884c50682)))))))) (q (q (q (q (q (q (q (w 0x130a338c0c70389 0x13e2344c4eb009e 0x1892248c4910436 0x1392312c48904a6) (w 0x126e31182530936 0x19fe1df806f0cfd 0x1a2e1a1834909ed 0x13ba343c68709d9)) (q (w 0x13d2346c2e905d6 0xf14304468f85e2 0x1a3434784f08d23 0x4e403684708d1b) (w 0xa0c1554471878a 0x3261e2806b0192 0x1a3e24a80450979 0x165e2cb853f0939))) (q (q (w 0xc5a2a6c1950a99 0x69c0ab43178782 0x5660d3815882af 0x5520adc1a702b5) (w 0x69c20f4155834e 0x18be1dd862e883f 0xcca2eec3bd0bb9 0x6fc33f433385ea)) (q (w 0x169e0d585a68cff 0x1962213c2fb084d 0x3542ce465985ea 0xdc618383708b3b) (w 0x11c22d2c2fb0b49 0x1bc1224471837e 0xb061a582c0848b 0x167a32ec1a70cb9)))) (q (q (q (w 0xd2c2b2459f8352 0x16a60d385a88acb 0x11d2349c3b90a29 0xe1c18a4475834e) (w 0xa4e1a18292862b 0x1962213c1a9084d 0xc242ce4659834e 0x16960d485a48b3b)) (q (w 0x11c20fbc3b103ed 0xef412244718606 0xb0617d82c0848b 0x167a2c8c2fb0b21) (w 0xbec0ff459f85f6 0x159617d856483ff 0xc5234ac1a30d25 0xec413f4315872a))) (q (q (w 0x136c1a085f284ff 0x17ce26b849909b2 0xdf234bc0a300e1 0xefc2a745418a82) (w 0x18de0d686368a9f 0xd042ae84550521 0x127c02384e68523 0x136410a85f28d33)) (q (w 0x85425d45f389a2 0xa9e153863c8977 0x16f231ec1ad0339 0x140c243469b8276) (w 0x59429b84d109ae 0x28c0588067021e 0x314099856300e2 0x6b40a781170b7a))))) (q (q (q (q (w 0x43e34d84890c7a 0x14120b2c2ad09dd 0xab427944ef85a6 0x142c0b284ef0a07) (w 0xab42e844ef8982 0x13bc27184f1091e 0x13042de8121022e 0x1a6c24484e1021e)) (q (w 0x123e04b8070821f 0x43c271c30d0ca9 0x6140b685f2821f 0x29c14444ef821e) (w 0x66c0e180a78ac6 0x6b408781c109de 0x16d403e82a68a0b 0x1e429842a7861a))) (q (q (w 0x6542e8c0710b6b 0xa9c0e185050322 0x6b408781c109de 0x29e0cd80a6821f) (w 0x6b4062853d00e1 0x14ec0e4419b8c6e 0x6b4087819b018e 0x43e10a84e4818f)) (q (w 0x16f20e1c24104b5 0x142a053c0c5014e 0xb2428981170912 0xa240468530854f) (w 0xab425f44ef8556 0x14ee156849e8a0b 0x70a2f9c2ad09cd 0x122420683e10872)))) (q (q (q (w 0xa9c28185050be6 0x31c0d685990c9e 0x18de2848062854f 0x1954153464f88d2) (w 0x13ba153c0c70612 0x3142de80a7032a 0x195434dc1ad0b32 0x31c18482a70276)) (q (w 0x2c40898560818f 0x38603680e0854f 0x4620cac1950ce1 0x7041c8815f00f2) (w 0x1a5c153415f835a 0x18f42de85d30ac6 0x6b41d580c502be 0x57e06381ef061e))) (q (q (w 0x57e0af85c10335 0x6b4053813b00cd 0x44c10640a782be 0x180c0ca81138ca6) (w 0xc3c0d680c509de 0x6b409c80e08383 0x57c0e080a6854f 0x179c0cd40a7818e)) (q (w 0x57c1538563014e 0x314063830f035a 0x13bc0898602814f 0x6b405385990d36) (w 0x195406280c7061e 0x195a053c0c7061e 0x6b431e80c50c42 0x174a063c0a7030e)))))) (q (q (q (q (q (w 0x3042da41138326 0x13620e0c1ad02bf 0x12ec26142a7842a 0x13be12184ea861f) (w 0x188408981c100e1 0x138c05380c7018a 0x4640558166814f 0xf1405340c78a5e)) (q (w 0xb962ce82e48383 0x7da297c02d0ac1 0x10a20efc24103be 0x14bc24342438486) (w 0x73c00184208853 0x17ac0fd8029004a 0x7ee15684cc839f 0x13b424e86230b0d))) (q (q (w 0x161e12083d28a5f 0x187216cc1e505b1 0xa4421d459d8382 0x90416981e504b6) (w 0xcc42f7850302ca 0x43c2f785868663 0xcc63468331042a 0x10b221dc2ad09a9)) (q (w 0x59429d81e5008a 0x167419584770bde 0x10ec2a045878d1a 0x161c0c78169058a) (w 0xef41ac83ab0d1a 0xb160d8859d0662 0x88c162821509a1 0x16641de82e4858b)))) (q (q (q (w 0xb1406d835d0612 0xef41f842c589a6 0xb4c0ba81de85cb 0xfc6346850a83bf) (w 0xb1426882150cce 0x77c26d45418876 0x77e26384b909ae 0x10722a0c2230a81)) (q (w 0x144c20ec4db0876 0x12e40d381b505ca 0x134410a82c50a82 0x69c28542c58446) (w 0x1e4058454185d6 0x134a2c3c1b50186 0x17cc2a042c5858a 0x12f427384d1042a))) (q (q (w 0x134c1a782c489cf 0x14961698524858b 0x59623b81650a06 0x1676162835f0471) (w 0x5d40b2823b0469 0x187426383f10a0a 0x704162868d0b3a 0x594281850a82cb)) (q (w 0x5960e0868d0c3a 0x8541f8c22309a1 0x8e20b2c1650b3b 0x160c162816506ae) (w 0x6d42e54165858a 0x59419f82388b07 0xe2c2684165858a 0x14ba162c04109a6))))) (q (q (q (q (w 0x132c27485f30a6e 0x53c34582c50662 0xb160b281c10446 0xb140e081df09a5) (w 0x86c21484d083bf 0xb5a0efc1df042a 0x10ec0bf824b0346 0x126426b84db098e)) (q (w 0x68c25b417f80a2 0x10ec2a0424b834e 0x5fc34584b909aa 0x5940e081df0b3a) (w 0x34604e80d082cb 0x10cc11e81d9039d 0x11dc0f286750856 0x10ec26881a30902))) (q (q (w 0x88c26b84c709aa 0x19dc34681c109a6 0x8ec119417f8b3a 0x68c1a4821508ee) (w 0x135c263843b07e2 0x1a340e0835902fe 0x92c285416582ca 0x5940e0867d0d1a)) (q (w 0x162c0b2c59d0876 0x144c125841c82ff 0x134410a81b505ca 0x143c0b281c109ce) (w 0x12e20bfc22302fe 0xd6c2d841cf86a2 0x5fc0b283090b06 0x5fe28f815482cb)))) (q (q (q (w 0x128a0efc1af0a4d 0x13c116417982f2 0x8b629f842f0447 0xf22125c1a70ba9) (w 0x154c2e742c58256 0xc542d184770d2a 0x9fe203827e862b 0x17a198c1470a59)) (q (w 0xd4c111438b8a86 0x8b61a9822c87e3 0x123a20ec3b509b1 0x6cc0b5816901b2) (w 0x10ae032814c8853 0x13d225bc1af0a99 0x12ca273c2ef05ea 0x12c627384b105d2))) (q (q (w 0x1b4143814905c5 0x14c11c4149837e 0x139e2ff80b085c7 0xcde02f853f066d) (w 0xd640c3814501bd 0x1cc0e944f58c56 0x13d40a2848e8a27 0x5160d7862b0c5e)) (q (w 0x3fa247c0970151 0x3fe1c68395070e 0x40e08281030add 0x92a082c3590c29) (w 0xce21c3c40d09f6 0x97a09bc1370c72 0x95c10543958872 0xed410a84768417))))))) (q (q (q (q (q (q (w 0x147e1df858089eb 0x132a293c21b04b5 0xc1413b452d8bd6 0xe9409a811a8a5f) (w 0x30c15a41358752 0xee42634287850e 0x334021859e8a83 0x3c6078837c8a87)) (q (w 0xe8416f82cb0671 0x10bc1184339874a 0x15be18185da885f 0x17c206fc61f01bd) (w 0xbf4335458185fe 0x80c268459d86aa 0x16d418084d08b6b 0xaa40cc85ba8b97))) (q (q (w 0x59e0d981668b9f 0xcaa29ac53502b1 0x1c41e9823b0b9e 0x19ac143867705ee) (w 0x95c12a833909a2 0xab41dd83a1074a 0x10840ec8478850f 0x7d4109855d07ce)) (q (w 0x12042b4823d047e 0xd3c1e9850b0b46 0x8ec1fd80608657 0xd5c11c82330082) (w 0x172c17b832b09a6 0x19ba143c2ad050e 0x175a195c5cb0426 0x134426982d103ca)))) (q (q (q (w 0xe9412b8255066a 0xa6c14e800f0656 0x7ac22583e703b6 0xf4c28585a30902) (w 0x135c17882610692 0xa84157843b0abe 0x131c26a81a3050e 0x12f2007c3bb0a82)) (q (w 0x3a0edc597066e 0x7c0fe400f8b02 0xe740ce41eb8432 0x31c0e2419d8752) (w 0xea41d283a1033a 0x31e0c0839d0c12 0x8660d985fd0721 0xe5a143c1470b4d))) (q (q (w 0x364167429b889a 0x1fc05842a186ba 0x3ee07d81d28657 0xdbc0e9c28d045d) (w 0xa362b88610845f 0x16da19ac1ab0389 0x50c2de43378356 0x196418d82c08287)) (q (w 0x10d41ff802b0c1e 0x79421884570a8a 0xc6e0d783308583 0xcc60d3858d0901) (w 0xce610882130841 0x81a210c3550be9 0x68c21b4207873e 0xa6e14d829e8863))))) (q (q (q (q (w 0xeb41ce83c30381 0x154c1478154853f 0xaa42b1428f880e 0x4cc06343ad80d6) (w 0x25c0c1861a818f 0xe740da8609017a 0xfe412543c38742 0xbc426b43f98cb2)) (q (w 0x10de0d7855a886b 0x134a105c30b0415 0x36c238444d8696 0x156c30480708ab7) (w 0x446088829f01aa 0x10d626a84350ad1 0x10d22adc0bf00e1 0x1352131c2630876))) (q (q (w 0x18742a0826304ee 0x6c06d83030222 0x115c15f4111822a 0x135c1a48110822b) (w 0xd2426b40db81b6 0x98e2e484768223 0xcd221ac52d0991 0xe42264c39d018a)) (q (w 0x576264815d0b0e 0x3540ae813900e1 0x1e403840d58786 0xe7421f80c700f3) (w 0xe941d481190742 0xf0c03840c781aa 0x31e06381390266 0xe741d082cb0b79)))) (q (q (q (w 0x576323807081ab 0xea41d0839d0c31 0xc9c13c82708787 0x144421e807d0a02) (w 0xed41d2846304b6 0x12240ae812105a2 0xb840ae813b0786 0xdec1bf823b01aa)) (q (w 0x3561d0839d033a 0x1c409dc3a902bd 0x31c06a81970326 0x4e416380e081ab) (w 0x65c1b9819300e2 0x5761d483a50742 0x57e03881330b79 0x31c06a815d033a))) (q (q (w 0x35626c80d50552 0xe8409c85b101c1 0x57603883a9074a 0x32c06b841f0941) (w 0x46c00d805e833b 0x79428483d5033a 0x85412d842d0886 0x4cc1d483a509a2)) (q (w 0x4d20cec04f034e 0x79400d84f701ae 0x1294272842d0b0a 0x95c027819d021e) (w 0x18c41d4839d038e 0x31c112853309b2 0x46a0cec1a701aa 0x14fc00d832781d6)))))) (q (q (q (q (q (w 0x142409983a9074a 0x121a1b9c25b0886 0x136431883730436 0x3540ae819d01aa) (w 0x6442ac419d818e 0xea41ce819d0c46 0x3540ae8133044a 0x57606384b9018e)) (q (w 0x10320cec0c70971 0xdce06a863107f6 0xe521e1c5b109ad 0x1a1c03283e10922) (w 0x31c1b982410c46 0xe5611280d50c62 0xe542a6862306e5 0xe74112815d033a))) (q (q (w 0x134a06ac0d50752 0xe9432a415d84aa 0x57606a815c833b 0xea422c81e10ae9) (w 0x103205ec15d017a 0xe94193415d87d2 0x165a193c1330752 0x95424e437384aa)) (q (w 0xdcc1f084390c22 0x95426e4373842a 0xe541b985aa872b 0xdcc12a84bc86e7) (w 0x31c26c80d50c62 0x44c1d481c50322 0xc9c00d839d018a 0xec11043738266)))) (q (q (q (w 0x3d419383730802 0xe7409980c5038a 0x189429242218752 0x35431884ed09d2) (w 0x14cc076840109b2 0x94c100802d0936 0x64407a822103de 0x31408981c502da)) (q (w 0x4cc06383a9073a 0x2f41ce819b064e 0xb405e8070805b 0xb606380bd0276) (w 0x1c205ec24103e5 0x70206ac08b0ada 0x1872076c3a50606 0x18c40764113822e))) (q (q (w 0x18c405340ed8606 0x6fc20e4117853e 0x88c15d81f68277 0x101c2ae855302ae) (w 0x904206804f07c6 0x120c1b484408337 0x18c427183ac8383 0x4f409c80a700e2)) (q (w 0x29e14f80c50266 0xa7c0d686470ca1 0x100401d80668267 0x3ac07a81910236) (w 0xa7c0d681cb0b7a 0x45c07680c5014e 0x12641d886808077 0x136c029823509a6))))) (q (q (q (q (w 0xec038819504a2 0x3140d680a70266 0x1ac2e8403b853e 0x3140d6803b00da) (w 0x472016c02d0226 0x31c2cc403b81b6 0x29e016829f00a7 0x11c403881810b79)) (q (w 0xb409e8161014e 0x19fc31e815e814f 0xb408b8359030e 0xb406380a7053e) (w 0xb614f802d00a6 0x96a029c06f0209 0xec08c40a7842a 0xa1201dc3030362))) (q (q (w 0xc042aa40c785fe 0x3b62c5811081b7 0x44207ac34309b5 0xc2416741058c66) (w 0x125208bc111067e 0xd6428f411986a2 0x4ce1dd855e8237 0x92a09cc1bf001d)) (q (w 0xf140a4413d8766 0x57e17681ea8293 0x3820b0c3b10385 0xed40b240e1836a) (w 0x6461ae842882cb 0xa8209bc303026d 0xef41d64195874a 0x6c60d3866c835b)))) (q (q (q (w 0x118a0d4c1a90715 0xbb427a41c3876a 0x7be1d9838683d7 0xb620f9c3b307f1) (w 0xebc29241f7869e 0x8861c4828e8403 0x1192111c3b50519 0xd340cd423585de)) (q (w 0x92e1dc83148337 0x7da0b2c31302c9 0xd0410041f785e2 0x8861a182208403) (w 0x3d20d1c1a30495 0xbf42904105820a 0x94e284827c8497 0x85412f82858886))) (q (q (w 0x1a141c281050d06 0x3140e4428d822e 0xefc14681ab030e 0x8540e1428d81ea) (w 0x44419f82ce851f 0xa861a784d2853f 0xcfc14f83a50466 0x18ac2918066853f)) (q (w 0xb3416e80710182 0xa7c14680590222 0xcfc07a818702d2 0x3d419480970356) (w 0x854142825a8183 0xe1411d81050d06 0xa1608b80c10d0a 0x16bc0208255046d))))))))) (q (q (q (q (q (q (q (q (w 0xe142ca850f067e 0x1a0c08b8685042a 0x3060608285020a 0x1362082c25308d1) (w 0x3d4088833f0496 0x30606084c681eb 0x12a211bc2550465 0xb441664117822e)) (q (w 0xe341c2833f0642 0x30408b81290222 0x85408b810501ea 0x190426840c181ea) (w 0x306088833f0182 0x134207ac1290951 0x5dc151410584ae 0x92e2b88160822f))) (q (q (w 0x94e245801d0959 0x12da142c1290831 0x224138428d80ca 0x17641bc40898506) (w 0x19743478060853f 0xea41ce86708547 0x5761a9815c85b3 0x13ac18ac1290279)) (q (w 0xca62ca8060864f 0x18621a1c0c30ab5 0x12ba1a7c35d0366 0xcfc33543538056) (w 0xda6164811105fa 0x11aa135c27904d5 0x1540b5437383ca 0xe1619e868e86f3)))) (q (q (q (w 0x15e20afc54702bd 0xf8c203865908fe 0x12b21c3c3e5079e 0xac142417d82fa) (w 0xb3c25482ed0196 0x131c26c82a10b16 0xa1630e854109a2 0xe26300827d0925)) (q (w 0x56c11882990ac9 0xf8c203855d08aa 0x12741c281db03ca 0x46624a80cd0232) (w 0xe74078c0f301e1 0x98425f42318742 0xe2e10a850a8533 0x6060d581810aed))) (q (q (w 0xb060f282c107e1 0x14fa1c6c6770a15 0xe021cac13d09f6 0x73a1c0c3830732) (w 0xd4419840ed81da 0x3fc081805e839f 0xd440d381cf0952 0x4f207fc1750766)) (q (w 0xacc32141038a56 0xbbc2c084d8839f 0xb3a159c2f909aa 0x7e427340d781ae) (w 0x160419541f98142 0x9ba177c06b012e 0x15ac0328379073e 0x18240c1832b05de))))) (q (q (q (q (w 0xaac03580970b82 0xaae0d783c5005a 0xbbe1c8814300e1 0x8660d782190391) (w 0x18fc0a5869105dd 0x154411184b28663 0xf941e784270926 0x82c26885170712)) (q (w 0x48401c803d00e6 0x25c30480b109ce 0x9e40d7802d0226 0xf1410c80650556) (w 0x82e1b18331044a 0xdbc29d804503a5 0xf9c2ae85530902 0x188c089834507c6))) (q (q (w 0x1282022c22506c6 0x14ec251834f05ae 0x1141c4860109a2 0x24428c85bd02da) (w 0x18c410582ef0192 0x86403286230662 0xaac1e2802d0226 0x182022c363044a)) (q (w 0x149c26c40c98082 0x3241f08439090e 0x44c19b82410c62 0xb4022814d01d6) (w 0xaac0c285bd0122 0x92a064c363044a 0x3ae26c84870436 0x192c0e9c0ad03c5)))) (q (q (q (w 0xd8c31880ea8417 0x484064835d0962 0xb403381850b7a 0x11411282ab04f2) (w 0x25c1bb404586c6 0xa041c8832b0b7a 0x6bc01680450c7e 0x1161b182250556)) (q (w 0x14f42e0809100e1 0x1141e281af0396 0x11611283630556 0x11b2048c1a700c5) (w 0xaa42dd40c986b2 0x1ec13940eb831a 0x314022407b8506 0xf041408318808b))) (q (q (w 0xf14032831a830b 0xd641de845c80cb 0x14540a984188397 0x8660db85410906) (w 0x131a111c2ed0715 0x11c24b4225805a 0x44417483ea8497 0xc342a5428389ae)) (q (w 0x8f411f841a8557 0x9fe13f84d6847b 0xb3216bc07b0299 0x22c0b1807105ba) (w 0x3561ac81ab01aa 0xf9413285010645 0xb4402e81ff0352 0x58c29782cd09aa)))))) (q (q (q (q (q (w 0xbec090835901aa 0x842ce863509b2 0xefc19a8523090e 0xb425484d1030e) (w 0x60403840218082 0x17b202ec1ab011e 0x17401080c90196 0x4841ac8523090e)) (q (w 0xefc0d58187066a 0xb426884a905f6 0x104065859e8043 0x1ac04b819102ce) (w 0x8401684a90242 0x61c1ac84d1066a 0x2d2010c0c5077e 0x164033405d8116))) (q (q (w 0x1c42b6823100b3 0x6ac0e4835900ba 0xefc0c383350a46 0x3cc02c811a80bb) (w 0xeac18882d70ada 0x6ac29181c900ba 0xcd4016814506b2 0xefc0c38021018a)) (q (w 0x16404b805280b3 0x860d5802d0042 0x97a029c2ff04e1 0xd7426b4059876a) (w 0x19e16784d680bb 0x1ac31d842b0a9d 0x22e0df802d00de 0x11ea047c38700bd)))) (q (q (q (w 0x108426b40b58616 0x35613784d48193 0x812079c3b109b5 0x150208dc209074a) (w 0x10c251413b8276 0x3ce09d80f28087 0x3cc2ae8553045d 0x9542ce86628277)) (q (w 0x13c0ba8156828b 0x60618484d682cf 0x135a0c3c35b09ad 0xbf426b41a9860e) (w 0x36606c84d68357 0x135a0e4c2dd09ad 0xb3426b41ff858e 0x8be15b82e08413))) (q (q (w 0x96a118c0f304bd 0xd5426b425b81e6 0x99616d84d684bf 0xc92138c0f30641) (w 0x3cc18e42c781e6 0xb3e079831e859b 0xdaa16bc0f306dd 0x3cc12e42db81e6)) (q (w 0xb76079836c84bb 0x135a170c2b706c1 0x3cc2b442fd860a 0xc1e0798476860b) (w 0x1062184c58b09ad 0x3cc2d0430d81e6 0xc66079842c8623 0xf5a18dc2b70b85))))) (q (q (q (q (w 0x3cc1f5431d81e6 0xc86079847c863f 0x1202191c0f30b45 0x3cc1cb432581e6) (w 0xcd607985a88663 0x135a19bc0f30905 0xadc08f43458c0a 0xd56079850a823f)) (q (w 0x175a1adc0f30791 0x3cc1e9435d81e6 0xdae07985cc86c3 0x135a122c2b70489) (w 0x171426b436d8c4e 0xdde15b861686df 0x110206ec0dd09ad 0xdc426b438381e6))) (q (q (w 0xa4e079829286e3 0x16121c3c0f308e5 0x3cc23a438981e6 0xe5e15b84e08717) (w 0x137a1ccc2b70cf5 0xadc2ef43ad856e 0xec60798678875f 0x13021d9c2b70d19)) (q (w 0xadc33f43b5856e 0xa4607982908773 0x6c2070c2b701c1 0x3cc12141b181e6) (w 0xb9617284d68487 0x135a1ddc2b70961 0x3cc16241918322 0x52615b8148858b)))) (q (q (q (w 0x6f206fc2b701bd 0x167426b41bd81e6 0x4ce09984d68793 0x135a1e9c0f30861) (w 0x3cc11a4195832a 0xa6e079829a846b 0x98a053c0f3014d 0x3cc05e426381e6)) (q (w 0x70607981c0817b 0x45a088c2b70221 0x3cc194411781e6 0xd3e1a784d68653) (w 0x135a0aec0f302b9 0x3cc1b94285850a 0x35e06b84d686e7 0xe3607982b70719))) (q (q (w 0xa0a111c0f30445 0x135a079c2b701e6 0x6842634145828a 0xcc413086608343) (w 0xade10a84ea8507 0x57a141c2f10505 0xd820afc58903ca 0x3721b2c36506ce)) (q (w 0x6421b3c25f01d6 0x93c1a1848f00b6 0x97c03882fd01ba 0x224038836706ea) (w 0x99417e81c9077a 0x6a40e5834480b7 0x1792044c0f904ae 0x7262ee8209031a))))))) (q (q (q (q (q (q (w 0xbf41a8843b03d5 0x136406e84b9034a 0x842b9828e834b 0x13440e482d1034a) (w 0x3e411d84d90112 0x372044c3570566 0x6b20d2c233074a 0x8542be41eb85fa)) (q (w 0x22407581a48413 0x7fa044c35701f2 0x2240d581a584ca 0xd241b0408986ae) (w 0xacc11d85810876 0xd5c04483b90342 0xad4197813884cb 0x16ec14f80a5077a))) (q (q (w 0xd5c15483bd04ca 0xa7e094864884cb 0x105c1ea85790086 0x6640b683b90342) (w 0x2241ab8265048a 0xc6c11d825c8087 0xef415480430886 0x131c044835704ca)) (q (w 0x12e404483570772 0xd5c1328245031a 0xd6407540438112 0x153c1d183b88113) (w 0x1bc0c6837681d7 0xe8c1d380dc84cb 0x3ae2e0854f01d6 0x98419080cd0229)))) (q (q (q (w 0x160426a843b0972 0x11340df81a10566 0x2241c082d10086 0x181a08ac2a906da) (w 0x66408a4343817e 0x160421d8360822b 0x10ec18343498476 0x11341a4811486cf)) (q (w 0xaa40df836d0342 0x4560cc80430566 0xd9c10f85e306b5 0x13642b983810476) (w 0xaa4037820f045e 0xe84021844d0566 0xe8c04581a1073e 0x22e08a8199048a))) (q (q (w 0x136425c82c10b69 0xaa4132804309a6 0x22c1d0823b077a 0x4540cc8245073e) (w 0x22c11783808117 0x4540cc82a900de 0x45608a86208117 0xdec02180f900b5)) (q (w 0xef40cc808b04be 0xdfa02dc1150552 0xaa41de808b849e 0x150c2514115832e) (w 0xcf42cf41978986 0x12ec1c34199819a 0xb062688495097a 0x81426881970332))))) (q (q (q (q (w 0x4840a6803d0072 0xe8c1ac825f0c76 0x6fc07581150742 0x10c035806f01f2) (w 0xa542b2403980b6 0x15e40ad81730996 0xcdc1f1840708aa 0x68401585af0232)) (q (w 0x128a01ec33d019a 0x3ae1b0822309de 0x134208ac3590971 0x44054820b007a) (w 0x10241f382a28023 0xcf4008816d0af2 0xaa408a80bf035a 0x68402d80430566))) (q (q (w 0xd6419f83a10072 0xd241c0401184be 0xacc0fc8139065e 0xe8c19f80390342) (w 0xaa415a80f90022 0x9b2008c0bf077a 0xf3422d844901f6 0xf6091812500d2)) (q (w 0x1ac0d980970655 0x12e407c8069817e 0x13340b983b080d7 0xf2054c699093e) (w 0xf4c07dc12904c2 0xc7c20b809b06c6 0xacc1908457088a 0x10ec05481a1089a)))) (q (q (q (w 0x10c02d803900d6 0x183208ac039098e 0xaa41de837b05a2 0x3ec3494119889a) (w 0x45424b811902da 0xc8422284570152 0xd8c03580cd0876 0x68402d82b30136)) (q (w 0x10c22680110072 0x26e12584ca80d7 0x972054c2a90685 0x6e207dc4150a52) (w 0x132c24b825d008e 0x3ee07d81a10c92 0x197c094804709d5 0x110c1ea85790136))) (q (q (w 0x8ec07c80fb04ba 0x994122816d0972 0x10c02d80a9077a 0xaa401c801100d6) (w 0xb3c2098648808f 0x2a4023831a8137 0x4415483bd00d6 0x1ae094809a808f)) (q (w 0x37204dc1ab01b9 0x53c00880f903d6 0x4407c809b008e 0x2a605f814f008e) (w 0x130c05285b900d5 0xaa41de80890b76 0x4401c81a10566 0x16c021824e80d7)))))) (q (q (q (q (q (w 0xe426380a900d6 0xdb40c6809a8073 0x4415480f90072 0xb440e44039808e) (w 0x3e400880470072 0xe40b6808a8073 0xaa4021805b0022 0xa9416b4039877a)) (q (w 0x42400381068087 0x134c20684b8800f 0x12b4156815c808f 0x9ba02dc4af094e) (w 0x160410f406b874a 0xa7c29580a68113 0x14fc027842e8117 0x3ee08784f88153))) (q (q (w 0x129a087c4ff099d 0x1c208ac4ad0152 0x1fa08cc3c5051a 0xb40df863f030a) (w 0x3261df80c880ff 0x46205ac0b50041 0x1960328119838e 0x4e602f84fb0c91)) (q (w 0x17a047c1a7011d 0xe840d2405f8a6a 0x9f4254414d874a 0x534061863e82e7) (w 0x536027805e8187 0x616179834b0609 0x9ec13381d10599 0x66610b8230832f)))) (q (q (q (w 0xf8a0d0c507014d 0xac188413b8276 0x44c18841a58226 0x18e0898062834f) (w 0x422030c11300c1 0x44c08541098226 0x41e08981068217 0xc12086c1130219)) (q (w 0x44c18341ab8226 0x6e6089830c835b 0xc7a0dfc1130639 0x44c19041c78226) (w 0x74608983228393 0xcc20f5c1130649 0x44c23c41f98226 0x82e0898336840b))) (q (q (w 0xeda10bc1130bf1 0x44c1aa421f8226 0x916089835c8447 0xdaa125c11306c1) (w 0x44c1c4424f8226 0x99e089864e84cb 0x76a13dc1130589 0x44c0de41db8226)) (q (w 0x8d60898234837b 0x98a146c1130535 0x44c05e42638226 0x70608981c0817b) (w 0x16b214dc1130651 0x44c0ae42a38226 0xa96089860082bb 0x862154c1130719))))) (q (q (q (q (w 0x44c07942198226 0x3ae08980ea81e7 0xa7a045c1130115 0x44c02d429f8226) (w 0x57e089815e80b7 0x1a141c1130505 0x44c1b240078226 0xb160898636856b)) (q (w 0x17a09cc1130271 0x44c0a6405f8226 0x44e0898184829b 0x182a0c2c02d0951) (w 0xab414142cf85fe 0xa3e176828e8507 0x81a16bc2f10c99 0x60406b42078742))) (q (q (w 0x65e175819681af 0x12aa142c05d0509 0x512176c669068a 0xf440fc41458222) (w 0x4220fcc2d705e2 0x42609482710576 0x38e042809d01c5 0x55a0bfc17f0375)) (q (w 0x82a0abc1550016 0x56a07ec38301fa 0xf8c0548407052e 0x14a42e4825a8153) (w 0xf9c28d4271882a 0x8fc15d8318852f 0x73415c80d3009a 0xf6c1ee83f5078e)))) (q (q (q (w 0x4c0f6801907b2 0xdc01a81d5000a 0xf8428d400581ca 0xb1c085800507be) (w 0xa5c23383fd0816 0x1610d801d0bda 0x9da009c3c500c9 0xbf406e83a103a6)) (q (w 0xd602784d28033 0x134c10a824104b1 0x134412a84db0056 0x19140f1803909b2) (w 0x26413b80ad0b02 0x640f183a5006f 0xb4c10440658952 0x136404c803909b6))) (q (q (w 0x9dc13982ff04f2 0xbd407c8065015a 0x1344185803680cb 0x6c0a6403780ca) (w 0x138c25440658ac2 0x138c00c4037806e 0x8ec1514019806e 0x224004803e806f)) (q (w 0xb4407b8373090e 0xac01b837d01e2 0xc2c268803103ca 0x12a40c4806d06b2) (w 0x1342004c3bd0222 0x18ac2b98645051e 0xdec165823b05a2 0x2b405582af08a6)))))))) (q (q (q (q (q (q (q (w 0xef4004826f04ee 0x13640c483590952 0x2600c84e30b02 0x14da018c2fd06dd) (w 0x196c020814f0012 0x2600c80310366 0x16ba018c2550395 0x8cc268823b0342)) (q (w 0x15401883a50616 0x12a432d80410012 0x16040d984d906b2 0xeba004c01909c6) (w 0xc613781cb055e 0x2d426885730b21 0x36401883a50616 0x6242c080090196))) (q (q (w 0x2600c84e30952 0x9bc13b80970aad 0x147403d80708063 0xc41cd82fd045e) (w 0x1604004801906b2 0x8cc02882508013 0x641af80090472 0x6c08d403784aa)) (q (w 0x8d410784d1007f 0x15cc16981c3051e 0x1142c082f509b2 0x2b40f18241032a) (w 0x9bc13b827900e6 0x138c25480190062 0x2426d803709a6 0xac10a82588033)))) (q (q (q (w 0xbfc17e84d109b2 0x12a412080190616 0x136c01b84d309c6 0x8414240098012) (w 0x25c03880c30786 0x6612b83a50742 0x12e4287804f0669 0x32c07782f70032)) (q (w 0x19c0ff84d109a6 0xe841d2825704aa 0x6600484d50126 0xeac2da832d09b1) (w 0xb9c17b82eb03fe 0x934164824a8063 0x134c11982e30476 0x2426a803102ba))) (q (q (w 0x12e400c81e3015e 0x1940ba8224806f 0x57417b82b30952 0x97c0c384db09a6) (w 0x24c25c8037067e 0xde00c800909aa 0x6c26881a90419 0x7ac1f381ab02e6)) (q (w 0xa840b1857a808b 0x17401880450182 0x78c05780370612 0x6600484d50032) (w 0x8541f0843900b1 0x6201bc4d904fa 0x10ea00cc0090876 0x47c0b940458012))))) (q (q (q (q (w 0x8e4106835f09a2 0x18400d80410afe 0x1460f583e70356 0x2426a82f104aa) (w 0xd0405680af008a 0xa4202cc01909b6 0xa341148227056a 0x134c03082610506)) (q (w 0x7ac0e883e700b2 0xbc404984db0682 0x11400484d50032 0x5a411485e880b3) (w 0x984020818f051a 0xd6415280610932 0x72425c83e708ae 0x134c226815d03d6))) (q (q (w 0x135400c82f10126 0x16405780450012 0x954088805080b3 0xbc405780ad00b2) (w 0x11400484d50032 0x94026800280a3 0x18411f83390052 0xf9c12582230356)) (q (w 0x134c22684d103d6 0x1440f1825504ae 0x2426a801905e2 0x95c0184009808a) (w 0x6d417b82f109a2 0x135417882ed030e 0x8cc12682e28033 0x27c052816a8063)))) (q (q (q (w 0x182022c3a90742 0x1cc083404d87ce 0x24c0e280b10242 0x10242bc815b02da) (w 0x41a028c0cd07fa 0xb4c16640598242 0x5dc02181cc80bb 0x10e09883ed0806)) (q (w 0x10c07380e905b9 0x96c04182110426 0x10e432c810d014e 0xf941f08553079e) (w 0x8c2021c0cd07c6 0xa32032c2490672 0x432005c00b001a 0x17ac275400d819a))) (q (q (w 0x20e162844280cf 0x5d410f40898332 0x41400f80888133 0x13c0028114803f) (w 0x964121815f044e 0x14a40cc408983ca 0x12b425e865907fa 0x13c0d340898112)) (q (w 0x2960818160813f 0x129c16080570009 0x12b404f84a680af 0x4240fe40a78256) (w 0x2ae28083cf0a8a 0x121a056c50704b5 0x2c030401f803e 0x794120822c8017)))))) (q (q (q (q (q (w 0x18e1f38062815f 0x1aa01dc0790075 0xbcc154406b8502 0xf1a058c25500f3) (w 0x154205ac23d03b2 0x7ac1f3819d04fa 0x11340828257072e 0x2c408240d384aa)) (q (w 0xbcc0d540d381a6 0x8aa06cc25709a2 0xf1c19c823d03ae 0x19cc10981d90006) (w 0x3640fa80250052 0xbcc0f5843304aa 0x2c412b84e309a2 0x34c0a2825709a2))) (q (q (w 0x95c15384d08007 0x34e0ce84a88163 0x10d42a280ab00cd 0xf9413e40678a8a) (w 0x2c4069802b00ce 0xe4c12a825709a2 0xcca001c5810006 0x19e13c82c7088e)) (q (w 0x2ba006c02b0019 0x2ae2a880fb0056 0x7c1d2813f01c1 0x4d406581f6815f) (w 0x2bc12b84d100e2 0x9ac09b40b1803e 0xea41d2839d0676 0x15ba069c01f0282)))) (q (q (q (w 0xe7410781f10a1a 0x6c08740d9803e 0x134415b82150162 0x74422a81eb07ce) (w 0x44412b8003075a 0x2c403c84d08163 0x95c001825509aa 0x34c13080d88163)) (q (w 0x74422a84d1041e 0x95c1d681c9088a 0x1c405880790222 0x95426a825709a2) (w 0x13541568003015e 0xc26a40af8006 0x28c0f085fa8163 0xc1d4839d0c06))) (q (q (w 0xb5c2f082bc8147 0x13441ce81e504c2 0x11140e8845504ae 0x18b403981110392) (w 0xe94037801f0282 0xeb405184d30752 0x2bc12a82570006 0x28e05882ad0162)) (q (w 0x15bc01d80090b25 0x83c10a84d90282 0x7c1d483a1073a 0xec21d80788077) (w 0x2ca01dc10504aa 0xec05f809703c2 0xee00180a30752 0xd4a03cc2ad09e1))))) (q (q (q (q (w 0xac25440a3855a 0x44412b84d10356 0x95c00183ad0076 0x129a001c0030876) (w 0x44a01dc2f302ba 0xee268803b0056 0x79418c80ab061d 0x10c2d740ab89a2)) (q (w 0x12b433984bd09da 0x64c021c6230156 0x6dc01981430b02 0x95c01684d105e6) (w 0xea400983850222 0x10a055c003003e 0x2ac038806b0772 0x6dc01983a1070a))) (q (q (w 0x44401684d105e6 0x1ec001801f0026 0xe62019c3a904ae 0xe441778143012e) (w 0xb400f807b0066 0x25c06f40338006 0xe841ce86090306 0x10e001802d0752)) (q (w 0xa22019c2550065 0x64c195853100fe 0xe74036806f0286 0x7c062802d0752) (w 0x158c0a582d880db 0xcac03886970142 0x31401683a9073a 0x24c0a6406f803e)))) (q (q (q (w 0x2dc28280a30be6 0x16f40f0816d01d6 0x1b40378149028e 0x134417983a5089a) (w 0x4c0198257005a 0x95400f80030752 0x6b4100850280db 0x16f40b684d9042a)) (q (w 0x188c1778149028e 0xbcc1d483a50026 0x95c001802109a2 0x1b4226801f0086) (w 0x27a001c2550066 0xb042614033842a 0xe8406b4043894e 0x242c3406d8006))) (q (q (w 0x1c431083c28013 0xc1d283a10012 0x136a004c19d00da 0xc26980bd0792) (w 0x2425c825709a2 0x9d2004c19d0876 0xc06e406d874a 0x2600483a50742)) (q (w 0x7c1d4839d0231 0x1ee001830880df 0xde203fc0030329 0x1fc0388097031a) (w 0xf0c03683a90742 0xc00483a50742 0xc0ca80088127 0x85402081a4813f))))))) (q (q (q (q (q (q (w 0x62c26c81910952 0x1344036809f00e2 0x95c004800300f6 0x112035c06b0126) (w 0x25c03d832b00aa 0x11603f83a900e2 0x95c1d2843b0509 0x11400440558006)) (q (w 0x1c403d8068808b 0x1a6004806b00fe 0x1ac03480c300a9 0x1ba02ac0030012) (w 0x7e00f839d050e 0x1ac02280c30785 0x8400183a50742 0x2402a801f04ae))) (q (q (w 0x1e2e380068007 0x7aa001c2550005 0x83c1114009809a 0xec010c5b3003f) (w 0xee27183bb089a 0x69a022c04f0535 0x16cc107820d0036 0x2a202ac0030616)) (q (w 0x12cc27e80cd0056 0x112034c1e5009e 0x1542688069042a 0x113427184b9009e) (w 0xef4155403b8076 0x374001803b04be 0xee01d82fd04be 0x199427e813b0179)))) (q (q (q (w 0x7ba022c04f0966 0x12e425484db0ae6 0x134c01d84e3098e 0x83c03980668077) (w 0x1562d9864b0c86 0x19e10785b3061d 0x552034c2690121 0x4a402a406b812a)) (q (w 0x97202ac2e90952 0x1642036c0650886 0xd5c018406f819a 0x1fe001803b00f7) (w 0x24e26c84e301e9 0x85404c806f0969 0x154268807f0126 0x131c27184d90972))) (q (q (w 0xb5408b83cc80ab 0x844125824900ca 0x49409182630426 0x86421c846f0082) (w 0xac0c381bf0416 0xdc426840658006 0x61c01883c280df 0x24e17e807f8006)) (q (w 0x136201dc03b00aa 0x16c001803b02ca 0x46a02ac03b0766 0xac11184d1041e) (w 0x4a408882190036 0xec1d984d90876 0x1ea02ac4b900aa 0xc0b2405b8006))))) (q (q (q (q (w 0x25e15684ae80f7 0x92a02ac05b00a9 0x92a02dc3f707e6 0x33c14f807502f6) (w 0x65c15f801700b6 0x11842228457042e 0x9140df81c9082e 0xa6428280f305a6)) (q (w 0xecc26184c5097e 0x10940f34017876a 0x8c0f483cd02ba 0xb0c15f816f02e2) (w 0xa7c03a81b90b4a 0x1ec25a80cd0252 0x105c1ff844508ae 0x140c07982610392))) (q (q (w 0xed41d984f309f2 0x8e01d8055002e 0x14e202dc0690795 0x45c31484af032e) (w 0x91c094812d025e 0x118423784450492 0x6fc0e481a30d2a 0x1042034c2d302ea)) (q (w 0x25c06683150442 0x1364169807b00d2 0xed41d9802302ea 0x5e01d8055002e) (w 0x54414e81dd0519 0xf34227845f04da 0x72422b816f02e2 0x21c04081f88047)))) (q (q (q (w 0x98434a81bd0046 0x9b40a980608047 0x5bc0b883cd08be 0x72422b81eb07ce) (w 0x5e00b84c680ab 0x8e201ac0350971 0x5c01a8061830e 0x1ba01ac0030082)) (q (w 0x152a034c01b0056 0xc1de825f0302 0x1bc28c800880df 0x70203ac0170076) (w 0xd403a40878242 0x266287807589b6 0x27e00b818100fd 0x167c26840a18132))) (q (q (w 0x1a141a280cb0252 0x1d405086830182 0xd600b80350132 0x146425980fd0d29) (w 0x6ec00a80e280eb 0x103c0b38159027a 0x5d41f183e1080e 0x21c34a4099809e)) (q (w 0x13c0b284ea810f 0xbac26a40a18006 0x6d404340a989b2 0x12e40ba80a10152) (w 0xd41b185330076 0xc9a043c0170302 0x12e407f817d009e 0xec28c81bf081e)))))) (q (q (q (q (q (w 0x21c01a83630a66 0x34204fc09f010f 0x21a00ac12d002a 0x104001801700c2) (w 0xe2c00a820a80c3 0x18403a80fd0706 0x5d42288695010a 0x27c28c84b9068e)) (q (w 0x5600b803b006a 0x1bc12f81a901b9 0x28c0194035802e 0x1bc01a84d10be6) (w 0xec00b80150972 0x9c2019c4db09b2 0x61c01840358082 0x140c00180170066))) (q (q (w 0x81a018c0150076 0x29413f801b041e 0xc540948411072a 0x1e42f9807b012e) (w 0x5400b803b0352 0xce25c803102ea 0x90403d808b012d 0xcc26880790be6)) (q (w 0xc40ba80150076 0xd409c40338972 0x4a426882150146 0x1ec04b8345062a) (w 0x5d400a803b00f2 0xcc0c384b90062 0x562638003002e 0x6c22485130239)))) (q (q (q (w 0x7ac1f381ab040a 0x152a00bc1c9088a 0xc600183030782 0x834101821d005d) (w 0x36a017c0030602 0xc2c106403385a2 0xc00d802b09a2 0x44417a81aa806b)) (q (w 0xbc2684035806a 0x24c01a81848077 0xd40d884d2806b 0x1344015802d0a2e) (w 0xa8401084b9030a 0x860c282b3006a 0x134401582fb0355 0xbc0108369030a))) (q (q (w 0x16f2010c02d0042 0x1cc0d780c50c26 0xf9409083cf001a 0x841c9827d0b22) (w 0x24c0c280cd09a2 0x174262400d8972 0xff408680cd0986 0x16fc00d806308ce)) (q (w 0x190c0398279086e 0x83c18583930c96 0xb400685b30952 0xc2c03f80030042) (w 0x188c056400d801a 0x9ec245403583b6 0x1760158689009e 0x4c245812b0111))))) (q (q (q (q (w 0x1a241c2804f042a 0xb40d780c5011e 0x340c2802b078a 0x1344010838f0726) (w 0x1640e240618972 0x1c4221819307fe 0x77c17080110462 0x192c0468073035e)) (q (w 0xf141c98643039e 0xb42d984a9041e 0x12a400680cd0006 0x46010802d00c2) (w 0x4c242812b0009 0x16fc00d8265092a 0x4426184bd035e 0x1842d9820f0952))) (q (q (w 0x340108393005a 0x4c02e81a4800b 0x324015800d006a 0xc00282fd035e) (w 0x11400981788023 0xadc10a863501f6 0x6140d780c90022 0x34010838f005a)) (q (w 0x1600184d1000a 0x4c24280a700ad 0x19c021802b035e 0x1426184bd094e) (w 0x841c9802d09a2 0x20c1184005801a 0x16cc10785bf0036 0x4c1c24005800a)))) (q (q (q (w 0x162c08004801b 0xb0c15f81e903cd 0x159c009848c8023 0x17dc212801104c2) (w 0x6bc0158027003a 0x334002802d0cd2 0x115c0d58049009e 0x1401686690392)) (q (w 0xab400284d48027 0x13402840138026 0x3140d783c50026 0x12a4002802d0cd2) (w 0x341294013805a 0x360d7802d00d2 0x13c00682b30355 0x36002843b0026))) (q (q (w 0x3421d82b30011 0x12e41a88185000a 0x2600182e4800b 0x172a006c0030b05) (w 0xc0e540138006 0x5bc04080068007 0x1a540de833302e2 0xd3406681c707fe)) (q (w 0x560028014800f 0x1a00ec005098d 0x1e0e8844b0046 0x98402a806b0079) (w 0x33422281c707aa 0x8609281c908ae 0x9f4268821d001d 0x71c2848005091a)))))))))) (q (q (w 0x12e41598007024e 0xd8c00a831306d2 0xd8c0038021003a 0x541b482b30626) (w 0x26a007c01d0972 0x5407c800f04be 0xccc0908316801f 0x14c038807305be)) (q (w 0x8e1408039018e 0x8c140801f0265 0xacc0e383ff001e 0x10ec00a83690972) (w 0x7c0150b02 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16980558011),(2,1581242),(3,20605508685779118517217197185741291575),(4,139100973097074),(5,10552087114194971541515),(6,139104731488439),(7,16980066359),(8,61483650561591430526908328545414955026),(9,16711876694),(10,2031802),(11,22472706495234723395545502178187847917799077117962),(12,126458535559287),(14,1523776),(16,168800327153902538893043450485677236887607),(23,16711868598),(24,16779255991),(25,9445854480256354951285),(27,16643711031),(29,16711598166),(31,14497275927),(35,19194921146),(37,213858971246598),(45,86440373065973253479399434),(47,4501275802401184628758),(50,298108125084927346226880592807244841050167),(54,1945779363019464791),(72,19193618454),(76,5821361078134294522499885684932631),(81,1035927977303138327),(90,104575514900935784488124422),(106,16510681190),(118,1499259),(126,302093036955865363269202403354),(134,11437512780695877238806),(136,1007731),(158,1441220604597854264),(170,11585104750433446281258),(171,11585104750433446281227),(174,64878568759355),(191,309521884457190292913442390058),(195,16846119026),(205,563013181447307323),(207,37783285789990254262239274),(212,16577650802),(213,67078129041430),(223,227057339383918),(227,237502699847790),(245,235303676592238),(249,37783174906860530037088278),(253,126456723005504),(273,67078129041496),(283,16779018459),(293,67078129041500),(295,6174228502),(307,3088406),(318,19193847863),(329,940939006552386073971858432026),(336,1785979),(345,974903),(356,16912957563),(358,13872496543863466164312),(359,16711999654),(365,14020088513050675347516),(368,1135045109437907059),(388,12550856818),(423,140751918293106),(477,136351656632435),(485,213308745809960),(486,224853617901608),(490,3547451),(496,3383583),(499,3514655),(503,3186983),(514,3383611),(529,3187027),(537,3514715),(541,1884271),(552,4612217503660919709744),(554,3416435),(625,1892535),(641,138553901154415),(642,126456320352314),(644,3547423),(676,2547999),(681,3416445),(686,3416411),(701,16779010202),(704,2040039),(711,562985691509047322),(717,16510541974),(729,15503917271),(735,15503909014),(801,15571149015),(842,4501537039218662408248)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2577864,get4 s2577864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2577864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x2e0e385090015 0x6fc207813d000d 0x7e01084f2800f 0x67c0ab809d00b5) (w 0x49400f817508a2 0x142426380070246 0x33418981c707aa 0x3c16480050972)) (q (w 0xea003c0150566 0x140c07c81f30146 0x141400281fb001e 0xcc268401f802a) (w 0xf9c237827d05b6 0xa540aa8409080a 0x42010c0cd0516 0x115421c819b00da))) (q (q (w 0xf8c1f085090002 0xfbc211809100ee 0x5fa000c3cb079a 0x460ba80950172) (w 0x606681010001 0x8e013804b0b1d 0x8c08685490121 0x8400883cb0002)) (q (w 0x3340ba82ad091a 0x49409381230242 0x141400a83c1003e 0x14003850303f6) (w 0x6159800f0592 0x1342003c00f09b5 0x13c01784d300ca 0x1c0ba813d01fa)))) (q (q (q (w 0x6fc207800101f2 0xc4c00782c90566 0x10ec25c801d002a 0x42c080148003) (w 0x572003c4a90003 0x1354269843b05e2 0x54181800d0972 0x5c009400d800e)) (q (w 0x2c05d8121041e 0x114434a82610446 0x135400c843b02ea 0x1426384b909b6) (w 0xc0c18981b501da 0x54018800d05c2 0xa4c02f400b800e 0x13c120855d0aa6))) (q (q (w 0x134c1f1809902ea 0x11c25c84c709b6 0x240768001000a 0xc40c38007036a) (w 0x6003800b002a 0x403e82cf0029 0x161af8001800e 0x2003c3090001)) (q (w 0xc0004009869e 0xe16980088003 0xbe4003c0070951 0x6a42cd400b85e2) (w 0x93c00d802b09a2 0x8dc25480410476 0xa8408880ed0af6 0x8ec125400d867e))))) (q (q (q (w 0x1a002c005046e 0xfa003c2fb05e6 0x3411181ab041e 0x99c00182cc801f) (w 0xac400d84d909b6 0x1604000820f04f2 0xc2c2d986430b7e 0x22000c00f0876)) (q (w 0xa0415884e30776 0xb9c00580d509aa 0x7d405a40018002 0x84c2698029004a) (w 0x1412581ab0866 0x134400381eb0446 0x12a2001c00d0002 0x10ec2718581006e))) (w 0x84d10006 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h15 h23 h40 h67 h69 h72 h73 h79 h97 h99 h100 h102 h104 h112 h113 h117
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u103 := (R (R u104 (R (R (R Z2059 u72 72) u100 100) u102 102) 104) u112 112)
  have u120 := (R (R u104 (R (R (R Z2063 u72 72) u100 100) u102 102) 104) u112 112)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R u97 (R Z3905 u72 72) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u87 := (R u97 (R Z4021 u23 23) 97)
  have u48 := (R (R u97 Z4086 97) u112 112)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u53 := (R (R u97 Z4094 97) u117 117)
  have u16 := (R u48 (R u15 (R u8 Z786 8) 15) 48)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u119 := (R u127 (R u120 (R u103 Z2840 103) 120) 127)
  have good : Claims4 f s2577864 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z2203,Z3582,(R u1 Z9 1)⟩,⟨(R u18 Z971 18),(R u120 Z2678 120),Z3885,(R u18 Z971 18)⟩,⟨Z1349,(R u127 Z3050 127),Z1349,Z1349⟩,⟨Z1527,Z3228,Z1527,Z1527⟩⟩,⟨⟨Z522,(R (R (R Z2271 u100 100) u106 106) u112 112),Z3641,Z522⟩,⟨(R u82 Z1107 82),Z2753,Z3958,(R u82 Z1107 82)⟩,⟨Z1394,Z3094,Z1394,Z1394⟩,⟨(R u63 Z1560 63),(R u127 Z3255 127),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩,⟨⟨Z618,(R u48 Z2332 48),Z3763,Z618⟩,⟨(R u87 Z1213 87),Z2935,Z4062,(R u87 Z1213 87)⟩,⟨Z1430,(R u63 Z3125 63),Z1430,Z1430⟩,⟨Z1644,(R u127 (R u120 Z3295 120) 127),Z1644,Z1644⟩⟩,⟨⟨(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47),(R u53 Z2499 53),Z3858,(R (R (R u15 (R Z748 u7 7) 15) u16 16) u47 47)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z3015 u106 106) u114 114),Z4121,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1481,(R Z3175 u117 117),Z1481,Z1481⟩,⟨(R u104 (R u103 Z1993 103) 104),Z3460,(R u104 (R u103 Z1993 103) 104),(R u104 (R u103 Z1993 103) 104)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R Z2220 u99 99) u105 105),Z3595,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u82 Z997 82),(R (R Z2697 u100 100) u114 114),Z3929,(R u82 Z997 82)⟩,⟨Z1364,(R u127 Z3057 127),Z1364,Z1364⟩,⟨Z1533,(R u63 Z3234 63),Z1533,Z1533⟩⟩,⟨⟨(R u15 Z530 15),Z2294,Z3719,(R u15 Z530 15)⟩,⟨Z1126,(R u120 Z2794 120),(R u97 Z4037 97),Z1126⟩,⟨Z1401,Z3101,Z1401,Z1401⟩,⟨(R u63 (R u15 Z1572 15) 63),(R u127 Z3262 127),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩⟩,⟨⟨(R u15 Z630 15),(R u48 Z2343 48),Z3800,(R u15 Z630 15)⟩,⟨(R u120 Z1226 120),(R Z2960 u113 113),Z4068,(R u120 Z1226 120)⟩,⟨Z1438,(R u63 (R u53 Z3135 53) 63),Z1438,Z1438⟩,⟨Z1656,Z3318,Z1656,Z1656⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2616,Z3864,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1303 18),(R u63 Z3019 63),Z4130,(R u18 Z1303 18)⟩,⟨Z1496,Z3198,Z1496,Z1496⟩,⟨(R u34 Z2125 34),Z3467,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102),(R u48 Z2224 48),Z3615,(R (R (R (R Z295 u66 66) u69 69) u72 72) u102 102)⟩,⟨(R u82 Z1011 82),(R u53 Z2706 53),Z3939,(R u82 Z1011 82)⟩,⟨Z1370,Z3068,Z1370,Z1370⟩,⟨Z1538,(R u63 Z3240 63),Z1538,Z1538⟩⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R Z2302 u47 47),Z3737,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R (R u87 Z1177 87) u119 119),(R u120 (R u104 Z2902 104) 120),Z4047,(R (R u87 Z1177 87) u119 119)⟩,⟨Z1420,Z3112,Z1420,Z1420⟩,⟨(R u127 Z1592 127),(R u63 (R u48 Z3267 48) 63),(R u127 Z1592 127),(R u127 Z1592 127)⟩⟩,⟨⟨Z654,(R (R (R Z2381 u102 102) u106 106) u112 112),Z3823,Z654⟩,⟨(R Z1259 u17 17),Z2965,(R u97 Z4082 97),(R Z1259 u17 17)⟩,⟨Z1452,(R u63 (R u53 Z3139 53) 63),Z1452,Z1452⟩,⟨(R u34 Z1801 34),Z3335,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2642 u113 113) u119 119),Z3874,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1325 82),(R u63 Z3029 63),Z4156,(R u82 Z1325 82)⟩,⟨Z1502,Z3212,Z1502,Z1502⟩,⟨Z2172,Z3496,Z2172,Z2172⟩⟩⟩,⟨⟨⟨(R Z484 u2 2),Z2233,Z3620,(R Z484 u2 2)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u117 117),(R u53 Z2719 53),(R u97 Z3948 97),(R (R (R Z1074 u69 69) u81 81) u117 117)⟩,⟨Z1389,Z3081,Z1389,Z1389⟩,⟨Z1546,(R u127 Z3248 127),Z1546,Z1546⟩⟩,⟨⟨Z597,(R (R Z2328 u101 101) u105 105),Z3758,Z597⟩,⟨(R u8 Z1196 8),Z2919,(R u97 Z4052 97),(R u8 Z1196 8)⟩,⟨Z1425,Z3120,Z1425,Z1425⟩,⟨(R Z1629 u16 16),(R u63 (R u48 Z3274 48) 63),(R Z1629 u16 16),(R Z1629 u16 16)⟩⟩,⟨⟨Z701,(R u48 (R (R (R Z2457 u16 16) u40 40) u47 47) 48),Z3840,Z701⟩,⟨Z1268,(R Z2991 u50 50),(R u97 Z4100 97),Z1268⟩,⟨Z1471,(R u127 Z3154 127),Z1471,Z1471⟩,⟨(R u53 Z1872 53),Z3412,(R u53 Z1872 53),(R u53 Z1872 53)⟩⟩,⟨⟨(R u87 Z948 87),Z2647,Z3881,(R u87 Z948 87)⟩,⟨Z1341,(R u63 Z3036 63),Z4167,Z1341⟩,⟨Z1510,Z3224,Z1510,Z1510⟩,⟨Z2186,Z3572,Z2186,Z2186⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2217 u99 99) u105 105),Z3585,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u18 Z972 18),(R u120 Z2680 120),Z3886,(R u18 Z972 18)⟩,⟨Z1351,(R u127 Z3051 127),Z1351,Z1351⟩,⟨Z1528,Z3229,Z1528,Z1528⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z2275 u100 100) u106 106) u112 112),Z3697,(R u15 Z524 15)⟩,⟨(R u82 Z1109 82),(R u53 Z2762 53),Z3959,(R u82 Z1109 82)⟩,⟨Z1395,Z3095,Z1395,Z1395⟩,⟨(R u63 (R u15 Z1563 15) 63),(R u127 Z3256 127),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R u48 Z2333 48),Z3764,(R u15 Z621 15)⟩,⟨(R u120 (R u87 Z1215 87) 120),Z2938,Z4063,(R u120 (R u87 Z1215 87) 120)⟩,⟨Z1432,(R u63 (R u53 Z3126 53) 63),Z1432,Z1432⟩,⟨Z1646,(R u127 Z3297 127),Z1646,Z1646⟩⟩,⟨⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47),Z2594,Z3860,(R (R (R u15 (R Z749 u7 7) 15) u16 16) u47 47)⟩,⟨(R u18 Z1290 18),(R (R Z3016 u106 106) u114 114),Z4122,(R u18 Z1290 18)⟩,⟨Z1490,Z3177,Z1490,Z1490⟩,⟨(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u119 119),Z3462,(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u119 119),(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z2221 u99 99),Z3596,(R u1 Z211 1)⟩,⟨(R u82 Z998 82),(R u53 Z2701 53),Z3930,(R u82 Z998 82)⟩,⟨Z1366,(R u127 Z3061 127),Z1366,Z1366⟩,⟨Z1534,(R u63 Z3236 63),Z1534,Z1534⟩⟩,⟨⟨(R u15 Z531 15),(R Z2297 u47 47),Z3722,(R u15 Z531 15)⟩,⟨(R u87 Z1156 87),(R (R (R Z2804 u102 102) u114 114) u117 117),Z4039,(R u87 Z1156 87)⟩,⟨Z1404,Z3106,Z1404,Z1404⟩,⟨(R u127 Z1583 127),(R u127 (R Z3263 u119 119) 127),(R u127 Z1583 127),(R u127 Z1583 127)⟩⟩,⟨⟨(R u15 Z632 15),(R u48 Z2345 48),Z3803,(R u15 Z632 15)⟩,⟨Z1235,(R Z2961 u105 105),Z4069,Z1235⟩,⟨Z1439,(R u63 Z3136 63),Z1439,Z1439⟩,⟨Z1657,Z3327,Z1657,Z1657⟩⟩,⟨⟨(R u82 Z906 82),Z2619,Z3866,(R u82 Z906 82)⟩,⟨(R u82 Z1316 82),(R u63 Z3023 63),Z4131,(R u82 Z1316 82)⟩,⟨Z1497,Z3199,Z1497,Z1497⟩,⟨(R u34 Z2128 34),Z3488,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩⟩,⟨⟨⟨(R u1 Z414 1),(R u48 Z2228 48),Z3616,(R u1 Z414 1)⟩,⟨Z1023,(R u53 Z2710 53),Z3944,Z1023⟩,⟨Z1375,Z3071,Z1375,Z1375⟩,⟨Z1539,(R u63 Z3241 63),Z1539,Z1539⟩⟩,⟨⟨Z565,(R (R Z2323 u101 101) u105 105),Z3739,Z565⟩,⟨(R (R u87 Z1179 87) u119 119),(R u120 (R u104 Z2904 104) 120),Z4048,(R (R u87 Z1179 87) u119 119)⟩,⟨Z1421,Z3117,Z1421,Z1421⟩,⟨(R u127 (R u87 Z1594 87) 127),(R u63 Z3268 63),(R u127 (R u87 Z1594 87) 127),(R u127 (R u87 Z1594 87) 127)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u127 Z2420 127),Z3830,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R Z1260 u17 17),Z2966,(R u97 Z4084 97),(R Z1260 u17 17)⟩,⟨Z1453,(R u63 Z3140 63),Z1453,Z1453⟩,⟨(R u34 Z1802 34),Z3337,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨Z917,(R (R (R Z2643 u99 99) u113 113) u119 119),Z3875,Z917⟩,⟨(R u82 Z1329 82),(R u63 Z3030 63),Z4157,(R u82 Z1329 82)⟩,⟨Z1503,Z3221,Z1503,Z1503⟩,⟨Z2173,Z3498,Z2173,Z2173⟩⟩⟩,⟨⟨⟨Z512,(R u48 Z2242 48),Z3632,Z512⟩,⟨Z1076,(R u53 Z2721 53),Z3950,Z1076⟩,⟨Z1390,Z3087,Z1390,Z1390⟩,⟨Z1551,(R u127 Z3249 127),Z1551,Z1551⟩⟩,⟨⟨Z598,Z2329,Z3759,Z598⟩,⟨(R u8 Z1199 8),Z2922,Z4054,(R u8 Z1199 8)⟩,⟨Z1426,Z3122,Z1426,Z1426⟩,⟨(R Z1630 u16 16),(R u127 Z3291 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩⟩,⟨⟨Z706,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3847,Z706⟩,⟨Z1274,Z2992,(R u97 Z4102 97),Z1274⟩,⟨Z1473,(R u127 Z3162 127),Z1473,Z1473⟩,⟨(R u34 Z1910 34),Z3417,(R u34 Z1910 34),(R u34 Z1910 34)⟩⟩,⟨⟨(R u87 Z950 87),Z2655,Z3882,(R u87 Z950 87)⟩,⟨Z1343,(R u63 Z3037 63),Z1343,Z1343⟩,⟨Z1513,Z3225,Z1513,Z1513⟩,⟨(R Z2191 u47 47),Z3575,(R Z2191 u47 47),(R Z2191 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z2218 u99 99) u105 105),Z3589,(R u1 Z91 1)⟩,⟨(R u18 Z981 18),Z2682,Z3924,(R u18 Z981 18)⟩,⟨Z1357,(R u127 Z3055 127),Z1357,Z1357⟩,⟨Z1529,(R u63 Z3232 63),Z1529,Z1529⟩⟩,⟨⟨(R u15 Z525 15),Z2276,Z3706,(R u15 Z525 15)⟩,⟨(R u82 Z1113 82),Z2773,Z3960,(R u82 Z1113 82)⟩,⟨Z1399,Z3096,Z1399,Z1399⟩,⟨(R u63 Z1566 63),(R u127 Z3258 127),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u15 Z622 15),Z2339,Z3787,(R u15 Z622 15)⟩,⟨(R u120 (R u87 Z1217 87) 120),Z2942,Z4064,(R u120 (R u87 Z1217 87) 120)⟩,⟨Z1433,(R u63 Z3127 63),Z1433,Z1433⟩,⟨Z1654,(R u127 (R u120 Z3299 120) 127),Z1654,Z1654⟩⟩,⟨⟨Z815,Z2604,Z3861,Z815⟩,⟨(R u18 Z1297 18),(R (R Z3017 u106 106) u114 114),Z4123,(R u18 Z1297 18)⟩,⟨Z1494,Z3182,Z1494,Z1494⟩,⟨Z2076,Z3463,Z2076,Z2076⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z2222 u99 99) u105 105),Z3613,(R u1 Z212 1)⟩,⟨(R u82 Z1000 82),(R u53 Z2703 53),Z3934,(R u82 Z1000 82)⟩,⟨Z1367,(R u127 Z3062 127),Z1367,Z1367⟩,⟨Z1535,(R u63 Z3237 63),Z1535,Z1535⟩⟩,⟨⟨Z548,(R Z2299 u47 47),Z3733,Z548⟩,⟨(R u87 Z1167 87),(R u63 (R u53 Z2817 53) 63),Z4040,(R u87 Z1167 87)⟩,⟨Z1407,Z3109,Z1407,Z1407⟩,⟨(R u127 Z1586 127),Z3264,(R u127 Z1586 127),(R u127 Z1586 127)⟩⟩,⟨⟨(R u15 Z633 15),Z2365,Z3806,(R u15 Z633 15)⟩,⟨Z1248,(R (R Z2963 u105 105) u113 113),Z4073,Z1248⟩,⟨Z1444,(R u63 Z3137 63),Z1444,Z1444⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3328,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u82 Z907 82),Z2620,Z3868,(R u82 Z907 82)⟩,⟨(R u82 Z1319 82),(R u63 Z3024 63),Z4132,(R u82 Z1319 82)⟩,⟨Z1500,Z3200,Z1500,Z1500⟩,⟨(R u34 Z2137 34),Z3489,(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩⟩,⟨⟨⟨(R u1 Z420 1),(R u48 Z2229 48),Z3618,(R u1 Z420 1)⟩,⟨(R u53 Z1032 53),(R u53 Z2713 53),Z3945,(R u53 Z1032 53)⟩,⟨Z1381,Z3074,Z1381,Z1381⟩,⟨Z1540,(R u63 Z3243 63),Z1540,Z1540⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z2324 u101 101) u105 105),Z3741,(R Z588 u16 16)⟩,⟨(R (R u87 Z1180 87) u119 119),(R u120 (R Z2907 u119 119) 120),Z4049,(R (R u87 Z1180 87) u119 119)⟩,⟨Z1423,Z3118,Z1423,Z1423⟩,⟨(R u127 (R u87 Z1597 87) 127),(R u63 (R u48 Z3270 48) 63),(R u127 (R u87 Z1597 87) 127),(R u127 (R u87 Z1597 87) 127)⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u127 (R u103 Z2422 103) 127),Z3835,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨Z1262,(R Z2989 u50 50),(R u97 Z4092 97),Z1262⟩,⟨Z1469,(R u127 Z3151 127),Z1469,Z1469⟩,⟨(R u34 Z1815 34),Z3339,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z926,(R (R Z2645 u99 99) u119 119),Z3878,Z926⟩,⟨(R u82 Z1332 82),(R u63 Z3031 63),Z4165,(R u82 Z1332 82)⟩,⟨Z1504,Z3222,Z1504,Z1504⟩,⟨Z2174,Z3553,Z2174,Z2174⟩⟩⟩,⟨⟨⟨(R u15 Z518 15),Z2259,Z3637,(R u15 Z518 15)⟩,⟨(R u18 Z1077 18),(R u53 Z2722 53),Z3951,(R u18 Z1077 18)⟩,⟨Z1392,Z3092,Z1392,Z1392⟩,⟨Z1553,(R u127 Z3251 127),Z1553,Z1553⟩⟩,⟨⟨Z610,(R u48 Z2330 48),Z3760,Z610⟩,⟨(R u87 Z1210 87),Z2933,Z4055,(R u87 Z1210 87)⟩,⟨Z1427,Z3123,Z1427,Z1427⟩,⟨(R Z1631 u16 16),(R u127 (R u120 Z3292 120) 127),(R Z1631 u16 16),(R Z1631 u16 16)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47),(R u48 (R (R (R Z2459 u16 16) u40 40) u47 47) 48),Z3848,(R (R (R u15 (R Z746 u7 7) 15) u16 16) u47 47)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2998,Z4114,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1478,(R u127 Z3163 127),Z1478,Z1478⟩,⟨(R u34 Z1911 34),Z3418,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨(R u87 Z961 87),Z2656,Z3883,(R u87 Z961 87)⟩,⟨Z1344,(R u127 Z3045 127),Z1344,Z1344⟩,⟨Z1515,Z3226,Z1515,Z1515⟩,⟨(R Z2193 u47 47),Z3578,(R Z2193 u47 47),(R Z2193 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z2219 u105 105),Z3591,(R u1 Z102 1)⟩,⟨(R u18 Z983 18),(R u120 Z2691 120),(R u97 Z3927 97),(R u18 Z983 18)⟩,⟨Z1363,(R u127 Z3056 127),Z1363,Z1363⟩,⟨Z1530,(R u63 Z3233 63),Z1530,Z1530⟩⟩,⟨⟨(R u15 Z529 15),Z2285,Z3716,(R u15 Z529 15)⟩,⟨(R u82 Z1120 82),(R (R Z2779 u50 50) u56 56),Z4034,(R u82 Z1120 82)⟩,⟨Z1400,Z3097,Z1400,Z1400⟩,⟨(R u63 (R u15 Z1569 15) 63),(R u127 Z3259 127),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨Z628,(R u48 Z2341 48),Z3789,Z628⟩,⟨(R u120 Z1223 120),(R (R Z2959 u105 105) u113 113),(R u97 Z4066 97),(R u120 Z1223 120)⟩,⟨Z1437,(R u63 Z3128 63),Z1437,Z1437⟩,⟨Z1655,Z3317,Z1655,Z1655⟩⟩,⟨⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z2615,Z3863,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨(R u18 Z1299 18),Z3018,Z4127,(R u18 Z1299 18)⟩,⟨Z1495,Z3194,Z1495,Z1495⟩,⟨(R Z2086 u33 33),Z3465,(R Z2086 u33 33),(R Z2086 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z2223,Z3614,(R u1 Z213 1)⟩,⟨(R u82 Z1007 82),(R u53 Z2704 53),Z3938,(R u82 Z1007 82)⟩,⟨Z1369,(R u127 Z3063 127),Z1369,Z1369⟩,⟨Z1536,(R u63 Z3238 63),Z1536,Z1536⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R Z2300 u47 47),Z3735,(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u87 Z1169 87),(R u120 (R u104 Z2897 104) 120),Z4044,(R u87 Z1169 87)⟩,⟨Z1412,Z3111,Z1412,Z1412⟩,⟨(R u127 (R u87 Z1588 87) 127),(R u63 Z3265 63),(R u127 (R u87 Z1588 87) 127),(R u127 (R u87 Z1588 87) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z2377 u102 102) u106 106) u112 112),Z3817,(R u15 Z634 15)⟩,⟨(R Z1256 u17 17),(R (R Z2964 u105 105) u113 113),Z4077,(R Z1256 u17 17)⟩,⟨Z1447,(R u63 (R u53 Z3138 53) 63),Z1447,Z1447⟩,⟨Z1754,Z3333,Z1754,Z1754⟩⟩,⟨⟨(R u82 Z910 82),(R (R (R Z2641 u99 99) u113 113) u119 119),Z3873,(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),(R u63 Z3025 63),Z4155,(R u82 Z1323 82)⟩,⟨Z1501,Z3201,Z1501,Z1501⟩,⟨Z2170,Z3493,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R u48 Z2230 48),Z3619,(R u1 Z426 1)⟩,⟨(R u87 Z1051 87),(R u53 Z2716 53),Z3946,(R u87 Z1051 87)⟩,⟨Z1388,Z3075,Z1388,Z1388⟩,⟨Z1541,(R u63 (R Z3247 u47 47) 63),Z1541,Z1541⟩⟩,⟨⟨(R Z590 u16 16),(R Z2325 u105 105),Z3756,(R Z590 u16 16)⟩,⟨(R (R u87 Z1181 87) u119 119),Z2912,Z4050,(R (R u87 Z1181 87) u119 119)⟩,⟨Z1424,Z3119,Z1424,Z1424⟩,⟨Z1606,(R u63 Z3271 63),Z1606,Z1606⟩⟩,⟨⟨Z671,(R u127 (R u103 Z2425 103) 127),Z3837,Z671⟩,⟨Z1265,(R Z2990 u50 50),(R u97 Z4098 97),Z1265⟩,⟨Z1470,(R u127 Z3153 127),Z1470,Z1470⟩,⟨(R u53 Z1860 53),Z3341,(R u53 Z1860 53),(R u53 Z1860 53)⟩⟩,⟨⟨(R (R Z940 u17 17) u23 23),(R (R (R Z2646 u99 99) u113 113) u119 119),Z3880,(R (R Z940 u17 17) u23 23)⟩,⟨(R u82 Z1334 82),(R u63 Z3035 63),Z4166,(R u82 Z1334 82)⟩,⟨Z1509,Z3223,Z1509,Z1509⟩,⟨Z2180,Z3560,Z2180,Z2180⟩⟩⟩,⟨⟨⟨(R u15 Z519 15),(R (R (R Z2270 u100 100) u106 106) u112 112),Z3639,(R u15 Z519 15)⟩,⟨(R u82 Z1103 82),(R u53 Z2726 53),Z3955,(R u82 Z1103 82)⟩,⟨Z1393,Z3093,Z1393,Z1393⟩,⟨(R u63 Z1557 63),(R u127 Z3253 127),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨Z615,(R u48 Z2331 48),Z3762,Z615⟩,⟨(R u120 (R u87 Z1212 87) 120),Z2934,Z4059,(R u120 (R u87 Z1212 87) 120)⟩,⟨Z1428,Z3124,Z1428,Z1428⟩,⟨Z1643,(R u127 Z3294 127),Z1643,Z1643⟩⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R u48 (R (R (R Z2460 u16 16) u40 40) u47 47) 48),Z3849,(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨(R (R Z1285 u73 73) u81 81),Z3004,Z4118,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1480,(R u127 Z3166 127),Z1480,Z1480⟩,⟨(R u34 Z1922 34),Z3432,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨(R (R Z967 u67 67) u81 81),(R (R Z2673 u50 50) u56 56),Z3884,(R (R Z967 u67 67) u81 81)⟩,⟨Z1345,(R u127 Z3049 127),Z1345,Z1345⟩,⟨Z1516,Z3227,Z1516,Z1516⟩,⟨(R Z2195 u47 47),Z3579,(R Z2195 u47 47),(R Z2195 u47 47)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
