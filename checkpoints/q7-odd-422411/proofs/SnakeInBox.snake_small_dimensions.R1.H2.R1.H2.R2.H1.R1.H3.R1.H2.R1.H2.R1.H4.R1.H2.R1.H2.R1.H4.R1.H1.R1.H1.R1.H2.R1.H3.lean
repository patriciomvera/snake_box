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
private def s2577451 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 68725987057755) (lf 3342691) (lf 141838208024582)) (node (lf 12081004712) (lf 131957302050988) (lf 138548666662936) (lf 12081004712)) (node (lf 133603213631667) (lf 2023667) (lf 136355548954736) (lf 133603213631667)) (node (lf 516155) (lf 17249050865) (lf 516155) (lf 516155))) (node (node (lf 1812127763) (lf 12987084341976316444752) (lf 3375473) (lf 1812127763)) (node (lf 7181131819) (lf 1974385) (lf 123157516910646) (lf 7181131819)) (node (lf 93696104730989123407757334) (lf 9445854497302006923448) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047028807) (lf 3547567) (lf 7047028807) (lf 7047028807))) (node (node (lf 12550643867) (lf 1908841) (lf 3375485) (lf 12550643867)) (node (lf 12684992653) (lf 64329148555315) (lf 119859653066816) (lf 12684992653)) (node (lf 11584834534455804051482) (lf 139105067245789) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 62128917192721) (lf 3408183) (lf 62128917192721) (lf 62128917192721))) (node (node (lf 10805813393) (lf 59930564976683) (lf 119856431841296) (lf 10805813393)) (node (lf 7583703057) (lf 139104933028083) (lf 126458467762266) (lf 7583703057)) (node (lf 68723570860061) (lf 2056439) (lf 68723570860061) (lf 68723570860061)) (node (lf 1777753) (lf 3547567) (lf 1777753) (lf 1777753)))) (node (node (node (lf 11275534473) (lf 53332555702301) (lf 3539303) (lf 11275534473)) (node (lf 6912663591) (lf 7584211051) (lf 1277980) (lf 6912663591)) (node (lf 7852171315) (lf 2023607) (lf 7852171315) (lf 7852171315)) (node (lf 96718788228421268288241712) (lf 17249018081) (lf 96718788228421268288241712) (lf 96718788228421268288241712))) (node (node (lf 1237015) (lf 1153045214430625952) (lf 3391859) (lf 1237015)) (node (lf 15704883371) (lf 111225898279995991999184944) (lf 136351656640566) (lf 15704883371)) (node (lf 35737953558569) (lf 16980598971) (lf 35737953558569) (lf 35737953558569)) (node (lf 5436448843) (lf 3178789) (lf 5436448843) (lf 5436448843))) (node (node (lf 10478164998020038606860) (lf 66528037642281) (lf 3383707) (lf 10478164998020038606860)) (node (lf 7449485355) (lf 13651122103080490516530) (lf 131954281152576) (lf 7449485355)) (node (lf 1126003273486450842) (lf 9445872513899808129212) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 132506252353681) (lf 3359035) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 12953329817) (lf 13355938164155175485482) (lf 136349106503696) (lf 12953329817)) (node (lf 132504104607917) (lf 138554908754100) (lf 126458870415456) (lf 132504104607917)) (node (lf 106115557187757) (lf 2105473) (lf 106115557187757) (lf 106115557187757)) (node (lf 66526963769369) (lf 3293509) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 2885902347) (lf 139103053766813) (lf 3391851) (lf 2885902347)) (node (lf 15637749927) (lf 909419) (lf 128653330300956) (lf 15637749927)) (node (lf 12685058227) (lf 136905775456441) (lf 12685058227) (lf 12685058227)) (node (lf 106115557105825) (lf 17248821441) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 1253401) (lf 194621209362531) (lf 3342709) (lf 1253401)) (node (lf 7315234859) (lf 132507057856721) (lf 119859250413626) (lf 7315234859)) (node (lf 106115288703129) (lf 16846250203) (lf 106115288703129) (lf 106115288703129)) (node (lf 7315496973) (lf 3326245) (lf 7315496973) (lf 7315496973))) (node (node (lf 10805797007) (lf 132506789404841) (lf 3506559) (lf 10805797007)) (node (lf 11142328850567259275278) (lf 135256306770098) (lf 1835104) (lf 11142328850567259275278)) (node (lf 35738222026805) (lf 1056863) (lf 35738222026805) (lf 35738222026805)) (node (lf 1522266157712302098) (lf 3506491) (lf 1522266157712302098) (lf 1522266157712302098))) (node (node (lf 15101075617) (lf 137454927306922) (lf 105563317338136) (lf 15101075617)) (node (lf 132504104607889) (lf 8121147447) (lf 138553498501216) (lf 132504104607889)) (node (lf 139101174472885) (lf 8658067521) (lf 139101174472885) (lf 139101174472885)) (node (lf 136904298930329) (lf 3490139) (lf 136904298930329) (lf 136904298930329)))) (node (node (node (lf 1187983) (lf 6510338139) (lf 3244397) (lf 1187983)) (node (lf 1400875) (lf 1974511) (lf 102266795671606) (lf 1400875)) (node (lf 1499191) (lf 136904835801273) (lf 1499191) (lf 1499191)) (node (lf 1153027620096835744) (lf 3350935) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 50031738724379) (lf 108203214782563847118798886) (lf 3449251) (lf 50031738724379)) (node (lf 12684992683) (lf 9445818464107210014896) (lf 131953878499386) (lf 12684992683)) (node (lf 136902151184537) (lf 14020102025498824900700) (lf 136902151184537) (lf 136902151184537)) (node (lf 1949838) (lf 3440943) (lf 1949838) (lf 1949838))) (node (node (lf 10738679958) (lf 136355080093864) (lf 100065222246416) (lf 10738679958)) (node (lf 3288670225) (lf 68727329415253) (lf 1982578) (lf 3288670225)) (node (lf 33539064504349) (lf 778303) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852499029) (lf 3408193) (lf 7852499029) (lf 7852499029))) (node (node (lf 160532187676712) (lf 13429788193594314162220) (lf 126454038577176) (lf 160532187676712)) (node (lf 63225475784723) (lf 16712130803) (lf 138553901154406) (lf 63225475784723)) (node (lf 4362592315) (lf 8657969249) (lf 4362592315) (lf 4362592315)) (node (lf 16779018459) (lf 3490145) (lf 16779018459) (lf 16779018459))))) (node (node (node (node (lf 2617368583) (lf 53332555816989) (lf 3408231) (lf 2617368583)) (node (lf 1368103) (lf 138554371817644) (lf 100066027552796) (lf 1368103)) (node (lf 102266796671155) (lf 16577880247) (lf 138554572243056) (lf 102266796671155)) (node (lf 516151) (lf 17249050849) (lf 516151) (lf 516151))) (node (node (lf 3422740499) (lf 123709890961617) (lf 3457393) (lf 3422740499)) (node (lf 7181000715) (lf 70926084186217) (lf 126456051843126) (lf 7181000715)) (node (lf 93696104730988573316399126) (lf 16980599027) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973352521) (lf 3383707) (lf 5973352521) (lf 5973352521))) (node (node (lf 14698127515) (lf 66528037642343) (lf 3391869) (lf 14698127515)) (node (lf 15906349229) (lf 64329148424243) (lf 123158187999296) (lf 15906349229)) (node (lf 11584834534455803985946) (lf 139104664527037) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 16175079633) (lf 3424567) (lf 16175079633) (lf 16175079633))) (node (node (lf 12953329821) (lf 13355938164705535475786) (lf 123154966773776) (lf 12953329821)) (node (lf 62126769446957) (lf 136905641320629) (lf 131956025983066) (lf 62126769446957)) (node (lf 68723839311901) (lf 2056431) (lf 68723839311901) (lf 68723839311901)) (node (lf 66526963769429) (lf 3195205) (lf 66526963769429) (lf 66526963769429)))) (node (node (node (lf 1812062219) (lf 68725987057693) (lf 3211625) (lf 1812062219)) (node (lf 12215189671) (lf 7584211047) (lf 119857237147676) (lf 12215189671)) (node (lf 7852204085) (lf 2039929) (lf 7852204085) (lf 7852204085)) (node (lf 11806492703664705601592) (lf 17249018049) (lf 11806492703664705601592) (lf 11806492703664705601592))) (node (node (lf 30238247673875) (lf 1153045214162190496) (lf 3424627) (lf 30238247673875)) (node (lf 15704998059) (lf 111225898279995991998988336) (lf 138550679928886) (lf 15704998059)) (node (lf 35737953558553) (lf 16846315755) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315497035) (lf 3195173) (lf 7315497035) (lf 7315497035))) (node (node (lf 103914386186381) (lf 13282196222757367775272) (lf 3408255) (lf 103914386186381)) (node (lf 11142328850567661961254) (lf 13651122102529593851954) (lf 136352327729216) (lf 11142328850567661961254)) (node (lf 1126003273486385306) (lf 9445872510601273245884) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 131956429430928) (lf 3391803) (lf 131956429430928) (lf 131956429430928))) (node (node (lf 15100813465) (lf 137454927315179) (lf 138548129792016) (lf 15100813465)) (node (lf 106114751733905) (lf 2023543) (lf 128657893703776) (lf 106114751733905)) (node (lf 139101174472891) (lf 8658067577) (lf 139101174472891) (lf 139101174472891)) (node (lf 16711950553) (lf 3342661) (lf 16711950553) (lf 16711950553)))) (node (node (node (lf 1171471) (lf 139103322218653) (lf 3457387) (lf 1171471)) (node (lf 12416589993) (lf 909415) (lf 131951865233436) (lf 12416589993)) (node (lf 16443154611) (lf 136905641238745) (lf 16443154611) (lf 16443154611)) (node (lf 106115288670369) (lf 3162371) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 1269787) (lf 194621209395299) (lf 3252619) (lf 1269787)) (node (lf 7315267629) (lf 132507057856689) (lf 123157785346106) (lf 7315267629)) (node (lf 136902151184565) (lf 16846250171) (lf 136902151184565) (lf 136902151184565)) (node (lf 1949904) (lf 3162411) (lf 1949904) (lf 1949904))) (node (node (lf 10805764239) (lf 136904835915945) (lf 3539327) (lf 10805764239)) (node (lf 1450033) (lf 137455464243378) (lf 1884262) (lf 1450033)) (node (lf 35738222026797) (lf 1056831) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852433491) (lf 3522875) (lf 7852433491) (lf 7852433491))) (node (node (lf 106113677893777) (lf 1941613) (lf 1245208) (lf 106113677893777)) (node (lf 1466419) (lf 7986896999) (lf 128658296356966) (lf 1466419)) (node (lf 106115557073053) (lf 8658034801) (lf 106115557073053) (lf 106115557073053)) (node (lf 1794139) (lf 3318163) (lf 1794139) (lf 1794139)))) (node (node (node (lf 44533509398543) (lf 12987084341976450695256) (lf 3309933) (lf 44533509398543)) (node (lf 3959791659) (lf 16040943847) (lf 105565330604086) (lf 3959791659)) (node (lf 31339772796967) (lf 9445854497302812360920) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153027619828400288) (lf 3449251) (lf 1153027619828400288) (lf 1153027619828400288))) (node (node (lf 50031738707987) (lf 108203214782563297027211302) (lf 3539321) (lf 50031738707987)) (node (lf 15906218155) (lf 9445818464106941382832) (lf 136351925076026) (lf 15906218155)) (node (lf 9150418326558640242840) (lf 14020102025498824900668) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1712209) (lf 3457327) (lf 1712209) (lf 1712209))) (node (node (lf 10738679950) (lf 136355549880488) (lf 102264245534736) (lf 10738679950)) (node (lf 7583703081) (lf 68727597867061) (lf 2031736) (lf 7583703081)) (node (lf 68723570860085) (lf 14093888997944969642046) (lf 68723570860085) (lf 68723570860085)) (node (lf 2015448) (lf 3440961) (lf 2015448) (lf 2015448))) (node (node (lf 1417385) (lf 139104396091627) (lf 128653061865496) (lf 1417385)) (node (lf 63225878470707) (lf 16712130791) (lf 131957099724906) (lf 63225878470707)) (node (lf 4362592311) (lf 8657969217) (lf 4362592311) (lf 4362592311)) (node (lf 137453719216282) (lf 3514795) (lf 137453719216282) (lf 137453719216282))))) (node (node (node (node (lf 4764852231) (lf 68725718605853) (lf 3424615) (lf 4764852231)) (node (lf 3691323431) (lf 138554573168812) (lf 102265050841116) (lf 3691323431)) (node (lf 133053122248883) (lf 2023655) (lf 138555109113976) (lf 133053122248883)) (node (lf 1581121) (lf 17249050817) (lf 1581121) (lf 1581121))) (node (node (lf 5570256915) (lf 123709890896033) (lf 3482023) (lf 5570256915)) (node (lf 10994736881380184383498) (lf 62129722695729) (lf 128655075131446) (lf 10994736881380184383498)) (node (lf 1515577) (lf 16980599019) (lf 1515577) (lf 1515577)) (node (lf 7047094345) (lf 3162395) (lf 7047094345) (lf 7047094345))) (node (node (lf 14698373275) (lf 62129454243881) (lf 3416479) (lf 14698373275)) (node (lf 8707709976289488486540) (lf 13651122103080490647634) (lf 126456722931776) (lf 8707709976289488486540)) (node (lf 11584834533905444192282) (lf 9445872513900345131196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15101206673) (lf 3473719) (lf 15101206673) (lf 15101206673))) (node (node (lf 15100813469) (lf 13355938164705535475754) (lf 126453501706256) (lf 15100813469)) (node (lf 62126769446953) (lf 139104933028021) (lf 136354072559706) (lf 62126769446953)) (node (lf 95509714816837451367415836) (lf 2023663) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53332287332377) (lf 3227973) (lf 53332287332377) (lf 53332287332377)))) (node (node (node (lf 2885804043) (lf 139103322218715) (lf 3309929) (lf 2885804043)) (node (lf 7046832169) (lf 925807) (lf 123155772080156) (lf 7046832169)) (node (lf 7852236853) (lf 113643749955258445950812216) (lf 7852236853) (lf 7852236853)) (node (lf 11806492703664705601584) (lf 17248952545) (lf 11806492703664705601584) (lf 11806492703664705601584))) (node (node (lf 1253527) (lf 63229100089443) (lf 3277173) (lf 1253527)) (node (lf 1417261) (lf 111225898279995991730552880) (lf 105565599039546) (lf 1417261)) (node (lf 66524816023607) (lf 16846315739) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241787981) (lf 3260709) (lf 6241787981) (lf 6241787981))) (node (node (lf 121506840682637) (lf 13282196226605859799080) (lf 3441023) (lf 121506840682637)) (node (lf 11142328850567661961230) (lf 137455464251635) (lf 138551351017536) (lf 11142328850567661961230)) (node (lf 1126002723126591642) (lf 1056887) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 63228026200147) (lf 3440955) (lf 63228026200147) (lf 63228026200147))) (node (node (lf 12953329809) (lf 130857723322538) (lf 85772107743256) (lf 12953329809)) (node (lf 132504104607913) (lf 8121147507) (lf 131956428636256) (lf 132504104607913)) (node (lf 139100906021045) (lf 8658067569) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101272217) (lf 3211591) (lf 15101272217) (lf 15101272217)))) (node (node (node (lf 1140973579) (lf 123160135155868) (lf 3539307) (lf 1140973579)) (node (lf 15637815465) (lf 16175194347) (lf 136349911810076) (lf 15637815465)) (node (lf 12685090997) (lf 136905641238713) (lf 12685090997) (lf 12685090997)) (node (lf 1153027620096901296) (lf 3187075) (lf 1153027620096901296) (lf 1153027620096901296))) (node (node (lf 32437539397651) (lf 1892455) (lf 3375481) (lf 32437539397651)) (node (lf 7315234829) (lf 132506789224625) (lf 126456320278586) (lf 7315234829)) (node (lf 106115288604825) (lf 16846119099) (lf 106115288604825) (lf 106115288604825)) (node (lf 1704078) (lf 3359023) (lf 1704078) (lf 1704078))) (node (node (lf 10403111055) (lf 136905372803241) (lf 83572547584016) (lf 10403111055)) (node (lf 4362477613) (lf 2007157) (lf 1917034) (lf 4362477613)) (node (lf 35738222026781) (lf 974943) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241853525) (lf 3277117) (lf 6241853525) (lf 6241853525))) (node (node (lf 123705863938193) (lf 68727060930667) (lf 119856968712216) (lf 123705863938193)) (node (lf 32439284441139) (lf 7986896951) (lf 131956831289446) (lf 32439284441139)) (node (lf 139101174472877) (lf 8658034785) (lf 139101174472877) (lf 139101174472877)) (node (lf 12765570287955625000986) (lf 3375457) (lf 12765570287955625000986) (lf 12765570287955625000986)))) (node (node (node (lf 6493974569610265067656) (lf 12987084341976450695248) (lf 3342701) (lf 6493974569610265067656)) (node (lf 7181017131) (lf 1958123) (lf 1490998) (lf 7181017131)) (node (lf 93696104730989123407855654) (lf 9445854497302812360888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 178126521466952) (lf 3482023) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 50031738707979) (lf 135255904026855) (lf 3187075) (lf 50031738707979)) (node (lf 12685025453) (lf 9445818463007429755056) (lf 138550948364346) (lf 12685025453)) (node (lf 1531963) (lf 14020102025498824769596) (lf 1531963) (lf 1531963)) (node (lf 53331750395921) (lf 3522863) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 10738647182) (lf 1925227) (lf 105562780467216) (lf 10738647182)) (node (lf 4362477585) (lf 13724918087124272185396) (lf 2064508) (lf 4362477585)) (node (lf 33539064438813) (lf 2105591) (lf 33539064438813) (lf 33539064438813)) (node (lf 16510550166) (lf 3506497) (lf 16510550166) (lf 16510550166))) (node (node (lf 1482921) (lf 139104127639725) (lf 131951596797976) (lf 1482921)) (node (lf 63225610002451) (lf 2040055) (lf 136355146301546) (lf 63225610002451)) (node (lf 532543) (lf 8657838145) (lf 532543) (lf 532543)) (node (lf 16779010202) (lf 3539297) (lf 16779010202) (lf 16779010202))))) (node (node (node (node (lf 4764917767) (lf 53332555767837) (lf 3457383) (lf 4764917767)) (node (lf 3691307015) (lf 1957999) (lf 105563585773596) (lf 3691307015)) (node (lf 133053390700723) (lf 16577781943) (lf 133053390700723) (lf 133053390700723)) (node (lf 35738222010417) (lf 17249018097) (lf 35738222010417) (lf 35738222010417))) (node (node (lf 5570453523) (lf 1153045214430691488) (lf 3539313) (lf 5570453523)) (node (lf 12483657899) (lf 70926084153393) (lf 131953610063926) (lf 12483657899)) (node (lf 35737953558581) (lf 16980599003) (lf 35737953558581) (lf 35737953558581)) (node (lf 58829979623499) (lf 3490077) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 1286173) (lf 66527500755017) (lf 3359103) (lf 1286173)) (node (lf 3288686631) (lf 13651122103080490647602) (lf 128655746220096) (lf 3288686631)) (node (lf 1126003273486450858) (lf 9445872513900345000124) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 16174948497) (lf 3522871) (lf 16174948497) (lf 16174948497))) (node (node (lf 10805780625) (lf 13355938164705535279146) (lf 131951059927056) (lf 10805780625)) (node (lf 106114751766673) (lf 136355885498548) (lf 138553095848026) (lf 106114751766673)) (node (lf 106115557187765) (lf 140754267586798) (lf 106115557187765) (lf 106115557187765)) (node (lf 53332287234073) (lf 3260741) (lf 53332287234073) (lf 53332287234073)))) (node (node (node (lf 5033287691) (lf 123709890977949) (lf 3342697) (lf 5033287691)) (node (lf 7046897705) (lf 7449960551) (lf 126454307012636) (lf 7046897705)) (node (lf 12416622771) (lf 113643749955258445145505848) (lf 12416622771) (lf 12416622771)) (node (lf 11806492703664705568816) (lf 17248952513) (lf 11806492703664705568816) (lf 11806492703664705568816))) (node (node (lf 1499287) (lf 194620672491619) (lf 3309941) (lf 1499287)) (node (lf 4094009387) (lf 132507191877809) (lf 1523770) (lf 4094009387)) (node (lf 66524279136281) (lf 16846315707) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315529805) (lf 3309861) (lf 7315529805) (lf 7315529805))) (node (node (lf 10805797015) (lf 136905372803303) (lf 3473791) (lf 10805797015)) (node (lf 11142328850567661928462) (lf 1126035163149394098) (lf 1785946) (lf 11142328850567661928462)) (node (lf 1548349) (lf 1056879) (lf 1548349) (lf 1548349)) (node (lf 63227623530515) (lf 3473723) (lf 63227623530515) (lf 63227623530515))) (node (node (lf 15100813457) (lf 137454793089194) (lf 102264782405656) (lf 15100813457)) (node (lf 132503030800529) (lf 8121147495) (lf 136354475212896) (lf 132503030800529)) (node (lf 139100906021021) (lf 8658067553) (lf 139100906021021) (lf 139100906021021)) (node (lf 16711884953) (lf 3277139) (lf 16711884953) (lf 16711884953)))) (node (node (node (lf 1140973575) (lf 138553499295900) (lf 3178861) (lf 1140973575)) (node (lf 15637881001) (lf 16175194343) (lf 138548935098396) (lf 15637881001)) (node (lf 16443220149) (lf 136905641107641) (lf 16443220149) (lf 16443220149)) (node (lf 1153027620096901280) (lf 3293443) (lf 1153027620096901280) (lf 1153027620096901280))) (node (node (lf 32437539397643) (lf 61029942616103) (lf 3424633) (lf 32437539397643)) (node (lf 11879686315) (lf 9445818464107210014928) (lf 128655343566906) (lf 11879686315)) (node (lf 136902151184553) (lf 2072701) (lf 136902151184553) (lf 136902151184553)) (node (lf 15973613710) (lf 3408175) (lf 15973613710) (lf 15973613710))) (node (node (lf 87971266216078) (lf 131957033582760) (lf 85771570872336) (lf 87971266216078)) (node (lf 4362477609) (lf 68727597867123) (lf 1966192) (lf 4362477609)) (node (lf 68723839311931) (lf 909407) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852466261) (lf 3375425) (lf 7852466261) (lf 7852466261))) (node (node (lf 123708011454617) (lf 13429734148749316948012) (lf 123155503644696) (lf 123708011454617)) (node (lf 63225610018867) (lf 7986798647) (lf 136354877866086) (lf 63225610018867)) (node (lf 9298010295745849426076) (lf 8658034753) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 12765570287955624935450) (lf 3440993) (lf 12765570287955624935450) (lf 12765570287955624935450)))) (node (node (node (lf 7674638256168252850316) (lf 12987084341976450662480) (lf 3285391) (lf 7674638256168252850316)) (node (lf 58827831877675) (lf 1958119) (lf 119858981978166) (lf 58827831877675)) (node (lf 93696104730989123407855638) (lf 9445854497302812229816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 179225227747334) (lf 3514795) (lf 179225227747334) (lf 179225227747334))) (node (node (lf 10404368996933625331722) (lf 135255904018598) (lf 3219847) (lf 10404368996933625331722)) (node (lf 15906250925) (lf 1990771) (lf 1572928) (lf 15906250925)) (node (lf 11584834534455804051498) (lf 14020102025498287898684) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 62128917192777) (lf 3359031) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 10805813401) (lf 59930565173291) (lf 1179664) (lf 10805813401)) (node (lf 7583834161) (lf 13724936103172250435636) (lf 123159932829786) (lf 7583834161)) (node (lf 68723570860077) (lf 2105583) (lf 68723570860077) (lf 68723570860077)) (node (lf 2015382) (lf 3522881) (lf 2015382) (lf 2015382))) (node (node (lf 1482925) (lf 139104396091565) (lf 136349643374616) (lf 1482925)) (node (lf 133603213615283) (lf 16577880295) (lf 138554169589866) (lf 133603213615283)) (node (lf 4228341815) (lf 17249050873) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 3162467) (lf 1810525) (lf 1810525))))))
set_option maxRecDepth 65536 in
private def p2577451 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d2283c0e108c5 0xee2284c293051a 0x1436202850b8872 0xf5a287c1e908f1) (w 0x7a423e45118892 0xf7a289c50109da 0x143c27443df8742 0x10e421b450f89ee)) (q (w 0xed21edc3db0a2b 0x10e41fb43b58892 0x145e10f8437886e 0x14661d1844706b5) (w 0x111a28dc4490869 0xd6c1fa851d8892 0xf22290c21f0a3f 0xfd61fa83c98892))) (q (q (w 0x148e27a81c108c9 0x8ec292c39d080d 0x147628e84348a4f 0x96a28dc51b077d) (w 0x1124210425b8122 0x2240654449888e 0xed61da84208a53 0x124a295c0df031d)) (q (w 0xd6a296c4e30406 0x554249445188a2 0xa2414784f48a5f 0x14ce05080cc8a63) (w 0x62229ac12d0239 0x56c19d418982ae 0xaa216dc36b05b6 0x40a06dc0db0492)))) (q (q (q (w 0xb841674249821e 0x14de13d826a859f 0x8aa098c1310101 0x5e40c645398386) (w 0x14f61fd83f88a77 0x14fe10e83dd87ba 0x2f407681710101 0xf0a2a0c19b032e)) (q (w 0x11141ec45438736 0xe7c1e843d98886 0xf2e22283ca8a8b 0xfaa2a2c54507e1) (w 0x151e1d8819d0732 0x662226c44d06b5 0x4d40984549817e 0x4d61ce83ba8263))) (q (q (w 0x109a1edc3db0619 0x113a213c2ad0742 0xeee1ad83bb084a 0xe841de454b819e) (w 0x110a2a7c0cf0a9b 0x4b42774443888a 0x8722a8c4a10986 0xec21cfc39f07f2)) (q (w 0x133a1ccc0790732 0x6321d8c4d10432 0xdec26543dd87ba 0xdac27743f986e6) (w 0xde4277455386de 0xdd4265455586e6 0xddc27745578986 0xf0a2abc55706fa))))) (q (q (q (q (w 0x3a40cc450b8a16 0x55c0aa84968ab3 0x63428884468ab7 0x554247444786b6) (w 0xc240ef4511896a 0x96612c82b88abb 0x157e147828b09f5 0x155427683750a01)) (q (w 0x108e1ce84228aab 0x1586146829109f5 0x137a2b1c29109d5 0x159624684f1040a) (w 0x10aa2b3c0dd031d 0x2a40a3442b8872 0xa0e14182b88ad3 0xa0a2b5c2730571))) (q (q (w 0x224270456d812e 0x10c10b456f893e 0x133c1b081f903fa 0x5da10bc4d10432) (w 0x10d41874571822a 0x8861fa8220886b 0xfd6068850b0239 0xfd22b9c50b01a1)) (q (w 0xd641ab80fb0142 0x53405c80a88aeb 0xe4a0a4c3610292 0x1e400083a9087a) (w 0x27604e80a3029b 0x342051c4450851 0x4b426345778142 0xc0426c457989fa)))) (q (q (q (w 0xe541c980008af7 0xe561e584028727 0x11fa1e5c445076d 0x652201c12b025a) (w 0x1ec03e80ed02ee 0x15f605084ba82ef 0x5122bfc3650371 0x3422c0c35901f6)) (q (w 0xe841e945838112 0xf4e044823a8743 0xc3a2c2c12d031d 0x53c1a345878486) (w 0x4b426d458985aa 0xd840fe458b897e 0xd641ab85828b1b 0x9ac13e80a68b07))) (q (q (w 0xd842c6804504e2 0x9f61d8821706ca 0x10a22bac0890ae9 0x5b408243cb8796) (w 0xd1a0b6c1490296 0x104a214c1ff05aa 0x11142084413884a 0x4fa212c3c10823)) (q (w 0xed406644458742 0xc241b0816c819b 0xec425780450602 0x4120b6c27d042e) (w 0x2a4022814900fe 0x52618083090156 0x72c09285410b15 0x640d9857500a2)))))) (q (q (q (q (q (w 0xbac26984d90b1a 0x4c10b836506ba 0x1274180830505fa 0xec40a4816d0612) (w 0x14613e857f09aa 0x52606f80dd08cd 0x5b61aa83510b0d 0x132a10bc275067d)) (q (w 0x9d4155427d825e 0xd7621c840485d7 0xaa21dac161090d 0x97e065823904be) (w 0x131a202c54f0875 0x97a21cc4c5045a 0xe7421083b9080e 0xf0c1e283a30736))) (q (q (w 0x4bc1218121077e 0xd641ab835506a2 0x25c12b425f8112 0xc8204bc31b063e) (w 0x38412f4095812a 0x15602a81fc84af 0x97e0e280190369 0xa1614280c30a91)) (q (w 0xa640e1c1c30365 0xe6e04484d28643 0xc261848305093a 0x1274239825709b5) (w 0xa4017802d03d6 0x77c0ed84d309aa 0x95e1b2829f053a 0xd5c044840502d9)))) (q (q (q (w 0x244045416d86b2 0x134c048c23f047a 0x136c097816d073b 0x7840f5849d08e6) (w 0x77c0ed802f005a 0x90c21383bc82db 0xc2426d84d3019e 0x4c0b682fd060a)) (q (w 0x95c0d981b90376 0x117c19084d701c2 0xd641ab835104be 0x66c08a819882db) (w 0x40c088819684af 0x24c04043098492 0x65c049813a86af 0x7ac0ed43a38332))) (q (q (w 0xefe2a38078877b 0xd7c0cd80bd032d 0xf761ee821a8787 0xb4a202c1c1043d) (w 0xc32080c32f0202 0xb5c203c35b0a3a 0x147c10d442785da 0xddc1ed818a8877)) (q (w 0x119e17d831c87b7 0x90c0f48517061d 0x112e225835a890f 0x10ea28bc20b0875) (w 0xfac0ce451d8402 0x147e220833a87d7 0xd9a2a0c3d9067d 0xe842294547871e))))) (q (q (q (q (w 0x5161ad81450a93 0x114c1e3c3e1078d 0x5021f0c35b023e 0x4940cd454f82c2) (w 0x1de03b81968aeb 0x672224c44906b5 0x96c11f43e587ca 0xb5419e425b847a)) (q (w 0xfa61f4819c8aff 0xd6a1f8c3fb07e1 0x640e545498a92 0x15262a481408b0f) (w 0xd2205cc0b9014d 0x4ac0c7458b8706 0x40618181008b1f 0x62206dc37301b5))) (q (q (w 0x5ec29a418982f2 0x10161bc84048607 0x14721eec37d07b9 0xdd4243451d8432) (w 0x61cb8000890f 0x1e21cbc3a900f1 0xeb403c43a98756 0x1e61d780788757)) (q (w 0x6721d6c3e30339 0x114c1ad419d87ce 0xd6e227835a875f 0xffa1d3c3fb074d) (w 0x10f41d243e3887a 0xece21e83b2874b 0xeb21d4c43f0751 0x10cc1f243ad887e)))) (q (q (q (w 0xeae20f83aa87cb 0x20cec41f0339 0xfcc1f4400187e6 0xfa619881f887cf) (w 0x62206dc28d01b5 0xbc4181418986e2 0xfce1b7851c8607 0x153a1fdc2ef090d)) (q (w 0x5540c543ff8072 0x10ce28c83d6883f 0x8a221ec4490555 0x10cc0c7407580ea) (w 0x27e04f83be887f 0x7ea1dfc2750879 0xf7c0c541fb8066 0x11260928196887b))) (q (q (w 0x7d2227c0d30ae9 0x114e19e83ff0586 0x106a206c3e70819 0x9de13b841b87ce) (w 0x662243c0130371 0x114a28ec0e902d2 0x1072229c2050072 0x3c40cc45358732)) (q (w 0xb1401381d08a9f 0xe642074027858e 0x103e1eb818e83a3 0x15d60ab84330a75) (w 0x62a054c0b70151 0x66a2c4c4070b12 0xe7c228459181e2 0x164e0f0831e873f))))))) (q (q (q (q (q (q (w 0xe1c2cac29506cd 0x16660ab818a8b2f 0x51a29dc1570a75 0xccc1b3459b820a) (w 0x16760dd82ba8667 0x16a229c16108a5 0x8f22cfc01900c2 0x6402d45a1853e)) (q (w 0x169605d80a68b47 0xb14165810905bd 0xb1621b821a8213 0x38e07180e50731) (w 0xf9e1f3842f05b9 0xcfc19c810d03ae 0x75e0888102821b 0xce616b82ed07b5))) (q (q (w 0x8f21edc3a10285 0x2fc1a2442f849e 0xba6174831c886f 0x1722d3c2ff06cd) (w 0xe40fa45a98032 0xe5c1d980a483eb 0x80429f853a814b 0x14fe0b0833e8767)) (q (w 0x14ea175c28905d5 0x35c1cb453b8a82 0x6bc13c454181aa 0x16b6036819a8b57) (w 0x4ac2a881ef08ed 0x16be08981048aa3 0x33617580a10199 0x40a2d8c33106cd)))) (q (q (q (w 0x40e16982cd0226 0x12822d9c0a109d5 0x16cc25945518aa2 0x9c42d2826a8b67) (w 0x160c28581228b4b 0xd561aa83590112 0xec21acc10309b1 0xb4239405580aa)) (q (w 0x15402881de88e7 0x1602285c05d00ab 0x135405084d90442 0xa740dd84af0206) (w 0xcc02281ff03c2 0x7e40ed81b9036a 0xbc1a8849d03fa 0x13441d880510a16))) (q (q (w 0xd541ce405580aa 0xa4017849d01f6 0x1364009836300a2 0xcc426a80a1065a) (w 0xec402a8335095e 0xd8c0dc805103be 0xcb4081405580aa 0x886191836683f3)) (q (w 0x77a1a3c215068d 0x13e02a8051009e 0x16c2199c29d0665 0xd8c0fe4351853a) (w 0x13e1d8804f0372 0x32a164c0a30591 0x3ec08e43558a9a 0xec606f858e873b))))) (q (q (q (q (w 0x52a285c2950b49 0x14c0ef4581866a 0x13e02a8051009e 0x4fa028c2990a8d) (w 0x1560bf80f502b6 0xbe407ac2e10599 0x5fe22283ae82b7 0x60c24e42cd82ae)) (q (w 0xb9e1738344888b 0x51a162c2c50619 0x125a186c10f022a 0x11b22a3c2010406) (w 0x11d22c1c49503d2 0xfea2c7c4e503d2 0xbc2ae43fb8382 0x12cc10184848abb))) (q (q (w 0xe6420082308b63 0x88618082208463 0x77a200c0450b01 0xcd40fe402f805e) (w 0x14c0dc4045808a 0x1574222405383be 0x122c10584e6866b 0xb841a244458a8e)) (q (w 0x16060b381968a8f 0x66a2b2c4450ac9 0xd122dac38b026e 0xa3415642818502) (w 0x16de0b58194855b 0x16e612782970571 0xd9a2ddc0a104c9 0xa6415d45bd853e)))) (q (q (q (w 0x13c41ba85048577 0xc8c16745538aa6 0xdf4095843e859f 0x8b4293835a8b7f) (w 0x170617c82d28a4f 0x1da2e1c2550505 0x151a03bc3910272 0xa4429945478646)) (q (w 0x13e0b6804e8a67 0x16da0b6c3050b41 0xbe416745a1870a 0x151e1bf8546859f) (w 0xbaa28ec38f0a39 0xc8c0ad42eb86da 0x85e1b6821682b7 0x7e22dbc29f047d))) (q (q (w 0x6142a841f98602 0x15461be818a830b 0x2421d8c17b0761 0x1ec2e145c5853e) (w 0x109e1b584268b87 0x15d21d9c2190765 0x5e4166457582f2 0xb36147852682f3)) (q (w 0x332293c17b0b7d 0xc140ed40cd8522 0x16de18285b68b7f 0xec22ddc2910b75) (w 0xc142e243b186f6 0x170e1c385c28b8b 0x15d21d9c37d0765 0xdc40bc457586e2)))))) (q (q (q (q (q (w 0xb3617982cc82f3 0x8e2066c36d0199 0xcb41b345c7845a 0x7460e8824a8b93) (w 0xf52125c1170639 0x15fc18f43d58756 0x172e19483448aff 0x65208fc0fb023d)) (q (w 0x6522e6c38101da 0xbf418e45cf8702 0xace1c082b30ba3 0xd8418e82b50365) (w 0xace1c082b3068a 0xad6149829109e5 0x51a159c2b30b9d 0xf2c06541478652))) (q (q (w 0xb9404043cb858e 0x173c07485cd0566 0x5d404042b38532 0x173e15981710b9b) (w 0xa6415c83430ba1 0x3b415982550702 0x4cc2e642b38b9e 0x76a1a1c2b3026e)) (q (w 0x88c15b43198632 0xc6c1a2834b06c6 0x64c11342238702 0xe041b183410572) (w 0x64c157822a856f 0x66411282bc8327 0xadc2c583670326 0xd0c18c8223062e)))) (q (q (q (w 0x64e17e82b30702 0x64c111c27f0101 0x64e15981370266 0x2242dd84250239) (w 0x3ec0c182f5045a 0x51e0b58146844b 0xacc09b81330445 0x6ac0e9840c8447)) (q (w 0xb1c0d0808d049a 0x8e411d82690596 0x8b405082250196 0x104c29281350526) (w 0x4741e080a3078a 0x60c17b808901f6 0x8ae09b8080844b 0xae213fc2b30266))) (q (q (w 0xade18a82af8532 0x3a415983810b96 0xaf6111827f02ea 0xacc1c082b70689) (w 0x88c13f817501d2 0x13405580c4856f 0x31601481dc809b 0xc9c0cc804d0429)) (q (w 0xe0415e82b7064a 0x9fc0ba80e90326 0xc5415c404d8446 0x1341a4834b06c6) (w 0x88c13f80e902ea 0x133a026c3810566 0x64e24484d10406 0x12ba0eec1810739))))) (q (q (q (q (w 0x1c40cb42158142 0x9fe14884d48447 0x13da159c355075d 0xaea15bc4a90112) (w 0xdb41ad42bb838e 0x1b40cc42bd8302 0xc6e0c085488633 0x77a1a0c0df0319)) (q (w 0xe1c2dc43438052 0xd5616a85928697 0x14021b3c08909e5 0x16ea1cec37b06ee) (w 0xbc421f43c184ea 0x38c218440d825a 0x167a085c10b05ba 0x104c13244258082))) (q (q (w 0x12a6100821c887f 0x119a1dfc289077d 0xf6c1d74467849e 0x1526120856a87b7) (w 0x7de19f826103ed 0x9861b681c10951 0xe5a0e9c1d305bd 0x80c1cf415d82ba)) (q (w 0x68412642df8302 0x65a11cc2390476 0x2840bf423b8266 0xb2a0bfc1810522) (w 0x8bc0e9c2c703a6 0xe5c1cc83e30862 0x93604d80ca845f 0x1be03781c90451)))) (q (q (q (w 0x4fa03ac1c900e9 0x14d413c41c98142 0x6ac20e82788453 0xa3406f8574883b) (w 0x14c42af84f28953 0x13341f984c08a63 0xaee12882ba8983 0xcf20b2c3d502c9)) (q (w 0x2f41a543d58402 0xdb4276434b8186 0x100c13e84708a6b 0x100e06f844684fb) (w 0xbdc14980890a95 0x11a4096845888e3 0x3760c6818b01ba 0xfaa2a5c2410b39))) (q (q (w 0x13f2103c209040e 0x6941f343eb8afa 0xa3406f840c87cf 0x3bc15d455f86ee) (w 0xaee1bd840281df 0xc6e17a80fb0635 0xa0a108c2110691 0x2061c2b90186)) (q (w 0x6d2000c03b007a 0xf60dd803b8026 0x2021a4c2e30639 0x2242e34403816e) (w 0x13ec02684fc8ad7 0xbc424f457d89fe 0xdbc281449f89ca 0x28427d44e586f2)))))))) (q (q (q (q (q (q (q (w 0x7a425d458b8972 0x167607383188b27 0x16e624081e90a09 0x16422c9c59308dd) (w 0x153a2c8c38f00e6 0x14da039c073071e 0xe3c2ca454f852a 0x28427f45958656)) (q (w 0x146421a45cb897a 0x10de21b8280886b 0xa0a2d8c5b10961 0xe3c03d80ed04a2) (w 0x70407082ac84a3 0xc1c01742838486 0x115c0e08492805f 0x26004801c860f))) (q (q (w 0x761c781730ab1 0x14e20b9c38708cd 0x6040a04467871a 0x50e0c081428283) (w 0xffa09fc181027d 0x60429943ff8302 0x77617a81dc8a67 0x14aa08fc2f5023d)) (q (w 0x864130452b86f6 0x9860be85668433 0xa0a29cc3250a9d 0x604066428386e6) (w 0x10be17d842e819b 0x157a238c18308e1 0x6040a2454f8306 0x5ee0bd840c828b)))) (q (q (q (w 0x114a1edc18107b5 0xa740dc440d8302 0x1be1c6806e88a7 0x14aa08fc181023d) (w 0xdbc1ea452b82fa 0x7260c081c887ab 0x5ea217c297085d 0xdb41df417b86ee)) (q (w 0x1566182825a877f 0x80e230820308ad 0x8c205dc0bb0101 0x9d41e080db05b6) (w 0x123c01c84e081b7 0x12dc14784b48463 0xf0628384ec85b7 0x1562283c5830919))) (q (q (w 0xa742d24559853e 0x5f421982608abf 0x10ce14c81b884c3 0x159e28c83d70b11) (w 0x72212cc27304b1 0x49408f45898ab6 0x7ac26d411f8052 0x173607b83028b4b)) (q (w 0x89a2e7c2990365 0x3dc0a6406b80d6 0xef617e83bc829b 0x33607080130199) (w 0x174e1b9836b0a05 0x17561b5836d0a01 0x16d22ccc1810b31 0xeec06845d781da))))) (q (q (q (q (w 0xeee027808905ee 0x16d22bfc1250afd 0x2561c58137012a 0x13222e9c5d30a09) (w 0x10ea1cec3f9073a 0x13c26f849f0b1e 0x127e180810287f3 0x1766268837509b5)) (q (w 0x2841f5837509d5 0x14bc26445db827a 0x3ae07585b48a5f 0x174a1a0c17d0681) (w 0x22422c45b58baa 0x224253445988ca 0x14d4278446589ea 0x13c16244e589ca))) (q (q (w 0x87e027821e858b 0x87210dc04f0435 0x13c21d421d809e 0xf7602783dc8877) (w 0x109a202c04f0809 0x13c1f04427809e 0x1466027851887c3 0xeba203c04f080d)) (q (w 0x13c22643af809e 0x112e027844a889b 0xd6a228c04f08a1 0x13c0a2435b809e) (w 0x1036027840c828b 0x148229ac04f0ae9 0x13c0bc4521809e 0x7d602781f482f3)))) (q (q (q (w 0xfea166c04f0599 0x13c29343fb809e 0xe7e027839e8a4f 0xaf20bdc04f02f5) (w 0x13c0fb42bd809e 0x5fe027817e83ef 0x12a21dfc04f077d 0x13c22344a9809e)) (q (w 0xb7e02782de888f 0x11c2159c04f0565 0x13c1ed4471809e 0x153e027854e87b7) (w 0xc6a15dc04f0575 0x13c21a431b809e 0x145e0278516886b 0x159a130c04f04c1))) (q (q (w 0x4dc174404f809e 0x1f6026807d04aa 0xba626e8371097d 0x159e24781610969) (w 0x13640ad807105d1 0x7d2174c1eb08ce 0x23c0e841f58a8a 0x746221844a811f)) (q (w 0x51215dc17d0575 0xa3415d45458142 0x13441be84be8577 0xe722bac1db03d6) (w 0x15d62ba85570642 0xbf42ab81c30739 0x166a1cec57506ca 0x3ec1e54557861a)))))) (q (q (q (q (q (w 0xd4c1a7834d0112 0x84c03282268797 0xc9414a826a80cb 0xbf40ed422789aa) (w 0x103e28c840e84d7 0x130c259841f0919 0xc3418f4575873a 0xd6a18fc37f05ca)) (q (w 0xb2422545d38846 0x10f621e83ae8593 0x92a2eec2010435 0x4cc1a44115822a) (w 0xd26209835a8497 0x9d41b685190a3d 0x177e0e0821c8a3f 0x2dc05f85470aad))) (q (q (w 0xb9414040b78652 0x640db428180fe 0xb961498528836f 0x100a0e8c1d1067d) (w 0xcfe0cc81970126 0x100e1b7820b073d 0x169a0e8c15703a1 0xd2413445298646)) (q (w 0xbd407d814484d3 0x32e06f80ca828b 0xd2622a812f08d1 0x74419d81d905b9) (w 0xb7628c844102ae 0x1060b780410295 0xf520a5c27b044d 0xbaa0b7c18d07b2)))) (q (q (q (w 0x37c266418d81be 0xdd425942278a06 0x23a13dc3eb0bb6 0xb8c168408f834a) (w 0xcee21784d685d7 0xb8619182e1086d 0x16a20e2c1c50365 0xdcc26d43d580da)) (q (w 0xdb426e43d989ae 0xd2c040436d89ae 0x151e02685d88697 0x9820b3c1670101) (w 0x37c2c545a78526 0x176e038839c8b53 0x942020c3290081 0xdc42cc4251852e))) (q (q (w 0xd061bd83408b33 0x19203ec38f00f9 0x60c17240658706 0xdee1bc85de85cb) (w 0x1772125c38b0495 0x60420f45dd86de 0x32e0be80ca883f 0xb82140c37f0501)) (q (w 0xe3c0bb42e186fe 0xeee14983ba82ef 0xc7a162c3750589 0xa3c2b5431f8652) (w 0x7460c081d08ad7 0x145a05bc0bd016d 0x5f406e451786de 0x5be1be816e81bb))))) (q (q (q (q (w 0x92a027c377009d 0xa34065417d85f2 0x92e198855e8197 0x15aa0c1c1830775) (w 0xdc40e8437785ee 0xdc6144851e83a3 0xb121bec3250a6d 0x4bc20342c5825e)) (q (w 0x4b428043bb85e2 0x1662253c4a70992 0x58c25e451f825a 0x14ea0b1c55b090a) (w 0xec0c1453782ae 0xa442a2403b8376 0x132414584c48a77 0x1ae1c4806a8a8b))) (q (q (w 0x70a1c4c149088d 0x13f20e1c509050e 0x156e26384a50b0a 0x76c1b0830105cd) (w 0x2f405f807f0706 0x9ac1d140bf84d6 0x15741c1807f02ea 0xb9e05083da83b7)) (q (w 0x120a180c1e10bb9 0x120e236812f0aba 0xe5a2b5c1330b01 0x49c0948541049a) (w 0x6a40d78262849b 0x132c13e85508353 0x12dc11684b484c7 0x150605082e484fb)))) (q (q (q (w 0xab22a8c36104e1 0x13c2156c28d0ba6 0x13b625984ed0952 0xe741ba836f0af9) (w 0x37c146840e89e3 0x15f617884da881f 0x40e26c832b0205 0x15f22c0c3810441)) (q (w 0x161617b84d3085e 0x17142e9c2f709a5 0x20c2db45df8232 0xb0421882dc8bc3) (w 0x154132817901c6 0xe8415e841304ea 0x55c1b88289075e 0xf9c15440e38302))) (q (q (w 0x9940bc80e30582 0xaf4209842300aa 0xdc40ec83af0742 0x7440d6818102ae) (w 0x27a071c28904ea 0x4a40d680e3034a 0x108c0c483bf0552 0x7641d783df057a)) (q (w 0x7440c0815706e2 0x175406f828904ea 0x27e25d84fd0542 0xe8404f83eb00a9) (w 0x60415085d5075e 0x15625d84fd0512 0x112204fc23b067d 0xcc42cb40e3829e))))))) (q (q (q (q (q (q (w 0x3e40e782ca8303 0x105c20c839307ca 0x23415282790452 0x68400780050166) (w 0x15342e380d10566 0x28c1ad8525075e 0x8b413481ab0896 0x15fc2cc400f8522)) (q (w 0xc7c040408d82ae 0xe4404f809503b6 0x56c26c409f82d6 0x11fc026847c8147) (w 0x512059c37506f2 0x2cc24040f983f6 0xe8a059c47706de 0x15740cb8199016e))) (q (q (w 0x2de03f816b070a 0x62620282030435 0x1342c583790b65 0xde427841a584f6) (w 0x12cc1b785ca8357 0x1354050839d034a 0x6b610a84d4834b 0x2dc05fc1ed017d)) (q (w 0x155c07f80930102 0x5ac0a381970332 0x15741b481ad0652 0x136a049c099073a) (w 0x7ac05bc4dd06d6 0x6b623380ff8126 0x3fc0d6826b0b69 0x15ac04040938126)))) (q (q (q (w 0xe7428e83690bae 0x664186835681ff 0x154c194816b032e 0xe741b4851d01fe) (w 0x664170859a81ff 0x1554194816b0502 0x24c0d280ff09ca 0x2641ce855d06d2)) (q (w 0xa0407a859a8127 0x1554194816b05fa 0x1c41ce855d09ca 0x12bc0498099073a) (w 0x13e207ac4d50142 0x118a07fc4e906de 0x12720d6c46b06de 0x176c04941cf8aba))) (q (q (w 0x20408983468127 0x10407a80ed01d2 0x10041b481470652 0x69404c855302d6) (w 0x8820e8c093073a 0x7442d085570532 0xda42a9832902d6 0x69407a80990aba)) (q (w 0x1420d2c39d0126 0x1461ce82fd065e 0x59e1ce816902cd 0x1342059c0b30739) (w 0xdbc26e40938126 0x694026809302d3 0x13aa049c39d01ea 0x14341bb40f58356))))) (q (q (q (q (w 0xdbc25541a585ca 0x17420d5c55d0942 0x7461b481a50482 0x74426c82f903bd) (w 0xee42a181230052 0x3fc0d582e50112 0x204099811302e6 0x3cc1a9834d0aa6)) (q (w 0xe7407480ed01a6 0xe7404980f50a8e 0x65c08780808227 0x3a408983690bb6) (w 0x922089c39d01da 0x44c1b641738aba 0xe8c05f813083bf 0xe742ae8369032e))) (q (q (w 0xbf40f5809e817f 0x43c0b980bf00ee 0xe741b48071032e 0x16bc21b407783be) (w 0xb842ae83690652 0x1dc2aa82e1020e 0x1de0ef81130aba 0x27e087855d0209)) (q (w 0x65404f82990b01 0x27e1b48077073a 0x27c082815b0aa9 0xe740ca810f0aba) (w 0x664038836900ee 0x27e03b839d06d2 0x6642ed843309c9 0x27c1b4839d00ee)))) (q (q (q (w 0xd341fa40bf8026 0x3fa083c353069e 0x41c044810f885e 0x13942a981ab017e) (w 0x6640ca81250bb6 0x3cc049839d06d2 0x75a03bc09f00ee 0xe742ae809f82d6)) (q (w 0x157404f836c817f 0x412083c077073a 0x4442ae82e9057e 0x27c05b810700ee) (w 0x41603b839d0aba 0x41e259836f0979 0xe742ae809f09c9 0xe74128834a813f))) (q (q (w 0x15740eb41118aa6 0xd94028807c8227 0x44c0b380ed0b86 0x41404f80bf0aa6) (w 0x170a028c39d00ee 0xe742a980ed0532 0x154c02885c080ef 0x154c189826a813f)) (q (w 0x27c1b180c305a2 0x154c028836905f2 0x30a04fc39d0322 0x14941bb82990482) (w 0x136407d813f079e 0xe741b48191013e 0x6ac0a780f50126 0x27e03b8167020e)))))) (q (q (q (q (q (w 0x150c172844f03b9 0x4fc1e783cd026a 0x2241ce836901f6 0x4c014805c817f) (w 0x4d42a180d10242 0xd3c1a683cf079a 0x15cc09040c386a6 0x16402d80290026)) (q (w 0x49406181430066 0xd4c1a7834d0336 0x41c04f808906d2 0xe740a7807702ce) (w 0xb42061c0930356 0x30c05e8081022e 0x27c05f84d905f2 0x6ac2a980510126))) (q (q (w 0x1dc0b38107029e 0x93c08a8110813f 0xda404f80ff05f6 0xd8c029409f8aa6) (w 0xb541e581070ad2 0x65c03f8051063a 0x3d40be84d9045a 0x654069842f01fe)) (q (w 0xe7404f85530266 0xbf404981ab06d2 0xbe417540538aa6 0x14c12081a509b2) (w 0x654069842f01fe 0x14404983690266 0xe740d5855301ea 0x1441684053813e)))) (q (q (q (w 0x54015814c817b 0x48408e8015802e 0x10242a683c701a2 0x13640d2837701b2) (w 0xc4418a80b3017a 0x6540d68069024a 0x2b4074859d0332 0x95407f80810112)) (q (w 0xd3c1a68241049e 0x3d4049836906a6 0x27c1ce81ab0aa6 0x9cc157401780a6) (w 0x3d41b4834f04ca 0x47406c80148057 0xf1c17280d10242 0x2cc01584150a9a))) (q (q (w 0x6540d68069024a 0x1674044822d0332 0x20407f80ad01d2 0xd3415f807d085e) (w 0x24c1b48353069e 0xe742a981ab01ea 0x5600b8053013e 0x4d40688299090d)) (q (w 0xc5c0628121078a 0x3a40ca8125017a 0xd3404480770102 0x24c1b48353069e) (w 0x27c1ce81ab0aa6 0x43c00a84d900a6 0x155c08340158aa6 0xae409280bb044a))))) (q (q (q (q (w 0x1dc04080e9032a 0xbec17c80ff09b2 0x5c00a836106ca 0x15741b4809f00a6) (w 0x6ac07a82a1073a 0x66200ac5530616 0x5e1ce83690bb6 0x136200ac3210029)) (q (w 0xe5409f402b85a6 0xd3c1a680fb0b8e 0x13419085d880a7 0x136200ac39d002a) (w 0xde426840778a52 0x27e054814680fb 0x2a625c83790965 0x1362056c01507b1))) (q (q (w 0x1f426b40b3859e 0x2ee038819a80fb 0xe7409b83690445 0x7ac04a40bd815a) (w 0x2b41ce83650322 0xda409b80bd0176 0xa0204ac0ad073a 0x2541b6808102e2)) (q (w 0x2b41b18015073a 0x66418b8436812b 0x4e41b4817503b6 0x1c41e1836d073a) (w 0x2b41b18015073a 0x25600a807d012a 0xf2c09282d503a1 0x104413282a3044a)))) (q (q (q (w 0xb9411681a5076e 0x13d205dc30b069e 0x8f205ec4e906f2 0x157404540bf85f6) (w 0x25405f8253047e 0x2a405d80bd05f6 0x13641ce8051013e 0x5404980d305c2)) (q (w 0x5403e8017077a 0x5e2ae849d09aa 0x22405d82a700a5 0x135c26a84af09a6) (w 0x5ac0a780150126 0x5e0e7839d002e 0x157400b82fb0121 0x2b402880b3012a))) (q (q (w 0x135a00ac01506da 0x136c05b83730296 0x5600a83bd04ba 0xe74026816909a1) (w 0x176400a807d002a 0x10a421d4015802a 0x5e00a81e90776 0x1362028c32d09b1)) (q (w 0xb8c26c405385f2 0x22e16884d880fb 0x63a049c32b09b1 0x5410f4095802a) (w 0x2a600a821a813f 0xc3a056c32309b1 0x5415540b7802a 0x2f600a82a88177))))))))) (q (q (q (q (q (q (q (q (w 0xcf205fc0150439 0xbfc26c40c3802a 0x3a600a818a81b3 0x1362076c0150875) (w 0x541f040f58202 0x40600a851881ff 0xeba082c015080d 0x542264107802a)) (q (w 0x44600a844a821f 0xd6a089c01508a1 0x542064115802a 0x43600a810c822f) (w 0x148208ec1f909b1 0x541664131802a 0x4d62e484d88267 0x7da09bc015073d))) (q (q (w 0x540bf4139802a 0x52e00a8446828f 0xaca0a6c01505bd 0x54238415b802a) (w 0x5a600a83da82cf 0x13620b5c0150635 0x5421a41718b2a 0x5d600a853e82e7)) (q (w 0x60a0bec01504c1 0x541fc417f802a 0x62e24f84d88307 0x107a0a2c0150289) (w 0x5406e418f802a 0x65600a826881bb 0xea0cdc0150591 0x541c4403b802a)))) (q (q (q (w 0x6ae00a843c834b 0x14ea0d6c0150a6d 0x542ad41d1802a 0x76e2c084d883af) (w 0x103a0efc01505cd 0x542d341eb802a 0x7de00a82ac83db 0x232007c015001d)) (q (w 0x5407c408d802a 0x7e611084d881f3 0x12e200ac0150311 0x13b426141898a5e) (w 0x1ee03d856c83f7 0x50a10ac12b0355 0xe410281610272 0x50e0fa83fe8273))) (q (q (w 0x10fa0fac0ad06b1 0x12d208ac115045a 0x452102c4b70266 0x23c05e411585e6) (w 0xc9c267408f8176 0x12d41bb84988177 0xddc24d40bd896e 0x12cc2d880ec8437)) (q (w 0x74e21681d2843b 0x86e262821b098d 0x74210fc0fb01fd 0x80409b422181f6) (w 0x8961f5813e8447 0x7f2114c0d90121 0xcc0b5423b8066 0x92614984d2847f))))) (q (q (q (q (w 0xd62127c05306b1 0x54c117425181b2 0x3a609680e8845f 0x94e0b183b50999) (w 0xa2410b84430221 0x95613a8114842f 0x12b425a82f303d5 0x58c25642618972)) (q (w 0x224099416384a6 0x94e24e84d309aa 0x51c1c9815902b9 0x88407d8037006a) (w 0x77a01ac085010e 0x1da01bc14f0066 0x7640854077870a 0xdc410b81ab0296))) (q (q (w 0x2bc05240858512 0x42e0f0808c814b 0x1542046c3010119 0x129c0d5414b86ca) (w 0xcd408083d70682 0x16fc0f7855882b3 0x13240c481aa82bb 0xe2c09a4189866a)) (q (w 0xcd410a413580a6 0x19c00c805683b3 0x77e29680a880cf 0x33a10ac1570a05) (w 0xcd406840cf866a 0x25619a809481a3 0x48a090c3350241 0xcd40764123866a)))) (q (q (q (w 0x99619a83dc81db 0xfca134c335084d 0xcd407f4279866a 0x40619a810081ff) (w 0x41a082c3350209 0xcd40874107866a 0x44619a8110821f 0xce2089c3350225)) (q (w 0xcd4098427b866a 0x4ce19a81328263 0x56a09bc335026d 0xcd40b9415b866a) (w 0xa0619a851682e7 0x1302027c335009d 0xcd40c142a3866a 0xa9e19a85748307))) (q (q (w 0x100a0cac3350329 0xcd40cd42a9866a 0x5be19a816e8337 0x6aa0d2c3350349) (w 0xcd40eb41ab866a 0x93619a824c83af 0x98a0f5c33503d5 0xcd40fb4263866a)) (q (w 0x3e19a800e83ef 0x94a00bc335002d 0xcd40744253866a 0x95619a825481d3) (w 0x87210fc335043d 0xcd4111421d866a 0x85e19a82168447 0x15da08ac3350229)))))) (q (q (q (q (q (w 0xcd410242ab866a 0x98619a8260840b 0x482042c3350109 0x602156c107078e) (w 0xa3c08a418185fa 0xa3e2ae8308822b 0x952157c2f30b8d 0xbd411042558516)) (q (w 0x5e17880168443 0x131c25b851f09f9 0x4da145c4ff094a 0x1ec0bb42b38376) (w 0x5de12582b480f7 0x9b6136836304dd 0x4609f80110281 0x4ea0a0c2ef016d))) (q (q (w 0xe3c2ae803101de 0x742c882570456 0xa3426b838f01e2 0x71c025801e803b) (w 0x3c403980190b3e 0x24200ec01d0a12 0xc8426b401f86c2 0xbc18280908063)) (q (w 0x1ce1448030805f 0x48a017c29f005d 0x150c1b280890686 0x3cc17b8287021e) (w 0x134c07a802b093a 0xae1b28363005e 0x3be1af83650665 0x1354129800f0229)))) (q (q (q (w 0x22408c833701de 0x135a077c4d305e6 0x135412a80f18532 0x3bc26e833309a6) (w 0xbc1af83650132 0x2aa015c1cf0056 0x5fa015c02b053a 0x12740158099090e)) (q (w 0xae2ae802f09a6 0x10c0b481610911 0xb1423740438066 0x5ca055c4bb0b26) (w 0x3be234834903d2 0x15ec16a80f30115 0x4bc10f810501fe 0x136c257802903d2))) (q (q (w 0x202079c42507aa 0x1f4045408181ce 0x3fa03ec2fd0102 0xbd407d816b01c6) (w 0x30402585708103 0x1f42d683190012 0xa3c07580810166 0xf5402d80290066)) (q (w 0x2609e838b0032 0x12ec25e812f04d1 0x136c2d2826a8097 0x20605c833e80fb) (w 0x1412045c1e10b7d 0xcc0a2405580aa 0x242e980f28167 0x18400e40098b8a))))) (q (q (q (q (w 0xb40308008803b 0x157424e8473003a 0xab2004c3d5095e 0x11cc04482930256) (w 0x1742e984d30052 0x12fc24e80190b8a 0x157403084d10012 0x71c0db4009884a)) (q (w 0x4c42a58172803b 0x36402885bc80bb 0xc002813280c3 0x160ab81d88007) (w 0x8fa05cc15704f5 0x146c0ee40c1829e 0x17205bc241016e 0xac13840e381a6))) (q (q (w 0x2160ab808481cf 0x33e06885a9019d 0x5b40f08083016d 0x96a041c5bf0b6e) (w 0x4b404140b7853e 0x36a041c2ed093a 0x4b402a40d182be 0x153c2514055894e)) (q (w 0x10740ca40db89ea 0x8b405083990b76 0x1d2075c491091e 0x78c20d4075871a) (w 0x3b40d481a30b56 0x68c13b40ed826e 0x13e0f0804e81e7 0x25609480e50129)))) (q (q (q (w 0x66a072c17909f1 0x6840cf40ff85aa 0xb6c25a8205055e 0x159c27c4105896e) (w 0x4ee00c84528267 0x53c02c811f032d 0x3ec11081c90066 0x3e00783d2823f)) (q (w 0x2842a0801b02fd 0x65c06080588037 0x77409181250052 0xa7c03b405981f6) (w 0x16c01b819880ef 0xaac0ad801301a6 0xde05081070a9a 0x5d40d880b501e5))) (q (q (w 0x110402480a9017e 0xf240e683a70a7a 0x8c41ff814307a2 0x80425a848f0ace) (w 0x1fc053404989c2 0x264059405b8102 0x3e00785ba80ff 0x872040c089006d)) (q (w 0x161c0dc40998b26 0x6ca053c29d0366 0x168c08f81cb06be 0x41c01983c70742) (w 0x135c14482f50442 0x1dc1cd80368167 0x10c0fe4037870a 0x344086404380a2))))))) (q (q (q (q (q (q (w 0x69c0df803b042e 0x133c11182010bba 0x137413a82670086 0x10842208411006e) (w 0x44c08081110a7a 0x134405980a10512 0x29c26a84d70bbe 0x924111403b895e)) (q (w 0xd8415884cf047a 0x142c136824b09ba 0xac2ef84d106fa 0xec14c81b30376) (w 0x134c08f82288087 0x41c0bf83c70742 0x10c26a827f0142 0x157421982990026))) (q (q (w 0xec1c784af0bbe 0x11bc2c9804a8077 0x163403f814a8087 0x5600a81de8097) (w 0x1462dc83ff0305 0x1fe23583ff08c1 0x2ce0f085bf0a1d 0x101205ac20b02e9)) (q (w 0x2fe25c845b0b26 0x16ec1bb82a50a81 0xd74083854d045a 0xbd40888411021e) (w 0x2cc29181308183 0x2cc06084d68167 0x14f405f84d50ab2 0x1b417a80a70226)))) (q (q (q (w 0x48a059c03b00d2 0xf4c08282c3000e 0xfb408480270112 0x12d413e83ef085a) (w 0x79c2df819d075a 0x10140ea820903c2 0x11bc22d848506f6 0x44c29e83370972)) (q (w 0x10ac1ae8107078e 0xc2c0f982f5021e 0xc9c11d8220804f 0x13540598027017f) (w 0xec031806d00d2 0xe41104027814e 0xbd404c858f0b06 0x16c41bd845a8073))) (q (q (w 0x148c0a640b38972 0xb1c11684e1091e 0xbf42df809705aa 0x2cc07d810f0856) (w 0x9c00a81e10072 0x135417a81130a7a 0x18c0368069014e 0x2d200ac3850076)) (q (w 0x704154402784ea 0x12e425e845b090a 0x13740138488812f 0x2ce26b81010882) (w 0x3060e0802708d5 0x158400a80b3012d 0x1b405384d505ea 0x56a00ac03b00c6))))) (q (q (q (q (w 0x158c1e080a1006a 0x18c00a84b3091a 0xec05384d500da 0xe140fc801585ea) (w 0x120c1fd4035853a 0x115c236848f092a 0x4c415485b8814f 0x115412180ee8167)) (q (w 0x2cc29181c108d2 0x144c14040a7814e 0x29c24980d18a06 0x1a40368063014f) (w 0xd62be80350076 0x5401a80d9016d 0xd41288508806b 0xd600a80930aba))) (q (q (w 0x58414083550185 0x2de08084410416 0x24c2ae824f0069 0x62a01ac4d1002a) (w 0x29c00a80ad0aba 0x14c4034806d00c6 0x24e2be80350076 0x24e049801500ed)) (q (w 0x40422080c10165 0x141c1838130814f 0x2cc05380d08167 0x1a40368063012e) (w 0xd426a803b0126 0x24e01a85610afa 0x24c029855d03e9 0x47424540a7802a)))) (q (q (q (w 0x2ce24b84570432 0x534013811d09cd 0x2cc08084410182 0x138a013c1130a7a) (w 0x124c2818139023a 0x1b40318097004e 0x4041f883a10882 0x15742e98113020e)) (q (w 0x25c2ae80268167 0x4e403084e2804f 0x110401384930a06 0x40404b83f10742) (w 0x18c2ef8113020e 0x29c01d80b300da 0xd426a80930716 0xd426a8291002a))) (q (q (w 0x9e29c801589a2 0x82c028804b06a1 0xe8407d85b90b06 0xfa42b24035820e) (w 0x44c29e80a903fe 0xd602180350097 0xd4021c57b02e1 0x1a400a838f0aba)) (q (w 0x9c2e9803b00c6 0x1a4149850e806b 0xb5c05540518076 0x12f424284bb0416) (w 0x50411b81dc80c3 0x120427c8505025e 0xfdc28a83fd078e 0x24c14980488127)))))) (q (q (q (q (q (w 0x18407d825d0542 0x2a2030c24b0ba6 0x1441258061088a 0x18c0138035002a) (w 0x54021803b00d2 0x11b408b8474806b 0x4fc05882768087 0x1fc0b080b5037a)) (q (w 0x137402181e50912 0x60422281370346 0x44c1f8825d0542 0x40422081070742) (w 0x5402584af01f6 0xec031806d00d2 0x10e01a80270ba6 0x13e2025c2930969))) (q (q (w 0xa840c082930092 0x12c07d806304ba 0xd4013803b002a 0x14c0b840278086) (w 0xbc00a8035004e 0x1740c88016804f 0x164c04c812f064e 0xe3c01d846f0976)) (q (w 0x8c200bc015009a 0x27c10182210036 0x5c05f80390152 0x44c083853d0a9a) (w 0x1a414c85d309aa 0x13401d806300da 0x13541488027002a 0x38c2344017804e)))) (q (q (q (w 0x28400d82e50692 0x6e083854d0262 0x5414c801703b5 0xaa40dd85ce802f) (w 0xd62e984bd090a 0xddc08a80d30a91 0x51c09980a10a82 0x13541c7803501f6)) (q (w 0xec03180150532 0x43c1ae81070a9a 0xd601380170ba6 0x12f424285930501) (w 0x82c12c81748073 0x34c2dc858300f6 0x15341c785410036 0xe40808441020e))) (q (q (w 0xa0427c401b8ba6 0x135400d848f0a1e 0x1a400a82990ba6 0x5c01d806300da) (w 0x6ec0d9401b804e 0x6c09a8445026e 0x5414c85d3006a 0xa4400b803b00c6)) (q (w 0x1344017802709aa 0x5e192855e802b 0xf1c08f836700b1 0xe4425781070742) (w 0x6e03885d30a62 0x6c257803709a9 0x5c29880710ba6 0xa14136401b802a))))) (q (q (q (q (w 0xe44038802b004f 0x13540388080805f 0xbc29884af09a6 0x174c00a83910036) (w 0x6c19080148037 0x157400a849c8037 0x135408f84ae802b 0xbd408383c70742)) (q (w 0xa7c19280e6805f 0xe4402d8026806b 0x6c00a803500e2 0x1da013c0150642) (w 0xe4400d8027005e 0x332017c01500e2 0x117c26e84d50376 0x6cc0dc8031095e))) (q (q (w 0xa7c01381c5005e 0x7d200dc0150036 0x7c073402781b2 0x1cc26a855d003f) (w 0x5400d82870492 0x12e200ac55d093a 0x5425684bb0a9e 0xa0c09d845c8037)) (q (w 0x151426682bd0846 0x12b426284c30992 0x562017c5d3002a 0x5400d854f042a) (w 0xbc28485d30232 0x12fa00dc4db002e 0x74235402f802a 0x4b42e984f903da)))) (q (q (q (w 0x6ac0048162803b 0x12d40f6829308b6 0x9240d54035802a 0x174c00e803502ae) (w 0x4b400d8295002e 0xa4033401d805e 0x5ac09180298066 0x102c11c823301f6)) (q (w 0x93406a83e30752 0x14d406e8129024e 0xf5c0ab81190356 0x41c1e3854d0202) (w 0x98c149810f06ba 0xadc149810107ae 0x13bc28284f702ae 0xa8400e84bb0996))) (q (q (w 0x97408c80170036 0x13a00bc0150ba6 0x6e1c180650426 0x62200ec4bf025a) (w 0x7425f812d0a9e 0x5c29c85d3002a 0x5e00b81c3064a 0x4b4257859909b9)) (q (w 0x174c08083d7005e 0x5e26d8249002e 0x59c172800d0149 0xa74073400d896a) (w 0x49c006401d864a 0x98406f82bb012a 0xf5c00a84ad0972 0x1424083854d0202)))))))) (q (q (q (q (q (q (w 0x314091400d8ba6 0xd617e8107078e 0xe6044803783de 0x12a41d884f90902) (w 0x174c07d810107ae 0x5ac014847c8077 0x55c0028123034a 0x12fc01d850308ca)) (q (w 0x3ec00e8119002a 0x41c1e3825d001a 0x162e980170a12 0x14006c0530205) (w 0xd2002c0170232 0x92c04482a303c2 0x131426180fb0a72 0x5c0028015095a))) (q (q (w 0x784135401d8ba6 0x12f412584b104f2 0x1429c85d30966 0xdc2404029802e) (w 0x13e404481dd0256 0x10e07d8107078e 0xfe26f80b7007d 0xf5c100810b04f1)) (q (w 0xd2024c1010882 0xbf401f8049030a 0xe5c09183a50042 0x49c0b58011018e) (w 0x5e406a80d7024a 0x10c29a859902ae 0x14e401480fb0496 0x141c38119003a)))) (q (q (q (w 0xe841e3810107ae 0x342e98017020e 0x232008c0170232 0xf2429e83d70882) (w 0xb64079401d87a2 0x5bc13281ad035e 0x4fc064809b0766 0x55c10082fd003a)) (q (w 0x13a427c84e101f6 0xa4c0bb84b5098a 0xa8412e80150a72 0x4400b8005070e) (w 0xc8400b8119001a 0x149c2404005800a 0x46400f400d8a6a 0x8ba002c0050536))) (q (q (w 0x7ac15d8095024e 0x5e08c80908023 0x89200ec0db09ed 0xe8408083d701d2) (w 0x3ec00282f5020e 0xeac07e81d2803f 0x32c0578003013a 0x9141a08127019e)) (q (w 0x12e413080890486 0x9f405e84b7095a 0xf5c08c8015096a 0xd74083854d0202) (w 0x14298810f0856 0xa942dd400385ea 0x131c21c821b0a82 0x8608c84c50992))))) (q (q (q (q (w 0x3ec279803908f5 0x1417a85310006 0x13ec2a783b109fa 0xc010810107ae) (w 0x43c1ae81110822 0xbd429881070a9a 0x772014c015000a 0x51c0448541030e)) (q (w 0x84201ac0fb05ea 0x9cc000856f0176 0xdfc0478079010e 0x37c0f580950196) (w 0x13d406d801d0a22 0x53c0a88153006a 0xa40508221028e 0x5400180fb0042))) (q (q (w 0x40421083d70232 0xd7408383c70a9a 0x14c40888411021e 0xe19b800505ea) (w 0x153400a80210959 0x1044087835d020e 0x1417a85310222 0x63401e80ce803b)) (q (w 0x12dc25c84bd0112 0x15340808421096a 0x1417a8531020e 0xa2a010c003003a) (w 0x46400a84fb0076 0xbd4298810107ae 0x84001801d000a 0x28401a80e48053)))) (q (q (q (w 0x8401480fb05ea 0x15341e3801d0006 0x1417a8531020e 0xc9c10680f88007) (w 0x13ec06f81d6803b 0x15342f080ca8043 0x522014c0a1020e 0x124c280817b0012)) (q (w 0x5640aa80210052 0x158408083d70232 0x4427d402985ea 0x10ac07d810107ae) (w 0x4617a8561021e 0x2ec01280ff0689 0x2c13980010726 0x1e41cb808f010e))) (q (q (w 0x25429580cb0a66 0x40421083d701be 0x88405081070a9a 0x51c0a98151029e) (w 0x135c005c0fb05ea 0xc2c1bf80118022 0xcdc2b082350052 0x135c2a7800a804b)) (q (w 0x4041eb81190042 0x2e1c182f50ac2 0xe0c005830b0021 0x5419b802f004a) (w 0x142b08003046a 0x12a427f400b895e 0x8617a801189f6 0xc0fd815d0019)))))) (q (q (q (q (q (w 0x3ec0508179044e 0x2c0178021002a 0x1417a8561095e 0x83c0f8806a8007) (w 0x139c00180550902 0x32c03c80870002 0x140c04a852b0762 0x16240bc815102a6)) (q (w 0x840508221028e 0x12bc07d800b005e 0x4041eb8119002a 0x158408383a10a9a) (w 0x28c001c2f5000a 0x3603984d48017 0xbc26b854f09b5 0x135a005c00b0043))) (q (q (w 0xbc00884dd010a 0xc010830b0016 0xe2ef8005095e 0x1732005c21300e9) (w 0x4625a81650112 0x440ee800908b1 0x6ac0be83370232 0x161408383c7025a)) (q (w 0x5ec06b80d50006 0x116a008c047005e 0x46404140098012 0x16140be80110012) (w 0x26017812d0006 0x81c04e80ed0229 0x3dc1cc8247000e 0x121405e82050046)))) (q (q (q (w 0x48418184b704fa 0x464288808903ba 0x6ac00182a1000a 0xd7408383c7025a) (w 0x3540888411021e 0x172003c17b01ae 0xa9c00382970116 0x4b41c083370012)) (q (w 0x161408083d7002a 0xbc0bd80d30006 0x1c056818a800f 0x1413f84db0232) (w 0x84c0378458800f 0xa8408c80eb03ba 0x104408383c7066e 0x6c24440098222))) (q (q (w 0x63c0a88009015a 0x4b40d5817d095e 0x3542c2810107ae 0x14003817b01ae) (w 0x1182004c02f0006 0x514000848b0016 0x21c0638079003a 0x9c08383c703ba)) (q (w 0x24257818f02a2 0x6ac1eb80d501ae 0x1614080817b02fa 0x4b40018119000e) (w 0x14003800d005e 0x224007400189b6 0x131c26284390142 0x43c088841106ba))))) (q (q (q (q (w 0xf1c1cd81dc800f 0x12bc0018585020e 0xd401b847a8013 0x41c1e3854d0112) (w 0x15a005c12b01f6 0x14cc02f8013005a 0x51c01981870a22 0x2c279847903a2)) (q (w 0x3ec00380090256 0x153419b8005002a 0xc2578585020e 0xcec00080a30002) (w 0x1e00080030542 0xcec00380050569 0x600080030542 0x400f815709b9))) (q (q (w 0x2600084dc800f 0x51c08d84870555 0x41c2a6829909aa 0x4041eb859902ae) (w 0x142e980030012 0x1415a802f095e 0x12bc00382288013 0x2414b8119005e)) (q (w 0x24150833b0006 0xa4426340078006 0x2e00a8007000a 0x140038291096d) (w 0x15e404580b8801b 0x3414884ff09fa 0x400280150016 0x5a000c0070012)))) (q (q (q (w 0x406c8003052e 0xa84004833b0012 0x62ae849d0006 0x104000400381ea) (w 0x1e0228000800b 0x1272000c4250001 0xe17982f70006 0x160c9800509b9)) (q (w 0x40da81930565 0x626880070032 0x133c1118005026d 0x1601584d1000e) (w 0x6ec0e080f10365 0x1344000845f000a 0x59c01e81f68003 0x97c121845f01c2))) (w 0xc000803100fa 0x73c2e284d30526 0xaba 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2577451 : (runProg 5 (evenMask 217) (s2577451,get4 s2577451 0) p2577451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h23 h39 h43 h61 h67 h69 h73 h79 h95 h97 h99 h101 h103 h113
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u107 := (R u97 (R Z4082 u43 43) 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u111 := (R u127 (R u107 (R u103 Z2425 103) 107) 127)
  have good : Claims4 f s2577451 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2332,Z3774,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2802 u102 102) u114 114),Z3939,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1274,(R u127 (R u107 Z3056 107) 127),Z4163,Z1274⟩,⟨(R u63 (R u23 Z1568 23) 63),(R u127 Z3292 127),(R u63 (R u23 Z1568 23) 63),(R u63 (R u23 Z1568 23) 63)⟩⟩,⟨⟨(R u1 Z417 1),(R Z2461 u16 16),Z3826,(R u1 Z417 1)⟩,⟨(R u23 Z1038 23),Z2859,Z4041,(R u23 Z1038 23)⟩,⟨Z1366,Z3122,Z1366,Z1366⟩,⟨(R u34 Z1802 34),Z3339,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩,⟨⟨(R u79 Z647 79),Z2647,Z3873,(R u79 Z647 79)⟩,⟨(R u82 Z1119 82),Z2921,Z4069,(R u82 Z1119 82)⟩,⟨(R Z1470 u61 61),Z3209,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2031,Z3574,Z2031,Z2031⟩⟩,⟨⟨(R u79 Z805 79),Z2710,Z3908,(R u79 Z805 79)⟩,⟨(R u23 Z1192 23),Z2992,Z4127,(R u23 Z1192 23)⟩,⟨Z1510,(R u127 Z3253 127),Z1510,Z1510⟩,⟨Z2223,Z3620,Z2223,Z2223⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z2344,Z3792,(R (R (R Z191 u66 66) u67 67) u100 100)⟩,⟨(R u23 Z935 23),(R u63 Z2808 63),(R u97 Z3948 97),(R u23 Z935 23)⟩,⟨(R u18 Z1297 18),(R u127 (R u107 Z3063 107) 127),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1628,(R u127 Z3296 127),Z1628,Z1628⟩⟩,⟨⟨Z512,(R Z2485 u111 111),Z3835,Z512⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),Z2881,Z4048,(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨Z1399,(R u127 Z3154 127),Z1399,Z1399⟩,⟨(R u34 Z1906 34),Z3488,(R u34 Z1906 34),(R u34 Z1906 34)⟩⟩,⟨⟨(R Z695 u16 16),Z2665,Z3881,(R Z695 u16 16)⟩,⟨(R u23 Z1133 23),(R Z2935 u61 61),Z4075,(R u23 Z1133 23)⟩,⟨(R Z1496 u95 95),Z3227,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2057,Z3589,Z2057,Z2057⟩⟩,⟨⟨(R u79 Z809 79),(R Z2726 u61 61),Z3916,(R u79 Z809 79)⟩,⟨Z1223,(R (R Z3016 u106 106) u114 114),Z4135,Z1223⟩,⟨Z1528,Z3264,Z1528,Z1528⟩,⟨Z2242,Z3639,Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z2365,Z3803,(R u1 Z211 1)⟩,⟨(R u82 Z1000 82),(R u63 (R u23 Z2821 23) 63),Z3956,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z3106,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1646,(R u127 Z3300 127),Z1646,Z1646⟩⟩,⟨⟨Z565,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3849,Z565⟩,⟨(R u18 Z1083 18),Z2897,Z4055,(R u18 Z1083 18)⟩,⟨Z1432,(R u127 Z3164 127),Z1432,Z1432⟩,⟨(R u34 Z1924 34),Z3496,(R u34 Z1924 34),(R u34 Z1924 34)⟩⟩,⟨⟨(R u79 Z752 79),Z2680,Z3885,(R u79 Z752 79)⟩,⟨(R u23 Z1155 23),(R (R Z2962 u105 105) u113 113),(R u97 Z4086 97),(R u23 Z1155 23)⟩,⟨Z1501,(R u63 Z3235 63),Z1501,Z1501⟩,⟨(R (R Z2086 u33 33) u43 43),Z3595,(R (R Z2086 u33 33) u43 43),(R (R Z2086 u33 33) u43 43)⟩⟩,⟨⟨(R u79 Z813 79),(R (R Z2752 u101 101) u113 113),Z3925,(R u79 Z813 79)⟩,⟨Z1228,(R u63 Z3025 63),Z4140,Z1228⟩,⟨Z1539,(R u63 Z3268 63),Z1539,Z1539⟩,⟨Z2268,Z3739,Z2268,Z2268⟩⟩⟩,⟨⟨⟨(R u103 (R u79 Z335 79) 103),(R u63 Z2385 63),Z3813,(R u103 (R u79 Z335 79) 103)⟩,⟨Z1023,(R u127 (R u103 Z2840 103) 127),Z4034,Z1023⟩,⟨Z1341,Z3117,Z1341,Z1341⟩,⟨(R Z1656 u95 95),Z3328,(R Z1656 u95 95),(R Z1656 u95 95)⟩⟩,⟨⟨Z628,Z2616,Z3861,Z628⟩,⟨(R u82 Z1107 82),Z2907,Z4061,(R u82 Z1107 82)⟩,⟨Z1439,(R Z3198 u61 61),Z1439,Z1439⟩,⟨(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u111 111),Z3539,(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u111 111),(R (R u103 (R (R Z2010 u99 99) u101 101) 103) u111 111)⟩⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R (R Z2697 u100 100) u114 114),Z3901,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R u23 Z1188 23),Z2971,(R u97 Z4098 97),(R u23 Z1188 23)⟩,⟨Z1506,(R u63 Z3246 63),Z1506,Z1506⟩,⟨(R u34 Z2134 34),Z3615,(R u34 Z2134 34),(R u34 Z2134 34)⟩⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2779 u50 50),Z3934,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1245,(R u127 Z3045 127),Z4157,Z1245⟩,⟨(R u63 Z1557 63),(R u63 Z3272 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2323 u101 101) u105 105) u111 111),Z3762,(R (R (R Z2323 u101 101) u105 105) u111 111),(R (R (R Z2323 u101 101) u105 105) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z2333,Z3786,(R u1 Z100 1)⟩,⟨Z917,(R (R Z2804 u102 102) u114 114),Z3944,Z917⟩,⟨(R (R Z1282 u73 73) u81 81),(R u127 Z3057 127),Z4164,(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 (R u23 Z1571 23) 63),(R u127 Z3293 127),(R u63 (R u23 Z1571 23) 63),(R u63 (R u23 Z1571 23) 63)⟩⟩,⟨⟨(R u1 Z420 1),Z2472,Z3829,(R u1 Z420 1)⟩,⟨(R u23 Z1039 23),Z2870,Z4044,(R u23 Z1039 23)⟩,⟨Z1367,(R u127 Z3151 127),Z1367,Z1367⟩,⟨(R u34 Z1810 34),Z3341,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩,⟨⟨(R u79 Z648 79),Z2652,Z3874,(R u79 Z648 79)⟩,⟨(R u82 Z1120 82),Z2922,Z4070,(R u82 Z1120 82)⟩,⟨(R Z1471 u61 61),Z3221,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u103 Z2045 103),Z3575,(R u103 Z2045 103),(R u103 Z2045 103)⟩⟩,⟨⟨(R u79 Z806 79),(R Z2721 u61 61),Z3909,(R u79 Z806 79)⟩,⟨Z1197,Z2995,Z4129,Z1197⟩,⟨Z1516,(R u127 Z3254 127),Z1516,Z1516⟩,⟨Z2235,Z3633,Z2235,Z2235⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z2345,Z3794,(R u1 Z205 1)⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R u63 Z2811 63),Z3951,(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R u18 Z1303 18),Z3071,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z1629 u16 16),(R u127 Z3297 127),(R Z1629 u16 16),(R Z1629 u16 16)⟩⟩,⟨⟨Z515,(R Z2486 u111 111),Z3837,Z515⟩,⟨(R (R (R Z1075 u69 69) u81 81) u87 87),Z2883,Z4049,(R (R (R Z1075 u69 69) u81 81) u87 87)⟩,⟨Z1400,(R u127 Z3161 127),Z1400,Z1400⟩,⟨(R u34 Z1911 34),Z3489,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z705,(R Z2671 u50 50),Z3882,Z705⟩,⟨(R u23 Z1151 23),(R Z2938 u61 61),Z4077,(R u23 Z1151 23)⟩,⟨(R Z1497 u95 95),Z3229,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2063 u100 100) u102 102),Z3591,(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩⟩,⟨⟨(R u79 Z810 79),(R (R Z2747 u101 101) u113 113),Z3917,(R u79 Z810 79)⟩,⟨Z1225,Z3018,Z4136,Z1225⟩,⟨Z1530,(R u63 Z3265 63),Z1530,Z1530⟩,⟨(R u107 Z2255 107),Z3641,(R u107 Z2255 107),(R u107 Z2255 107)⟩⟩⟩,⟨⟨⟨Z300,Z2371,Z3806,Z300⟩,⟨(R u82 Z1007 82),(R u63 (R u23 Z2824 23) 63),Z3957,(R u82 Z1007 82)⟩,⟨(R u82 Z1323 82),Z3111,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1649,Z3317,Z1649,Z1649⟩⟩,⟨⟨Z618,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3854,Z618⟩,⟨(R u18 Z1089 18),Z2898,Z4056,(R u18 Z1089 18)⟩,⟨Z1433,(R u127 Z3165 127),Z1433,Z1433⟩,⟨(R (R u103 (R (R Z2005 u99 99) u101 101) 103) u111 111),Z3517,(R (R u103 (R (R Z2005 u99 99) u101 101) 103) u111 111),(R (R u103 (R (R Z2005 u99 99) u101 101) 103) u111 111)⟩⟩,⟨⟨(R u79 Z755 79),Z2682,Z3886,(R u79 Z755 79)⟩,⟨Z1182,(R (R Z2964 u105 105) u113 113),(R u97 Z4092 97),Z1182⟩,⟨Z1502,(R u63 Z3236 63),Z1502,Z1502⟩,⟨(R u34 Z2125 34),Z3596,(R u34 Z2125 34),(R u34 Z2125 34)⟩⟩,⟨⟨Z817,Z2753,(R u97 Z3927 97),Z817⟩,⟨Z1235,(R u63 Z3029 63),Z4153,Z1235⟩,⟨Z1540,(R u63 Z3269 63),Z1540,Z1540⟩,⟨Z2276,Z3756,Z2276,Z2276⟩⟩⟩,⟨⟨⟨Z363,(R Z2458 u16 16),Z3816,Z363⟩,⟨(R u23 Z1025 23),(R u127 Z2843 127),Z4035,(R u23 Z1025 23)⟩,⟨Z1343,Z3118,Z1343,Z1343⟩,⟨(R Z1657 u95 95),Z3333,(R Z1657 u95 95),(R Z1657 u95 95)⟩⟩,⟨⟨Z637,Z2620,Z3864,Z637⟩,⟨(R u82 Z1109 82),Z2910,Z4063,(R u82 Z1109 82)⟩,⟨Z1444,(R Z3199 u61 61),Z1444,Z1444⟩,⟨Z2011,Z3540,Z2011,Z2011⟩⟩,⟨⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R (R Z2699 u100 100) u114 114),Z3902,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨(R u23 Z1189 23),Z2978,(R u97 Z4100 97),(R u23 Z1189 23)⟩,⟨Z1507,(R u63 (R Z3247 u61 61) 63),Z1507,Z1507⟩,⟨(R (R u107 (R (R Z2217 u99 99) u105 105) 107) u111 111),Z3616,(R (R u107 (R (R Z2217 u99 99) u105 105) 107) u111 111),(R (R u107 (R (R Z2217 u99 99) u105 105) 107) u111 111)⟩⟩,⟨⟨(R u82 Z906 82),Z2781,Z3935,(R u82 Z906 82)⟩,⟨Z1248,(R u127 Z3049 127),Z4158,Z1248⟩,⟨(R u63 Z1560 63),(R u63 Z3273 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2325 u105 105) u111 111),Z3763,(R (R Z2325 u105 105) u111 111),(R (R Z2325 u105 105) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z2339,Z3787,(R u1 Z101 1)⟩,⟨(R u23 Z922 23),(R (R Z2805 u102 102) u114 114),Z3945,(R u23 Z922 23)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u127 (R u107 Z3061 107) 127),Z4167,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1606,(R u127 Z3294 127),Z1606,Z1606⟩⟩,⟨⟨(R u1 Z424 1),Z2476,Z3830,(R u1 Z424 1)⟩,⟨(R Z1048 u17 17),Z2872,Z4045,(R Z1048 u17 17)⟩,⟨Z1394,(R u127 Z3152 127),Z1394,Z1394⟩,⟨(R u34 Z1811 34),Z3441,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩,⟨⟨(R u79 Z660 79),Z2654,Z3875,(R u79 Z660 79)⟩,⟨Z1126,(R Z2933 u61 61),Z4073,Z1126⟩,⟨(R Z1473 u61 61),Z3225,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u103 Z2046 103),Z3577,(R u103 Z2046 103),(R u103 Z2046 103)⟩⟩,⟨⟨(R u79 Z807 79),(R Z2722 u61 61),Z3912,(R u79 Z807 79)⟩,⟨Z1200,Z3004,Z4131,Z1200⟩,⟨Z1525,(R u127 Z3257 127),Z1525,Z1525⟩,⟨Z2236,Z3635,Z2236,Z2236⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z2358,Z3799,(R u1 Z206 1)⟩,⟨(R u18 Z983 18),(R u63 (R u23 Z2815 23) 63),Z3952,(R u18 Z983 18)⟩,⟨(R u18 Z1306 18),Z3094,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z1630 u16 16),(R u127 Z3298 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z2499,Z3847,(R u107 (R u79 Z545 79) 107)⟩,⟨Z1076,Z2884,Z4050,Z1076⟩,⟨Z1401,(R u127 Z3162 127),Z1401,Z1401⟩,⟨(R u34 Z1916 34),Z3493,(R u34 Z1916 34),(R u34 Z1916 34)⟩⟩,⟨⟨Z712,(R Z2673 u50 50),Z3883,Z712⟩,⟨(R u23 Z1153 23),(R (R Z2959 u105 105) u113 113),Z4078,(R u23 Z1153 23)⟩,⟨(R Z1499 u95 95),(R u63 Z3233 63),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2070,Z3593,Z2070,Z2070⟩⟩,⟨⟨(R u79 Z811 79),(R (R Z2749 u101 101) u113 113),Z3918,(R u79 Z811 79)⟩,⟨Z1226,(R u63 Z3019 63),Z4137,Z1226⟩,⟨Z1533,(R u63 Z3266 63),Z1533,Z1533⟩,⟨(R u107 Z2256 107),Z3644,(R u107 Z2256 107),(R u107 Z2256 107)⟩⟩⟩,⟨⟨⟨(R u23 Z303 23),(R (R Z2377 u102 102) u106 106),Z3809,(R u23 Z303 23)⟩,⟨(R u82 Z1009 82),(R u127 Z2834 127),Z3959,(R u82 Z1009 82)⟩,⟨(R u82 Z1325 82),Z3112,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R Z1654 u95 95),Z3318,(R Z1654 u95 95),(R Z1654 u95 95)⟩⟩,⟨⟨Z624,Z2594,Z3858,Z624⟩,⟨(R u18 Z1095 18),Z2904,Z4059,(R u18 Z1095 18)⟩,⟨Z1437,(R u127 Z3166 127),Z1437,Z1437⟩,⟨(R (R u103 (R (R Z2006 u99 99) u101 101) 103) u111 111),Z3536,(R (R u103 (R (R Z2006 u99 99) u101 101) 103) u111 111),(R (R u103 (R (R Z2006 u99 99) u101 101) 103) u111 111)⟩⟩,⟨⟨(R u79 Z761 79),Z2691,Z3895,(R u79 Z761 79)⟩,⟨(R u23 Z1184 23),Z2965,(R u97 Z4094 97),(R u23 Z1184 23)⟩,⟨Z1503,(R u63 Z3242 63),Z1503,Z1503⟩,⟨(R u34 Z2128 34),Z3602,(R u34 Z2128 34),(R u34 Z2128 34)⟩⟩,⟨⟨Z818,Z2755,Z3930,Z818⟩,⟨Z1236,(R u63 Z3031 63),Z4154,Z1236⟩,⟨Z1541,(R u63 Z3270 63),Z1541,Z1541⟩,⟨(R Z2299 u61 61),Z3758,(R Z2299 u61 61),(R Z2299 u61 61)⟩⟩⟩,⟨⟨⟨Z400,(R Z2459 u16 16),Z3817,Z400⟩,⟨(R u23 Z1027 23),(R u127 (R u103 Z2846 103) 127),(R u97 Z4037 97),(R u23 Z1027 23)⟩,⟨Z1363,Z3119,Z1363,Z1363⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3335,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z638,(R (R Z2641 u99 99) u113 113),Z3866,Z638⟩,⟨(R u82 Z1113 82),Z2911,Z4064,(R u82 Z1113 82)⟩,⟨Z1447,(R Z3200 u61 61),Z1447,Z1447⟩,⟨Z2026,Z3543,Z2026,Z2026⟩⟩,⟨⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z2700,Z3903,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨(R u23 Z1190 23),(R Z2989 u50 50),(R u97 Z4102 97),(R u23 Z1190 23)⟩,⟨Z1508,(R u127 Z3249 127),Z1508,Z1508⟩,⟨(R (R u107 (R Z2219 u105 105) 107) u111 111),Z3618,(R (R u107 (R Z2219 u105 105) 107) u111 111),(R (R u107 (R Z2219 u105 105) 107) u111 111)⟩⟩,⟨⟨(R u82 Z907 82),Z2788,Z3936,(R u82 Z907 82)⟩,⟨Z1251,(R u127 (R u107 Z3050 107) 127),Z4160,Z1251⟩,⟨(R u63 (R u23 Z1562 23) 63),(R u63 Z3274 63),(R u63 (R u23 Z1562 23) 63),(R u63 (R u23 Z1562 23) 63)⟩,⟨(R (R (R Z2328 u101 101) u105 105) u111 111),Z3764,(R (R (R Z2328 u101 101) u105 105) u111 111),(R (R (R Z2328 u101 101) u105 105) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z2342,Z3789,(R u1 Z103 1)⟩,⟨(R u23 Z934 23),Z2806,Z3946,(R u23 Z934 23)⟩,⟨(R (R Z1287 u73 73) u81 81),(R u127 Z3062 127),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩,⟨Z1617,(R u127 Z3295 127),Z1617,Z1617⟩⟩,⟨⟨(R u1 Z426 1),(R Z2484 u111 111),Z3832,(R u1 Z426 1)⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),Z2877,Z4046,(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨Z1395,(R u127 Z3153 127),Z1395,Z1395⟩,⟨Z1860,Z3456,Z1860,Z1860⟩⟩,⟨⟨Z671,Z2655,Z3880,Z671⟩,⟨(R u23 Z1130 23),(R Z2934 u61 61),Z4074,(R u23 Z1130 23)⟩,⟨(R Z1495 u95 95),Z3226,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u103 Z2047 103),Z3579,(R u103 Z2047 103),(R u103 Z2047 103)⟩⟩,⟨⟨(R u79 Z808 79),(R Z2724 u61 61),Z3914,(R u79 Z808 79)⟩,⟨Z1222,(R (R Z3015 u106 106) u114 114),Z4132,Z1222⟩,⟨Z1527,(R u127 (R (R Z3263 u95 95) u111 111) 127),Z1527,Z1527⟩,⟨Z2241,Z3637,Z2241,Z2241⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2359,Z3800,(R u1 Z207 1)⟩,⟨(R u18 Z985 18),(R u63 Z2817 63),Z3955,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),Z3096,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z1631 u16 16),(R u127 Z3299 127),(R Z1631 u16 16),(R Z1631 u16 16)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3848,(R u107 (R u79 Z557 79) 107)⟩,⟨(R u18 Z1081 18),Z2895,(R u97 Z4052 97),(R u18 Z1081 18)⟩,⟨Z1404,(R u127 Z3163 127),Z1404,Z1404⟩,⟨(R u34 Z1917 34),Z3495,(R u34 Z1917 34),(R u34 Z1917 34)⟩⟩,⟨⟨(R u79 Z751 79),Z2678,Z3884,(R u79 Z751 79)⟩,⟨(R u23 Z1154 23),(R Z2961 u105 105),(R u97 Z4084 97),(R u23 Z1154 23)⟩,⟨Z1500,(R u63 Z3234 63),Z1500,Z1500⟩,⟨Z2074,Z3594,Z2074,Z2074⟩⟩,⟨⟨(R u79 Z812 79),(R (R Z2751 u101 101) u113 113),Z3924,(R u79 Z812 79)⟩,⟨Z1227,(R u63 Z3023 63),Z4139,Z1227⟩,⟨Z1536,(R u63 Z3267 63),Z1536,Z1536⟩,⟨(R u107 Z2259 107),Z3703,(R u107 Z2259 107),(R u107 Z2259 107)⟩⟩⟩,⟨⟨⟨(R u23 Z306 23),(R (R Z2381 u102 102) u106 106),Z3810,(R u23 Z306 23)⟩,⟨(R u82 Z1011 82),(R u127 Z2837 127),Z3960,(R u82 Z1011 82)⟩,⟨(R u82 Z1332 82),Z3113,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R Z1655 u95 95),Z3325,(R Z1655 u95 95),(R Z1655 u95 95)⟩⟩,⟨⟨Z626,Z2601,Z3860,Z626⟩,⟨(R u82 Z1103 82),Z2906,Z4060,(R u82 Z1103 82)⟩,⟨Z1438,Z3177,Z1438,Z1438⟩,⟨(R (R u103 (R Z2009 u99 99) 103) u111 111),Z3538,(R (R u103 (R Z2009 u99 99) 103) u111 111),(R (R u103 (R Z2009 u99 99) 103) u111 111)⟩⟩,⟨⟨(R (R u79 Z772 79) u111 111),(R (R Z2696 u100 100) u114 114),Z3896,(R (R u79 Z772 79) u111 111)⟩,⟨(R u23 Z1187 23),Z2966,(R u97 Z4096 97),(R u23 Z1187 23)⟩,⟨Z1504,(R u63 Z3244 63),Z1504,Z1504⟩,⟨(R u34 Z2131 34),Z3614,(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨Z822,(R Z2776 u50 50),Z3931,Z822⟩,⟨Z1239,(R u63 Z3036 63),Z4156,Z1239⟩,⟨Z1551,(R u63 Z3271 63),Z1551,Z1551⟩,⟨(R Z2300 u61 61),Z3760,(R Z2300 u61 61),(R Z2300 u61 61)⟩⟩⟩,⟨⟨⟨Z403,(R Z2460 u16 16),Z3823,Z403⟩,⟨Z1032,(R u127 (R u103 Z2849 103) 127),Z4040,Z1032⟩,⟨Z1364,Z3120,Z1364,Z1364⟩,⟨(R (R (R Z1768 u33 33) u39 39) u43 43),Z3337,(R (R (R Z1768 u33 33) u39 39) u43 43),(R (R (R Z1768 u33 33) u39 39) u43 43)⟩⟩,⟨⟨(R Z640 u15 15),(R (R Z2646 u99 99) u113 113),Z3868,(R Z640 u15 15)⟩,⟨(R u82 Z1115 82),Z2912,(R u97 Z4066 97),(R u82 Z1115 82)⟩,⟨(R Z1469 u61 61),(R Z3201 u61 61),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2028,Z3572,Z2028,Z2028⟩⟩,⟨⟨(R u79 Z804 79),Z2707,(R u97 Z3905 97),(R u79 Z804 79)⟩,⟨(R u23 Z1191 23),(R Z2991 u50 50),Z4124,(R u23 Z1191 23)⟩,⟨Z1509,(R u127 Z3250 127),Z1509,Z1509⟩,⟨(R (R u107 (R (R Z2222 u99 99) u105 105) 107) u111 111),Z3619,(R (R u107 (R (R Z2222 u99 99) u105 105) 107) u111 111),(R (R u107 (R (R Z2222 u99 99) u105 105) 107) u111 111)⟩⟩,⟨⟨(R u82 Z910 82),Z2794,Z3938,(R u82 Z910 82)⟩,⟨Z1268,(R u127 Z3055 127),Z4161,Z1268⟩,⟨(R u63 Z1566 63),(R u127 Z3291 127),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2329,Z3765,Z2329,Z2329⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2577451 ok2577451)
