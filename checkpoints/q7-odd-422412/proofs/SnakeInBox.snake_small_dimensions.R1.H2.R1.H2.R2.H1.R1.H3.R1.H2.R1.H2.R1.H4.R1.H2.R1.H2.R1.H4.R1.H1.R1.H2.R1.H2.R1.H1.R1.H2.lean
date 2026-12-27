import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2570691 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 983141) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 91277957943850287122169894) (lf 118761685926038) (lf 3440975)) (node (lf 5570224147) (lf 93696104730989123407855654) (lf 106994141352965631956762658) (lf 3359103)) (node (lf 120409073868947) (lf 12617973936) (lf 7449927727) (lf 10469965852)) (node (lf 127005875364007) (lf 14832738445) (lf 14020088513050138345532) (lf 117660227125306))) (node (node (node (lf 11208351879) (lf 16241361010) (lf 11208351879) (lf 11208351879)) (lf 62125695688721) (lf 119311441764505) (lf 3318163)) (node (lf 954862087519248530) (lf 12416639157) (lf 108203214782563847118798886) (lf 638992)) (node (lf 990895282651873420) (lf 56630687948871) (lf 111830139851395168316571698) (lf 917534)) (node (lf 12416524455) (lf 62127843418129) (lf 3482023) (lf 15704342595))) (node (node (lf 5033287691) (lf 102816485367955) (lf 53332555817037) (lf 3342697)) (node (lf 118209782145159) (lf 94905178124557991190806554) (lf 128108608430249) (lf 100065759117336)) (node (lf 1297089471120080912) (lf 7047159881) (lf 8121147479) (lf 15704809578)) (node (lf 90068884478223274941366282) (lf 133605361361107) (lf 3162411) (lf 14362083414))) (node (node (lf 112710479093899) (lf 7852236853) (lf 6510338127) (lf 3391859)) (node (lf 972878684850651272) (lf 11658900734476825231388) (lf 1941613) (lf 10469269532)) (node (lf 1482925) (lf 120410282221707) (lf 8389615723) (lf 11677958190)) (node (lf 1417261) (lf 16443482325) (lf 3309885) (lf 14630748250)))) (node (node (node (node (lf 1204363) (lf 15435956326) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 53332287348821) (lf 3342675)) (node (lf 14161191059) (lf 101717107957927) (lf 1089997568963535010) (lf 3473791)) (node (lf 981886983751221386) (lf 811075) (lf 62129856913489) (lf 11677319198)) (node (lf 8486322024707362447522) (lf 43435743043599) (lf 1007679) (lf 15369453626))) (node (node (lf 13356032135) (lf 11879702697) (lf 1794139) (lf 3473761)) (node (lf 47832447000599) (lf 101717107875993) (lf 127558852821190) (lf 827408)) (node (lf 2080595983) (lf 98531217821732469624815622) (lf 134156727763122) (lf 12215148598)) (node (lf 15637815465) (lf 1712332) (lf 3211529) (lf 14362001486))) (node (node (lf 10403029131) (lf 133603213631667) (lf 68725718605901) (lf 3457387)) (node (lf 1253401) (lf 102816351084699) (lf 109412288176133265261609034) (lf 117657945423896)) (node (lf 811043) (lf 15638143177) (lf 7986896951) (lf 983075)) (node (lf 129204361732267) (lf 981902380739747986) (lf 3440943) (lf 14362214486))) (node (node (lf 25840603766799) (lf 12148170901) (lf 6376087583) (lf 3375481)) (node (lf 50031738724379) (lf 103916399599773) (lf 68727060930605) (lf 102265050841116)) (node (lf 56628003282983) (lf 119860459298954) (lf 8255332443) (lf 117659958689846)) (node (lf 11879686315) (lf 48934106587207) (lf 3178821) (lf 15704342624)))) (node (node (node (node (lf 1006706695) (lf 15704391786) (lf 1006706695) (lf 1006706695)) (lf 96768768688294) (lf 53332287348761) (lf 3473751)) (node (lf 12013756563) (lf 101167352037526) (lf 893029) (lf 10469212176)) (node (lf 103914386186389) (lf 1876169) (lf 13577312605488510992464) (lf 639006)) (node (lf 1384489) (lf 100949364644899552838074382) (lf 778303) (lf 133053390143546))) (node (node (lf 92919001325703) (lf 63225878454323) (lf 104576584825608357357895706) (lf 3162467)) (node (lf 47830836371463) (lf 33539064487979) (lf 1908841) (lf 917520)) (node (lf 2080612369) (lf 127008023044231) (lf 66528306159669) (lf 14362632278)) (node (lf 8560118009301034123400) (lf 63227623530515) (lf 3277089) (lf 1876046))) (node (node (lf 11476787339) (lf 8929043885775664726162) (lf 68725987057693) (lf 3375473)) (node (lf 101715094462601) (lf 102816283967642) (lf 130307900334251) (lf 15369175064)) (node (lf 1859747) (lf 1663051) (lf 66528306077785) (lf 100067235512366)) (node (lf 102816082649227) (lf 6241820755) (lf 3211569) (lf 14630518874))) (node (node (lf 43432789794827) (lf 16443187381) (lf 53332555800657) (lf 3506553)) (node (lf 50029859659787) (lf 4228341807) (lf 7584211051) (lf 119857237147676)) (node (lf 56628540137479) (lf 6241755211) (lf 8255135803) (lf 126456051843126)) (node (lf 11879686285) (lf 103367511432038939215052822) (lf 3342661) (lf 1015904)))) (node (node (node (node (lf 10134560903) (lf 16241279088) (lf 10134560903) (lf 10134560903)) (lf 96218677297294) (lf 66526426865689) (lf 3391835)) (node (lf 86321931657363) (lf 66524279136297) (lf 1941733) (lf 11677319184)) (node (lf 121508719730837) (lf 125358554317000) (lf 1990771) (lf 827422)) (node (lf 7046832169) (lf 62128917192783) (lf 3293443) (lf 14362001475))) (node (node (lf 900812294652502150) (lf 92484965266054652776169490) (lf 120960977617050) (lf 3408231)) (node (lf 100615582834823) (lf 67623924949035) (lf 66527500754985) (lf 85772107743256)) (node (lf 6509813777) (lf 5973286983) (lf 134706416615636) (lf 1876131)) (node (lf 58827831877675) (lf 102158438020455122562727954) (lf 3309861) (lf 16241279054))) (node (node (lf 13624500363) (lf 3825639475) (lf 121510666338460) (lf 3482023)) (node (lf 972861642219094152) (lf 68723570860061) (lf 129758144512170) (lf 133051108442136)) (node (lf 1417379) (lf 50033081278475) (lf 13872496543863466164280) (lf 11677728814)) (node (lf 6862972516324592599178) (lf 16443416787) (lf 3424567) (lf 128657491050586))) (node (node (lf 9597698182) (lf 9002857885867424759956) (lf 12986944728738600517712) (lf 3391869)) (node (lf 120407060603027) (lf 4228243487) (lf 7449960551) (lf 126454307012636)) (node (lf 127005338443943) (lf 14832738507) (lf 68727329366109) (lf 12214796342)) (node (lf 8707709976289488486540) (lf 119311441649815) (lf 3244363) (lf 917605))))) (node (node (node (node (node (lf 1138823) (lf 1876088) (lf 1138823) (lf 1138823)) (lf 91277957943850287122169870) (lf 118761685827734) (lf 3457359)) (node (lf 5570256915) (lf 93696104730989123407855638) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 120409073868939) (lf 581699) (lf 7449731119) (lf 10469998620)) (node (lf 127005338427527) (lf 15906480269) (lf 1007735) (lf 119859250413626))) (node (node (node (lf 13355835527) (lf 1015928) (lf 13355835527) (lf 13355835527)) (lf 62125695672337) (lf 119311441666201) (lf 3375457)) (node (lf 1237015) (lf 101717107974297) (lf 108203214782563847118569510) (lf 14362001424)) (node (lf 8117414155484147122316) (lf 47834057990151) (lf 133605898215603) (lf 16241279006)) (node (lf 11342766217) (lf 62128917192777) (lf 3514795) (lf 917571))) (node (node (lf 5033385995) (lf 133603213615283) (lf 68725987057755) (lf 3359083)) (node (lf 819738705199775878) (lf 103916399648939) (lf 128108541542600) (lf 102264782405656)) (node (lf 319523) (lf 14564270279) (lf 8121147447) (lf 917539)) (node (lf 90068884532266470469812234) (lf 133605361377491) (lf 3244331) (lf 14362124374))) (node (node (lf 112711552966797) (lf 93091568025198314593337364) (lf 6510338079) (lf 3424627)) (node (lf 1269787) (lf 12685107381) (lf 68727060930667) (lf 10940022812)) (node (lf 1026919682631073954) (lf 129206375243915) (lf 8389615707) (lf 102266795671606)) (node (lf 3288703019) (lf 14832803989) (lf 3326269) (lf 827488)))) (node (node (node (node (lf 1335435) (lf 133056342933606) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 66526426882133) (lf 3359063)) (node (lf 10403111059) (lf 100617327796375) (lf 1089999767986790562) (lf 3506559)) (node (lf 1286173) (lf 11953940565911115726914) (lf 62129722695761) (lf 12214255646)) (node (lf 8486285992611741450374) (lf 100949364644900102929465414) (lf 974911) (lf 126456320278586))) (node (node (lf 7305658333200028598407) (lf 97318457409704) (lf 51133398278219) (lf 3490145)) (node (lf 30238650327059) (lf 12416622745) (lf 127558852821158) (lf 1875984)) (node (lf 2080563215) (lf 127008023060679) (lf 133605831098546) (lf 12482723875)) (node (lf 12416524425) (lf 1712328) (lf 3375377) (lf 14630469710))) (node (node (lf 11476770955) (lf 133602945163411) (lf 68725718605853) (lf 3506539)) (node (lf 84122774184073) (lf 103366643826858) (lf 109412288176133265261609002) (lf 119856968712216)) (node (lf 1368227) (lf 14564270217) (lf 7986798679) (lf 1335416)) (node (lf 102815948431499) (lf 1089988771796639890) (lf 3457327) (lf 133055269191766))) (node (node (lf 43432789811215) (lf 16443154611) (lf 6376054863) (lf 3408249)) (node (lf 32437673615379) (lf 12685058205) (lf 130307900154029) (lf 10469531676)) (node (lf 56628540153895) (lf 128656552321162) (lf 8255332411) (lf 119858981978166)) (node (lf 12684992683) (lf 48934106587159) (lf 3195205) (lf 917600)))) (node (node (node (node (lf 2617368583) (lf 133056611369066) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 66526426882121) (lf 3490135)) (node (lf 14161240211) (lf 100617260679318) (lf 958565) (lf 245776)) (node (lf 121506572230805) (lf 1745101) (lf 13577312605488510992432) (lf 14362001438)) (node (lf 3288670247) (lf 53331750412365) (lf 14093861976347205419070) (lf 12483231802))) (node (node (lf 110511187370119) (lf 32439284424723) (lf 104576584825607806998102042) (lf 3309923)) (node (lf 47832447049751) (lf 33539064487963) (lf 66528037642343) (lf 16241278992)) (node (lf 6509813789) (lf 117661167575174) (lf 68727597867093) (lf 14630469667)) (node (lf 1400875) (lf 63228026216531) (lf 3178789) (lf 15435874382))) (node (node (lf 13624270987) (lf 8929061900174174208146) (lf 121510733455517) (lf 3408241)) (node (lf 119307280490633) (lf 1548349) (lf 130307900137643) (lf 126454038577176)) (node (lf 827437) (lf 50033081294923) (lf 66528306077753) (lf 102266258800686)) (node (lf 129205167055019) (lf 6241853525) (lf 3162419) (lf 14630559834))) (node (node (lf 25840603750407) (lf 12685058197) (lf 6510321753) (lf 3187075)) (node (lf 50031738740763) (lf 4228341791) (lf 7584211047) (lf 10469769244)) (node (lf 88859811120682653817520134) (lf 7315497035) (lf 68727732084845) (lf 128655075131446)) (node (lf 15906250925) (lf 103367511432038389123694614) (lf 3162439) (lf 15436914790)))) (node (node (node (node (lf 11208302727) (lf 983152) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 66526963769417) (lf 3440987)) (node (lf 99516339658901) (lf 66524279136281) (lf 2007269) (lf 12214255632)) (node (lf 846763051944411276) (lf 1630279) (lf 111830139851395719213367378) (lf 1875998)) (node (lf 7046897705) (lf 53331750412305) (lf 3326211) (lf 14630469699))) (node (node (lf 1138699) (lf 102816619602099) (lf 120960977551514) (lf 3424615)) (node (lf 118207768879239) (lf 94905178124558541550665770) (lf 66528037642313) (lf 10200793112)) (node (lf 6509797401) (lf 7047028807) (lf 134705476960436) (lf 15435874339)) (node (lf 32438747488267) (lf 120410953392339) (lf 3326245) (lf 983118))) (node (node (lf 7453250302387237781643) (lf 4094074931) (lf 121510666272924) (lf 3506545)) (node (lf 972878684850667668) (lf 68723570810909) (lf 129758144315562) (lf 10201530392)) (node (lf 1482915) (lf 58829979607051) (lf 13872496543863466033208) (lf 126455514972206)) (node (lf 8633913991695816810658) (lf 14295916693) (lf 3522871) (lf 14630649946))) (node (node (lf 11678113930) (lf 1499191) (lf 1859683) (lf 3416479)) (node (lf 102814874558603) (lf 1548473) (lf 7449960527) (lf 128653330300956)) (node (lf 100616656707719) (lf 15906480331) (lf 14020088513050675347548) (lf 12214829110)) (node (lf 1433647) (lf 118211661586583) (lf 3342667) (lf 1876080))))) (node (node (node (node (node (lf 1204359) (lf 1876092) (lf 1204359) (lf 1204359)) (lf 91277957943850287122137102) (lf 118211594469526) (lf 3490127)) (node (lf 5570453523) (lf 93696104730989123407757334) (lf 133606435250403) (lf 3408255)) (node (lf 981886983818403986) (lf 614467) (lf 62129856946281) (lf 286750)) (node (lf 127005875298439) (lf 8707854109071898132620) (lf 1007727) (lf 12483035194))) (node (node (lf 11208417415) (lf 11215841098488869093392) (lf 119311374647496) (lf 3408225)) (node (lf 30238650343447) (lf 12416639145) (lf 108203214782563297027211302) (lf 14630469648)) (node (lf 990895282651824268) (lf 56630151012359) (lf 134156727894226) (lf 983070)) (node (lf 15637749927) (lf 62127843385361) (lf 3547567) (lf 983107))) (node (node (lf 5033517067) (lf 133602810945683) (lf 53332555816989) (lf 3391851)) (node (lf 963853893275631750) (lf 103916399648923) (lf 128108407095464) (lf 10201096216)) (node (lf 352291) (lf 15638012103) (lf 7986896999) (lf 1335408)) (node (lf 102816082665643) (lf 133605092909203) (lf 3326251) (lf 15369683030))) (node (node (lf 112161729912970) (lf 12416622771) (lf 6376087639) (lf 3473779)) (node (lf 32437673631771) (lf 12685107373) (lf 68726792478765) (lf 95667980976156)) (node (lf 1368103) (lf 129207314768011) (lf 8389615675) (lf 12214362166)) (node (lf 4094009387) (lf 16443416725) (lf 3350935) (lf 1876064)))) (node (node (node (node (lf 1335443) (lf 15436021862) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 53332287348809) (lf 3408215)) (node (lf 12013723795) (lf 101167352135846) (lf 827491) (lf 3539327)) (node (lf 4093878299) (lf 1679561) (lf 62129722695729) (lf 12482723870)) (node (lf 8486322021408760414342) (lf 100949364644900102929465358) (lf 909407) (lf 128655343566906))) (node (node (lf 1122313) (lf 1466419) (lf 104576584825608357357961290) (lf 3514795)) (node (lf 47830836371475) (lf 12416524441) (lf 127558852591782) (lf 15435874320)) (node (lf 17044242358287) (lf 118210990497927) (lf 2007157) (lf 12483584058)) (node (lf 15637881001) (lf 1728595) (lf 3490079) (lf 786510))) (node (node (lf 13624254603) (lf 133603213598867) (lf 68725987057749) (lf 3539307)) (node (lf 101715094462613) (lf 103366643826842) (lf 109412288176133265261412394) (lf 10201333784)) (node (lf 1400995) (lf 15638012041) (lf 7986798647) (lf 1015843)) (node (lf 129205167038635) (lf 1089990970819895442) (lf 3506479) (lf 14362280022))) (node (node (lf 43433863553039) (lf 12685090997) (lf 6376054815) (lf 3424633)) (node (lf 50029859659795) (lf 12684992669) (lf 130307833233580) (lf 10469621788)) (node (lf 30239724199943) (lf 1679437) (lf 8255266907) (lf 12214599734)) (node (lf 11611234445) (lf 103367511432038939215151174) (lf 3227973) (lf 16241279072)))) (node (node (node (node (lf 4764852231) (lf 15704457322) (lf 4764852231) (lf 4764852231)) (lf 96768768688270) (lf 66526426882073) (lf 3539287)) (node (lf 14161436819) (lf 1515577) (lf 1876195) (lf 286736)) (node (lf 103914386137229) (lf 1876173) (lf 13577312605488510795824) (lf 14630469662)) (node (lf 3825541159) (lf 62127843434573) (lf 3162371) (lf 12483264570))) (node (node (lf 110512261243017) (lf 63225878470707) (lf 120410684874907) (lf 3342691)) (node (lf 100615582834835) (lf 33539064422427) (lf 62129454243881) (lf 983056)) (node (lf 2080579601) (lf 126457260597382) (lf 68727597867061) (lf 786467)) (node (lf 32438747504683) (lf 50033618214931) (lf 3227941) (lf 15704342606))) (node (node (lf 11476885643) (lf 8929061901273685835922) (lf 121510733389981) (lf 3441009)) (node (lf 119309428007061) (lf 68723570860085) (lf 129207851638955) (lf 128653061865496)) (node (lf 10773348927599370633250) (lf 58829174317131) (lf 66528305946681) (lf 11677491246)) (node (lf 129204361715851) (lf 14564368595) (lf 3424565) (lf 15369715802))) (node (node (lf 43432789794823) (lf 16443220149) (lf 6510321745) (lf 3219847)) (node (lf 50031738707987) (lf 4228309039) (lf 7584211023) (lf 10469810204)) (node (lf 100617059377319) (lf 6241787981) (lf 68727732084829) (lf 12214730806)) (node (lf 15906349229) (lf 119311441748167) (lf 3211591) (lf 15704342629)))) (node (node (node (node (lf 13355786375) (lf 1015920) (lf 13355786375) (lf 13355786375)) (lf 62125695688749) (lf 66526963769369) (lf 3473755)) (node (lf 117108525703317) (lf 66524279119897) (lf 1892455) (lf 12482723856)) (node (lf 990878240020267148) (lf 47834058006599) (lf 111830139851395719213367346) (lf 15435874334)) (node (lf 89464347826477860678582280) (lf 62127843434513) (lf 3350935) (lf 786499))) (node (node (lf 1812062219) (lf 100617462112403) (lf 120410617757850) (lf 3457383)) (node (lf 118209782161559) (lf 94905178124558541550665754) (lf 66528037642281) (lf 10200834072)) (node (lf 6509797393) (lf 5973352521) (lf 8121147507) (lf 15436374118)) (node (lf 58827831894059) (lf 133605092925651) (lf 3162407) (lf 1015886))) (node (node (lf 1155085) (lf 4094107701) (lf 6510338139) (lf 3539313)) (node (lf 7969822186296669536392) (lf 68723570745373) (lf 1062978719843958954) (lf 10201563160)) (node (lf 1417385) (lf 99740291233316286277107722) (lf 13872496543862660726840) (lf 128654538260526)) (node (lf 8633859947400709554314) (lf 14832836821) (lf 3391803) (lf 133055537627226))) (node (node (lf 11678113926) (lf 34638441930803) (lf 63229100089443) (lf 3441021)) (node (lf 120407060603019) (lf 1548465) (lf 7449960495) (lf 10469900316)) (node (lf 127005875314855) (lf 13758980237) (lf 14020088513050675347516) (lf 12482797626)) (node (lf 26941189349415) (lf 118761685926086) (lf 3359055) (lf 16241279077))))) (node (node (node (node (node (lf 1335431) (lf 128658296356966) (lf 1335431) (lf 1335431)) (lf 91277957943849737030778894) (lf 1777753) (lf 3162451)) (node (lf 12013707411) (lf 93696104730988573316399126) (lf 1053968771944571042) (lf 3441023)) (node (lf 981886983818403978) (lf 680003) (lf 62129856946257) (lf 1335326)) (node (lf 6715398561535624495238) (lf 44535523139599) (lf 1007711) (lf 12483076154))) (node (node (lf 13355901063) (lf 11879702701) (lf 119311240331416) (lf 3440993)) (node (lf 47830836387863) (lf 12416639129) (lf 127008828350631) (lf 786448)) (node (lf 2080595991) (lf 98531217785703672605851654) (lf 134156727894194) (lf 1015838)) (node (lf 11879653513) (lf 62128917192721) (lf 3383707) (lf 1015875))) (node (node (lf 9597722763) (lf 102816619585683) (lf 68725718605909) (lf 3441003)) (node (lf 963870385950048390) (lf 103916399583387) (lf 1925227) (lf 10201186328)) (node (lf 417827) (lf 13490512009) (lf 7986896983) (lf 16241680498)) (node (lf 96218878664843) (lf 133605361344659) (lf 3359023) (lf 126458199326806))) (node (node (lf 1171471) (lf 12685058227) (lf 6376087631) (lf 3252619)) (node (lf 50029859676187) (lf 12685107357) (lf 68727060930637) (lf 100066027552796)) (node (lf 30239724216359) (lf 128657491853515) (lf 8255332459) (lf 12214452278)) (node (lf 4094042157) (lf 1761367) (lf 3547567) (lf 15435874400)))) (node (node (node (node (lf 89070240874630) (lf 15436054630) (lf 89070240874630) (lf 89070240874630)) (lf 792729753094504590) (lf 66526963769431) (lf 3424599)) (node (lf 14161207443) (lf 101167352135830) (lf 860261) (lf 10200743952)) (node (lf 6241361947) (lf 1745097) (lf 62129454063665) (lf 548894)) (node (lf 8486322024707295297670) (lf 100949364644900102929432590) (lf 909375) (lf 12483166266))) (node (node (lf 9740205143287027277830) (lf 32439284441139) (lf 104576584825608357357961242) (lf 3539297)) (node (lf 30238650327047) (lf 1531963) (lf 127008761233574) (lf 15704342544)) (node (lf 86441664369572064459407374) (lf 127007083520135) (lf 68727597867123) (lf 639011)) (node (lf 15637749897) (lf 50033618231379) (lf 3522847) (lf 827470))) (node (node (lf 10403045515) (lf 6863008549520194945170) (lf 68725987057741) (lf 3285391)) (node (lf 119307280507029) (lf 103366643761306) (lf 109412288176132714901618730) (lf 10201374744)) (node (lf 1466531) (lf 8560262142083443769480) (lf 7986667575) (lf 1335420)) (node (lf 129204227498123) (lf 5973385299) (lf 3522863) (lf 14362312790))) (node (node (lf 25840603750411) (lf 12416622741) (lf 6375989279) (lf 3449251)) (node (lf 32437673615371) (lf 4228341815) (lf 130307430383788) (lf 117658213859356)) (node (lf 56628540203047) (lf 5436448843) (lf 8255266875) (lf 15369420854)) (node (lf 15906218155) (lf 103367511432038939215151126) (lf 3293509) (lf 983136)))) (node (node (node (node (lf 9597689991) (lf 15704490090) (lf 9597689991) (lf 9597689991)) (lf 96768768655502) (lf 66526963769429) (lf 3359067)) (node (lf 1220629) (lf 66524279136309) (lf 1908965) (lf 1335312)) (node (lf 121506572181645) (lf 1876181) (lf 13577312605488242360368) (lf 786462)) (node (lf 3825606697) (lf 53331750412361) (lf 3187075) (lf 639043))) (node (node (lf 109962438189190) (lf 63225878437907) (lf 120960977617098) (lf 3359079)) (node (lf 118207768879251) (lf 32439015923739) (lf 66527500755017) (lf 1015824)) (node (lf 6509813785) (lf 5436416071) (lf 134706483601589) (lf 1335392)) (node (lf 58827026571307) (lf 102158438002440724053245970) (lf 3260709) (lf 917582))) (node (node (lf 13624369291) (lf 1482805) (lf 121510666338508) (lf 3457393)) (node (lf 828746454143238280) (lf 68723570860077) (lf 129758144512202) (lf 10201464856)) (node (lf 1384611) (lf 58829979639883) (lf 13872496543863466164312) (lf 119858445107246)) (node (lf 129205167022219) (lf 14832804051) (lf 3359031) (lf 126458467762266))) (node (node (lf 43433863667727) (lf 16443154581) (lf 6510288977) (lf 3375485)) (node (lf 102814874558611) (lf 4228309023) (lf 7584210991) (lf 15369207836)) (node (lf 96218610196615) (lf 7315529805) (lf 68727732019293) (lf 133053121708086)) (node (lf 15906218125) (lf 119311441748119) (lf 3162443) (lf 15705350250)))) (node (node (node (node (lf 10134610055) (lf 16241328242) (lf 10134610055) (lf 10134610055)) (lf 62125695688745) (lf 66526426767385) (lf 3490139)) (node (lf 954862087250813074) (lf 66524279021593) (lf 108203214782563847118798918) (lf 548880)) (node (lf 990895282651873428) (lf 56630687899719) (lf 111830139851395719213236274) (lf 15704342558)) (node (lf 11879653543) (lf 62128917192781) (lf 3449251) (lf 15435874371))) (node (node (lf 2885804043) (lf 133602945179827) (lf 1810525) (lf 3506535)) (node (lf 118209782145171) (lf 94905178124558541550600218) (lf 108807751456828358694338600) (lf 10939990040)) (node (lf 6509764625) (lf 7047094345) (lf 8121147495) (lf 15704342563)) (node (lf 90067113590792198824411146) (lf 118211795902611) (lf 3424553) (lf 119861129461846))) (node (node (lf 95118293049483) (lf 7852204085) (lf 6510338135) (lf 3359091)) (node (lf 972878684850667656) (lf 11658617006051033448476) (lf 129207784521898) (lf 10469228572)) (node (lf 1482921) (lf 129207314784459) (lf 8389615731) (lf 11677859886)) (node (lf 8633913990596238000266) (lf 16443449557) (lf 3522875) (lf 14630715482))) (node (node (lf 82209907429028706310520840) (lf 31339772796951) (lf 106993846205060452603936802) (lf 3473789)) (node (lf 120409073885339) (lf 1515697) (lf 7449927759) (lf 133051376877596)) (node (lf 100617059360903) (lf 15906611405) (lf 14020088513050675216444) (lf 12482887738)) (node (lf 25841409253391) (lf 972895731106496662) (lf 3408207) (lf 16242221170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209635382210eb1 0xe6427a84610715 0x13cc27a87b2904f 0xc0c184849e9053) (w 0x50c0a484a09057 0x20be29f849e905b 0x1d6e40484f70eb5 0x1d6c27985010ebd)) (q (w 0x20c603482028eb7 0x1722419c6830c6d 0x20de31d88358cde 0x20e63f384b30fdd) (w 0x195241dc66f0cd9 0x1e1232ac66d0cde 0x1214254483d81e6 0x21062118318907f))) (q (q (w 0x155a2e3c6830b8d 0x164a421c4b30a7e 0x19a2422c5a70d02 0x19b42ad48478d06) (w 0x1a0c31148498b3e 0x213634186809097 0x127c427c8330cd1 0x14fc27984b31086)) (q (w 0x20241d386ac90a3 0x21561d3869290a7 0x168431e48578e42 0x19a242dc4a510b3) (w 0x21762c9884d909a 0x13122ebc8470bad 0x1a0c3284847834a 0xc62430c68110bf)))) (q (q (q (w 0x92c1474863870a 0x129c1494865816a 0x16ba433c24b0a56 0x74c10c45af8b4a) (w 0x21ae0b7820090d3 0xa42436c249051d 0x1942437c0b902fe 0x1a2c2c948718b8e)) (q (w 0x1c240e9870c90e7 0x21de05d840290eb 0x21e629f85410f8d 0x21ee27884f91011) (w 0x21f622e845f0f7d 0x21e4406854b0f99 0x1f0423287d090f3 0x153c3bc487d90fa))) (q (q (w 0x150c3b4487f8a82 0x1dc243fc87f0f9a 0x2032440c53f0a86 0x220644087790a9a) (w 0x1c34441c1bd0405 0x60c25648858e12 0x53c126800e910f 0x174e33985d29113)) (q (w 0xef420083df0a49 0x2236138853a9117 0x223e29a82d50af9 0x224610f84bd0a25) (w 0x136a31bc85f0c6d 0x93a449c21500a6 0x604255489584ca 0x22662d38676912f))))) (q (q (q (q (w 0x180a44dc62d0c55 0x18b430246038cb2 0x176244ec5cd0c0b 0xbbc386489f8b3e) (w 0x228e34186169143 0x22963c185630f29 0x19da2eec67b0bb9 0x1d3c00748a79146)) (q (w 0x1cde39b800e9153 0x17c2396c72d001d 0x22ae2dd830b0b3a 0x2102343c6870b25) (w 0xf0c1fe48418842 0x22be2d085ca915b 0x22c6230846b0f81 0x41608380090209))) (q (q (w 0x22c4388846d0f51 0x1ce639c800e820f 0x183a3d4c22d0579 0x1a0c305460f8cde) (w 0x1972458c6690c17 0x1d9a459c5170b4a 0x3a45ac7bb0a86 0x196434447298e52)) (q (w 0x172e2c985cb116f 0x16942e748b9840a 0x22f630786009177 0x1de245fc38f07e2) (w 0x23063b68769081e 0x19e2461c60b0c45 0x168c2d648c58cf6 0x1f042a087ee8b47)))) (q (q (q (w 0x1d8411381628b5b 0x15fa463c8050e9e 0x8a43b048c98abe 0x1cc40b148c7918e) (w 0x17a418547318f8a 0x20143a781628f8b 0x1d4417b87088e9f 0xbe417a870a8ea3)) (q (w 0x150439247518ea2 0x150c39248cb8e26 0x13d438848cd8e16 0x16742dd48cf8e42) (w 0x154165459d82aa 0x74c26d45bb859a 0x1db42a187ee91a3 0x235624284d891a7))) (q (q (w 0x186246bc6830bf9 0x183630686198cf6 0x128a46cc4850a55 0x176246dc59f0c76) (w 0x46405045d9906a 0x1d4a139c27307c6 0x1c323a9c70905e6 0x1d4e3a982f905e2)) (q (w 0x12b241ac66f0c01 0xecc3eb48dd8302 0x92438648df9016 0x1c9c2af85650e46) (w 0x238e25984a291c3 0x145a472c71d0e42 0x13cc25988e50c6e 0x1c7a472c71d0e42)))))) (q (q (q (q (q (w 0x282473c72308fa 0x115408e48e984d2 0x1c9429f88e491d7 0x125424d852491cb) (w 0x10841df840091db 0x62e0a5818a877f 0x23be27c84f31021 0xb2a345c62d0d15)) (q (w 0xa3a478c2e30476 0x195a479c0b5048e 0x13f43af45a18b42 0x13c43ae46579022) (w 0x122a32bc65709ee 0x1f423aec05709b6 0x1d7e37987f10896 0x144a47ac6830c85))) (q (q (w 0x19bc33148f790e2 0x23e642f86428cc7 0x132a341c6830cbd 0xffa47cc51111f2) (w 0x5bc3eb48fb8776 0x1a0c32848fd8ed6 0x197e44c865e91ff 0x118e23184610e21)) (q (w 0x19f244cc6690ab9 0x167e336857f0b3e 0x81a336c8c50cd5 0x19cc2ca45d98bb2) (w 0x55400085b31203 0x1c5c23787ac9207 0x14bc392446388c6 0x198633d8660920b)))) (q (q (q (w 0x241e28e86830cd1 0xda484c1bd040d 0x2414393490b8696 0x165c2ca8000920b) (w 0x165e424867c8b2b 0x190e2d386430995 0x147a329c8c50ca5 0x175c2ae467d8a5e)) (q (w 0x7a40ef45d7850a 0x6260a581889093 0x177a486c29b0d75 0x5bc25245a58b4a) (w 0x54424a84888bbf 0x243e228857a8913 0x244602a805709bd 0x244e028805309bd))) (q (q (w 0x145a2fec85f0bf9 0x8d4290485f874e 0x210405b83fe922b 0x245e03486a687ff) (w 0x191248cc6590c91 0x169415d46458cf6 0x21c643882029237 0x181e2f486730c0d)) (q (w 0x1ef22fbc6730bed 0xd140d8491d8a5e 0x138c2c0491f868e 0x248e1e1843c9243) (w 0x18ea492c4e30a29 0x23dc10249278cde 0x94014840491ef 0x24ae1ee83189253))))) (q (q (q (q (w 0x1332496c3d70631 0x22cc2e7492f9232 0xa3c0d0818a8b9f 0x1afc00741a18526) (w 0x169c33b85808d7f 0x448085e88b4f 0x8cc48148b38616 0x9d429d4901845e)) (q (w 0x17c176811a9263 0x55e0ab800e9267 0xb4249ac2490525 0xb9416749378492) (w 0x22ae45581549273 0xcca243c495090d 0xc4c22d493b8686 0x18b432d445988b2))) (q (q (w 0x21de420887688b7 0x10e449ec3e10a49 0xde421c493f8782 0x9242954941887a) (w 0x251611e828e9287 0x21362c9884d0ab5 0x1a124a3c53d0a5e 0x164c21689498c32)) (q (w 0x253622e84431297 0x253e1a983591165 0x10e421b805706d5 0x10b42d3861692a3) (w 0x13c427184c88b4f 0xebc45946178ac2 0x39c21843af876a 0x18724a9c56d06ae)))) (q (q (q (w 0x133c21686490cb2 0x9d4165464986ae 0x110c218465984d6 0x116c31549558ac6) (w 0x18ae124852688b7 0x1a624abc2e7059d 0x1a663ac87090272 0x24da4acc3990a21)) (q (w 0x1a2c309493783ae 0x256e1f8868b8b26 0xa424aec6850b25 0x1a12154c17b0552) (w 0x164c33cc6790cf6 0xc2a342c57b0cf7 0x19dc2be45f18be2 0x12a401484aa92bf))) (q (q (w 0x164c45b863c92c3 0x1a0442584788c7b 0x144431b849e8d03 0x184e3168612893f) (w 0x18de05982f712b5 0xb04425c5a50d19 0xcd41fe48b78b26 0x195632a851092b7)) (q (w 0x1a342edc5e70bb5 0x10022f3c5930506 0x15f24b1c3fd004e 0x11e233cc5930cf2) (w 0xa1a22dc51108b6 0x258c4ad49658bb6 0x259e013829092b7 0xa3c0c5c0250315))))))) (q (q (q (q (q (q (w 0x57c0c54969851a 0x164a0c5c28d051e 0x19cc2f4486190c2 0x20ba2f4c30b0c62) (w 0xa94146496b8966 0x17b62f6830a92db 0x14444b7c6530af5 0x12ac014833292e3)) (q (w 0x188c23c49738952 0x12a442384ae92eb 0x6cc1a884da908f 0xb0607982c092ef) (w 0x11e24bcc0f30861 0xc2a461c3f11186 0x11ec29245ef8bde 0x14ac135853a92f7))) (q (q (w 0x1a042c9497d8a4a 0x181e303830a8d03 0x10f230fc62d0c3d 0x212c2c9462d8206) (w 0xa0e05982829097 0x136426b805906d1 0x212e42582bc92ff 0x10ba31dc8350c75)) (q (w 0x2524217483581c6 0xb9c16649498b26 0x260e190838a9303 0x23a24c2c1650941) (w 0x54424348e9810e 0x94e0a78252890f 0x63a0c3c14b030d 0x126c29c418f8296)))) (q (q (q (w 0x122e0a8848a8a73 0x762128c14f04a1 0x5340ed41d9829a 0x77e0a681de83b7) (w 0x6320eec14d03b9 0x53c12a418d8296 0x93e0a7824e84ab 0x14ea446c49b1119)) (q (w 0x125c261453b8936 0x131624b84c48987 0x13b2277c49909dd 0x53c44a44ed8932) (w 0x21260a68848912b 0x702498c3e11261 0x159444741c1828a 0xca61818328911f))) (q (q (w 0x70a1aec30506b9 0x123c25f41c3828a 0x8e60a38238897f 0xeda1dcc3070771) (w 0x5140df43b7860e 0x5ce0a18172837f 0x1202193c303064d 0x52423f44818292)) (q (w 0x120e0a4848288ff 0xaa21dfc0b7077d 0x11744aa42a98172 0x25362b1894c92ab) (w 0x1d72442c7531109 0xc144a7475d82a2 0x169e2b185a6929f 0x230a1d7c307075d))))) (q (q (q (q (w 0x13cc24f445f88be 0x18de2a78636893f 0x2461c8e50e39 0x166c00045998b32) (w 0x166e2d981548003 0x5522d9c5b502a9 0x16e40aa45b58b6e 0x6762df819c82ab)) (q (w 0xc2a131c5d504c5 0x1a342c9430b8bd6 0x164e34485928b6f 0x98a0cec66f0339) (w 0x19cc31842638cde 0x16fe33985f28b73 0x17022dec6730b79 0x19d418545c18ce6))) (q (q (w 0x16ce33385b28617 0x16d22eac6670bd9 0x18842cc45b58c9e 0x17ae31085ee8b33) (w 0x178a2e2c5e50b89 0x179400045e38bca 0x52e0a5800e8003 0x3a0adc15b001d)) (q (w 0x534007415182a2 0x53e0a7800e829b 0x3a0acc159001d 0x1cf400745e58e0e) (w 0x17be3a3800e8bdb 0x3a2f9c745001d 0x1d2c00746218dc6 0x193e3a0800e8c63)))) (q (q (q (w 0x58a007c697001d 0x2c0b14007800e 0x3600681628017 0x11fa0b1c3090901) (w 0xc24241447f8612 0x58e24681628903 0x120223fc48d08fd 0x12542454481891a)) (q (w 0x122e24d89308907 0x1d7224dc4f71121 0x11b431b466780aa 0x19be2bc85108c6f) (w 0x19ce209840b0bd5 0x10cc1f9812d0721 0x164c30c860f0c06 0x93a33ac95d0d0e))) (q (q (w 0xcc41e44689830a 0x260a346c095029e 0x53a34bc4f906ae 0x22aa371c00b000e) (w 0x12e4455433d867a 0x1540ee44b7896e 0x1404781a08e0f 0xb340f581dc8343)) (q (w 0x24049873d85a2 0x1d1643085148e83 0xfba3a3c2b50999 0x24f23a5c55b1162) (w 0xf64295475d87ae 0x24642c943d98a4e 0x160445384309123 0x229e16c844b01d2)))))) (q (q (q (q (q (w 0x22c6191831d1165 0x25ea472c44b12a5 0x2541e44931875a 0x254e1d68528927b) (w 0x10123a2c4e30e89 0xcc4202497b878a 0x18e646286389307 0x1d2a4c3c6770afd)) (q (w 0xd5c2d3474b8152 0x17f41c545a789c6 0x13ba2fec4f50a22 0x262e26f898983de) (w 0x1d2a4c6c0210295 0x167c2ad474b8536 0x13a427388aa8b3f 0x26464308510931f))) (q (q (w 0x10ba4c9c4e30a21 0x6824cac0e70896 0x8b416641a1812a 0x8c202499781c6) (w 0xede30383b69333 0x181e27d83571295 0x1a02194c0150651 0x21ca340c4f50732)) (q (w 0x15624a5c53d0ad2 0x266e25e8517032e 0xf324cec4e30af5 0x267e20183fd011e) (w 0xca61c683290715 0x15ea4d0c48512f9 0x121426b49a38a66 0x269e19584ac934b)))) (q (q (q (w 0x26a61ba83710715 0x2a4d5c5790aad 0x1041ae49ad85d6 0x260a020c38f0716) (w 0xc6c20149838182 0x19062ce8640935f 0x149a4cec52f1339 0xd1425549b18a5a)) (q (w 0x22340c549b3895e 0x9d429d418b8a76 0x26941bc897e936b 0xcc420149b7890a) (w 0xb3c13382509373 0x3ec16749bb85a2 0x12a24dfc1d7137b 0xf224e0c4b10636))) (q (q (w 0x253a4e1c3690012 0xc841f649c58162 0x1d0604a8740938f 0x272617281cd059d) (w 0xe544e5c4e70a21 0xc3c195899e872b 0x27361b5843a933f 0x26c24e7c2490519)) (q (w 0x114c18c49b188f6 0xdfc4c4445388aa 0x70222ac4d709be 0x61a2d9c5b30b86) (w 0x170e25584a90052 0x11e24c4c0c11371 0x9424e8c44d0812 0x274e16582cf0122))))) (q (q (q (q (w 0x275634386630a35 0x271a4ebc4b10951 0x13fc34585450766 0x116a345c5470ad2) (w 0xa424e3c39909c6 0xb324ecc0b9030a 0xe644c949db8492 0x149449e852693bb)) (q (w 0x277e1248968927b 0x7624f0c5b90b35 0x114c21d49e383de 0x155c282857a93cb) (w 0x231441d853d0a5e 0x188c3128627108a 0x2322282c53d08f2 0x5ac25049e78a5e))) (q (q (w 0x19b42ab44b98972 0x141428385090af6 0x24aa282c53d0a5e 0x2fc200450786f2) (w 0x40421e4509878a 0xc4c212466d878e 0x99c1274425861a 0x27ae12682d093d3)) (q (w 0xf32496c3791259 0xd2442349ed87aa 0x19a42ab49ef8952 0x27ce1d983ee93e3) (w 0xb324fac3b307d9 0x8b414649f79112 0x27ee2d282be93f3 0x14741d8827d0471)))) (q (q (q (w 0x18d42e9847f0a36 0x8e64c7859d0b36 0x162c29785971191 0x14d4299898e84fb) (w 0xdf61be80648763 0xb6425e84bb0471 0x155c42182dd05b6 0x23244ce857b0ab6)) (q (w 0x1a0c2c585890a5e 0x20ec31288c50c46 0x121442342398c4e 0x94047814a85b7) (w 0x156e0e982d085bb 0x137a2cbc0550299 0x12f44c745d3890a 0x13c449248c98976))) (q (q (w 0x24862b08920924b 0x27f607580ef0001 0x16624bcc57112f1 0xb424ffc0ed01e2) (w 0x1ca2133c2cf04ce 0x28063b7800d0016 0x2802501c0ff059d 0x4e434d4a01800e)) (q (w 0x275a503c70b140b 0x281c3b649d788f6 0x2816502876c940f 0x28261ef83d50a49) (w 0x212410c4a0b890a 0x24c21b4849842e 0x90c1654a0d8876 0x13641bd8368941f)))))))) (q (q (q (q (q (q (q (w 0x1dbc5004a1189be 0x280609b876c8edf 0x128a509c24d0599 0x210a427c55d109e) (w 0x116c31385731076 0x12cc2c3858508f2 0x2694242898a8b0f 0x262e2a8857a8c4f)) (q (w 0x167a50ac0230805 0x185a2cfc58b0b12 0x5e410849319262 0xb3c04882ca942f) (w 0x85401082109433 0x27ce2a389f29437 0x287615582ad0edd 0x157c3c282490fd9))) (q (q (w 0xb6436f4a1f8aca 0xff416e84029443 0x23400f814e9447 0x289e45d8202944b) (w 0x21c22e7c5cf0409 0x10e2438c925037a 0xb42514c31907ba 0x27b42014a2b8516)) (q (w 0x28b6046814e93db 0x14ac292826b049d 0x28c6272857c945f 0x101420083430669) (w 0x28d61e1852a9467 0xf0c292826b0a55 0x28dc127852a946f 0x7444dd4a378786)))) (q (q (q (w 0x28a64a08a289473 0x86251dc1810521 0x61a51ec14d0296 0x28fe25484af034a) (w 0x278e26f89e309ad 0x1a72520c32b0631 0x17042cd4a438442 0x2916330851e8b83)) (q (w 0xa02523c8bb0401 0xd142014a49846a 0x5bc23f4a4b8692 0x10ec1bf84dc949b) (w 0x7d427744dd86be 0x26be20389ae949f 0x29460108023095d 0x1014200832b1451))) (q (q (w 0x294e19584029453 0x12ba261ca4b0985 0xf5c21d4a55804e 0x10ea52bc62d0796) (w 0x5944fc4a59887e 0x22ec2d282010576 0x296e1eb83ca93f3 0xaea52ec08f0a51)) (q (w 0xbbe177822f05aa 0x137a52fc47d0a39 0x1a4a530c4d906f6 0x1a82531c06d00ee) (w 0x2996531871100d2 0xfba533c39d0a2d 0x1c9a534c0b30a9e 0xe32535c6dd026e))))) (q (q (q (q (w 0x293c1674a6d8732 0x1802527ca6109b2 0x246c2db48db91b6 0x29be0ea82189237) (w 0x1ffc00580070bdd 0x8a4113800694e3 0x8a411386e294e7 0x2c003872c94eb)) (q (w 0x22843854a778f12 0x5340a582109143 0x2a53cc00b000e 0x1c6c0034a7b8e36) (w 0x29f453d85e494fb 0x29f63b782f714f7 0xbdc53e871b0019 0x13c4c64a7d8ede))) (q (q (w 0x1d8a4c6c2150422 0x29da53fc2f705e6 0x29fc4504a77801a 0x2a0650c898c94ff) (w 0xb3a53cc00d14f1 0x2a0e0e28a819502 0x2872542c71b14f2 0x29fc54282f71506)) (q (w 0xab417f82fb0ea2 0x29ea50ec2a70556 0x156253dc71b001a 0xc8424f4907920e) (w 0x149c1ec888c893f 0x2a1e04a843c9507 0x12aa544c9b30665 0x9b41654a8b890a)))) (q (q (q (w 0x2a361eb83c884db 0x9b2547c03301b1 0xe9c3db426584ca 0x1114381426d8736) (w 0x107435c44458886 0x18d40b14a918e02 0xe2a54ac59d1527 0xf145194a9786ae)) (q (w 0x10f44a0836a9533 0x2a6e0bf829286d7 0x2a763ab82f50ed5 0x111437884510fc1) (w 0x247648e87b8888b 0x22fa54fc52f0fb9 0x162c190839d00da 0x1d9a45fc5910b1e))) (q (q (w 0xd4c1d74aa18642 0x9a41654aa386b2 0x2a9600d820901ae 0x1b9c38581330ed9) (w 0x1a4c09e8716954f 0xbdc555c6df1553 0x4f43494aa7954e 0x1b0417b86ba955b)) (q (w 0x1ca417b85e4955f 0x35c1348a7c8e53 0x3ec394801f002e 0x8a41678a190596) (w 0xb9c180820b044e 0x2abc50e8aa70ea2 0x28660128aa48417 0x138c492852d12dd)))))) (q (q (q (q (q (w 0x21d4164871f04f2 0x110c04d8a190432 0x1a4c53d8715074e 0xabc39087270e2e) (w 0x25be07f821b03f6 0x1ca44b782f71409 0x89c105858901f6 0x2a9c17383010452)) (q (w 0x82e3a88aaf143a 0x46c08f838100c9 0x904121820b1472 0x89c1148a7d0136) (w 0x1d4450e82e70602 0x82a394caa7155e 0xb9c39482cd01ee 0x74c508420b954e))) (q (q (w 0x254e29689528e53 0x1db23afc4450ebd 0x1b7a4b7c71705ee 0x138c38f413b8276) (w 0x82c09f896e940b 0xbdc500496f8d26 0x30a105c20b12de 0x1c5a4b7c40112c6)) (q (w 0x4fc3494a01827e 0x7c01282169423 0x28e629f88449433 0x7cc0ae81611509) (w 0xdd419e4a7d83ea 0x14440f3819704ba 0xcf6289857d0af6 0xdd61b280fd0875)))) (q (q (q (w 0x2a1626c805909ad 0xeaa552c4f70a2d 0x77a1d4c3a9061a 0x144a0efc21700a2) (w 0x22f41c543ab8966 0x4fc35d48bd87da 0x2abe1ab8714954f 0x2642558c3570861)) (q (w 0xd24262499189c6 0x6f42654ab3835a 0x2ade2218714956b 0x20fa55cc5030e21) (w 0x25f21a4c3490686 0x2aee2428a0b0e36 0x7dc0fa81230dbd 0x158c27084ef114e))) (q (q (w 0x13142e148a78e4e 0x156255ec15d0392 0x2aec33480dd121a 0x1c442338571108a) (w 0x1c9424285250a5a 0x24345148714921b 0x6b40d78333119e 0x5e425589b30962)) (q (w 0x121438d8a7b03b2 0x2af2486c70d00b2 0x5740e485c3068a 0x1c2c46688a1121a) (w 0x92c0488087011a 0x12140028095048a 0x24360d68290868b 0xda4189868d12f9))))) (q (q (q (q (w 0x121402c871b0d1b 0xaec0918a209577 0x257445b85dd01c6 0x72438487530a06) (w 0x243453d81ed03d6 0xf94127872711c2 0x1d741e085250a6e 0x232c55d835f0632)) (q (w 0xa40138973020e 0xd142f28331065e 0x1c44242871b0e1a 0x48e11680590366) (w 0xd161af893f0631 0xcbc34684850e36 0x1c6c09188890592 0xf22091c059090a))) (q (q (w 0x1792346c333000a 0x1a32470c331078a 0x1792510c31906be 0xc34197897f078e) (w 0x14ac1ec88e11442 0x1c6c26980590246 0xd942f24123890a 0x270e4e18a21878e)) (q (w 0x25f255dc89d0409 0xc3c195832f1386 0x12140918a610e36 0x23451483329387) (w 0x1312514c0050122 0xcc4277897302ba 0xd941e08a290bca 0x270c18c83d909b2)))) (q (q (q (w 0x121438d812314c2 0x29f412485c29453 0x29ec26288a70e1a 0xc641ec875d09b2) (w 0x229e242871b14c2 0xf94453815d09dd 0xccc1de85250a6e 0xda4233800300ae)) (q (w 0x270c18c8a290e2a 0xd4409184d914c2 0x48e38884850e36 0xa3a1b4c3130c4d) (w 0x170c11f83e59506 0x12aa453c15f098a 0x149c127817d121a 0xfec453853b14f6))) (q (q (w 0x75c199836912fa 0x1c6c001800903aa 0x48c26f89a503de 0xda44be48a7890a) (w 0x48c242871b11c2 0x1214346897c91c3 0x1c6c45388e106d2 0xc4c27743698246)) (q (w 0x102c20985d48d1b 0x182c02083ed0bf2 0xe74288865111ae 0x233c4be83ad0d26) (w 0x1a3418c836d0e42 0x41c46589730962 0x1c64387871b0e26 0x1c94388831b098e))))))) (q (q (q (q (q (q (w 0x137c4d281ef09c2 0xda421484850246 0x248c02a88e08083 0x48c26f83690082) (w 0x29941034041890a 0xe3c1cd871686d3 0x1a36281869314c6 0x1a32453c5650b25)) (q (w 0x140c1b485cd0c0a 0x7540eb87090ea6 0x137c0d987110636 0x59419581070246) (w 0x48e24280411366 0x1d2a346c3c712f9 0xa3c38548e1882a 0x37435d84150e96))) (q (q (w 0xeb404a82dd0112 0x24f4296897d111a 0x232c09185e50d1a 0xd1c4d98713020e) (w 0xc3c1a1832b065e 0x121438d87250082 0x131418686268083 0x12bc0d2805901bb)) (q (w 0x41e020883f090a 0x90c2f2818303b1 0x48e2928527012a 0x12bc0d284d301b9) (w 0x376020883f090a 0x1c441b484670b95 0x10d438a85631572 0x1c240ec8751059a)))) (q (q (q (w 0x3744d281b302ca 0xa3c466872704ea 0x1c6c29b897d05ba 0x584091826b04e2) (w 0x121402084af020e 0x10fc08f86de86d3 0x1594219842d01d2 0x155c20380da886b)) (q (w 0x1aec21a861b1076 0x1c54389887d11c2 0x179451083c50126 0xda40fd818310ea) (w 0xb74147870b119a 0x9dc4be8727075a 0x14dc135827504e2 0x58409187250a5a))) (q (q (w 0x12c424284af0e36 0xd440838041107e 0x179206ec0dd134a 0x9ae04a81238d12) (w 0x9c629383d90a75 0x29ec0e6810704d6 0x121425781a501ba 0x28fa135c041107e)) (q (w 0x12bc09180050496 0x48c135852a8247 0x37453d81c9039a 0x121425781a5020e) (w 0x93a06ec041107e 0x41e0b0818114fa 0x1a4c532822111ed 0x59441f84b10ea6))))) (q (q (q (q (w 0x13642708041095e 0x1c2427b848501ba 0xa5c14c85c08247 0x814140803f0386) (w 0x197445d85db0402 0x1d4434982210a26 0xabc124870b119a 0x41c38484f70246)) (q (w 0xc3c29d8527045a 0x1c643828725098a 0x6940b284b1098e 0x1384020883f095e) (w 0x13bc0f081610e42 0x121406e84d914c2 0x25f418782da807f 0x1214020871b012a))) (q (q (w 0x584277403f807e 0xfc29383d90a76 0x121406e84d914c2 0x1c342b28726807f) (w 0x11f442d85928083 0x287406d40dd8ace 0x48e1578a7e820f 0x9ae20784150d99)) (q (w 0x9ac36d84110fdd 0x1f0420e86c886d3 0x1c5c20e86ba8823 0xda420887cc886b) (w 0x14de328851089a7 0x12822e0c65f0af9 0x144108461b8c72 0xa3404682528c4f)))) (q (q (q (w 0x107438b42538522 0xbcc20ec6bb0e4a 0x29d417683008c73 0xf6c13488e914f6) (w 0xa4404a8175020e 0x1c4c05e8401051e 0x1c6c38b8725081e 0x18e450e88a10ea6)) (q (w 0x18e6157840705e6 0xa432fc347006d 0x100c14880df0346 0x1c942078713017a) (w 0x29ea344c407054e 0x224a346c2ed05d6 0x189c10b474b83aa 0xe344bb871e8c4f))) (q (q (w 0x140c1cd88850406 0x1c24349871114ca 0x1c8a1cdc75308c6 0x69410b483f807e) (w 0x10e43af485b8352 0x15dc28a487d887e 0x188c328859308f2 0x80a449c8d70c06)) (q (w 0x164c1ae88af008a 0x1f1422185770bee 0x228618289d108f2 0xd740e185c50bf5) (w 0x80c2b18565008a 0x18bc31188bb108a 0x123c27384e91142 0x70a317caa50a2a)))))) (q (q (q (q (q (w 0x17ec2ea85c502a6 0x114227835d0bf2 0x158c2b289d108f2 0x22ec422889b0406) (w 0x18bc32e86510cb6 0xe341c78305063a 0x54e1cc84611126 0x210c2798a390cd1)) (q (w 0x17ee04d80e08387 0x18be2f8806f0001 0xdf232ec4fd1105 0x9ac208437d809a) (w 0x1046234897884d7 0x1b8a441c4f512b1 0x159417746e3801a 0x11b62368a6885df))) (q (q (w 0x2a6a449c46513e5 0x125433348a18182 0x1a5e23386968ccf 0x2392465c4691329) (w 0x13d41ca48e188ce 0x12e62a184b8872b 0x29b2472c54713e9 0x13d453348e989ea)) (q (w 0x24362b78ab491ef 0xeda49ec8ed12f9 0x159c4ce43b7860e 0x1a2e233868a92b3) (w 0x181a324c4670c91 0x11844e346078ada 0x25e6248898e92ef 0xec2464c48f1191)))) (q (q (q (w 0x123c25b43b18922 0x25f62788990896f 0x22f206ec4f901b9 0x13f443848bd88d6) (w 0x14162c6850490e3 0x27e2237c46f0ce9 0x13dc0a942f185e2 0x1ec001807c82a7)) (q (w 0x1f62b188ca80f7 0x23a2232c46511c9 0x13f4486458d88c2 0x232e27d89dc8ceb) (w 0x1922472c55f128d 0x1184340464989f6 0x181e23386068d03 0x25f2474c4fb12ed))) (q (q (w 0x151406e490d8ac2 0x1fc4099870281bb 0x25de3c48a76928f 0x12824bec01f1331) (w 0xa8453c498f88fa 0x18d42404991854a 0x25fe24c897e932b 0x26663de8321101d)) (q (w 0x13124cec0551319 0x1aea4e1c4ab1366 0x28744e3c6931402 0x2776271872693a3) (w 0x85c1488a250519 0xbcc4e349f38c4e 0x48c4f989c7943a 0x27d6508871693e7))))) (q (q (q (q (w 0x14cc24083370bd1 0x167c13e84791242 0x1b7c228858109ce 0xb4c34687170e4e) (w 0x128425189c70602 0x19c441988c51136 0x16242ae86690cd6 0x18e42c8858f0b16)) (q (w 0x1c64387817502ca 0x1c7439087250966 0xbcc09189f30302 0x167e42a871684fb) (w 0x12040cb825f13c1 0x231425085170afe 0x138c27488330b42 0x188c31486250472))) (q (q (w 0x11442cf847908b6 0x1a3438b87270dbe 0x9f414a830105a6 0x1c84392871d0966) (w 0x162438787050e32 0xbcc2c8858f0b16 0x6040ba81650c72 0x208a0cbc12313e6)) (q (w 0x122211cc80f0966 0x1640ec427d8a46 0x1d4a2cfc4d909ae 0x7620cbc2af032e) (w 0x23544d2805903d2 0x12fe32084be8bd3 0x2152312c2af0ea5 0xe743d6464185e6)))) (q (q (q (w 0x190438b466b8d4e 0x604461464185e6 0x190410d829102ca 0x8a41138a7b0542) (w 0x48c17981970c4a 0x11e422187268ce3 0x1d4e17986390b22 0xc6c19088dd0e39)) (q (w 0xfc4051867090ab 0x168428b84b110aa 0x1d4c31186290c16 0xbcc2c8858f0b16) (w 0x65c10d81230c72 0x19c2305c6410c4a 0xa8451d871d0642 0x1894114822714f6))) (q (q (w 0x18a609182f3032e 0x2d405c80fd0bc9 0x1aec346809b023e 0x4f409f843f0dbe) (w 0x48c31c858b08be 0x8a41138a7b0d26 0x28c17981970c4a 0x1c8c482851c88bf)) (q (w 0x1944116823f0d06 0x12bc28b828d08f6 0x215438e84b10302 0x18a422f831b0642) (w 0x162c2c4860b0e2a 0xa84320821b0b1e 0x1894114822714f6 0x117e09182f3032e))))))))) (q (q (q (q (q (q (q (q (w 0xbcc34980bd154d 0x12cc392460b8246 0x210407e84dc8c53 0x1aec38a86df020e) (w 0x4fc3a988e7027a 0x196c419889b0942 0x179431485170ca2 0x5940bf82090912)) (q (w 0x1c7411f823d04d2 0x162c51d828f0522 0x1c6c320821b0b1e 0x89c53d82a10d26) (w 0xbcc0cb86250452 0x117c389860b0246 0x8fc146410785e6 0x1c4408387168247))) (q (q (w 0x2984277410785e6 0x3451e419789b2 0x89c1148a730016 0x2c00685ec847b) (w 0x117e114822714e6 0x1c005800d0c61 0x2a2425744dd9006 0x1f4444987c08c17)) (q (w 0x133a31cc7ed0c4b 0x41c390464186ae 0xb8c53c410785e6 0x1c1c16642f385ca) (w 0x196e171816111e2 0x2a0a338c0bd051d 0x5f424347078492 0x9244e7875384e2)))) (q (q (q (w 0x230e1d9851a90ab 0x138c23e861b0af9 0x186e2c7858b0b12 0x273a1d2c3a512f1) (w 0x264246ec9df033e 0x14bc40248f1892a 0x29c24c8c8030ffe 0x3431888a90a5e)) (q (w 0x18c64c880070016 0x1c005800d02a1 0x8ec37149c7892a 0x1acc1ce87b893bf) (w 0x2074297881893e7 0x147447f851293f3 0x162c2c4847d0966 0xbdc3b548ff8b1e))) (q (q (w 0x24143914a018e2a 0x289625985589443 0x28a60808a870599 0x149251cc1d31501) (w 0xf0c4b14a3d8786 0x299e07f843a94c7 0x18b2534c20b14fd 0x194c4924a6d86ca)) (q (w 0x1c8c3498959074e 0x1c94124821b0e3e 0x1c842dd8301137e 0x41c3868a6905ce) (w 0x1b7c35d8717143a 0x8ec53a46539552 0x1c7c474871094ef 0x122438e84d90c52))))) (q (q (q (q (w 0x9240c281f303d2 0xaa4147829113be 0x1a2447985e50172 0x194c17387210602) (w 0x1aec50e8aa90dbe 0x1c6c083870d14d2 0xb2a314c9f50e2e 0x259c25646538492)) (q (w 0x155c38e84b1030a 0xa3a344c58b1086 0x259e12489cf004a 0x156428d83cf0679) (w 0x198c32886770aae 0x132c32388f51076 0x1c1438788e70966 0x163c2c585890e32))) (q (q (w 0x146e391871f09c6 0xa340468a190bc9 0x82c38646478522 0x162448349f5820e) (w 0xd0c49549078b16 0x109a50ec401080a 0x241428d43438686 0x121c19884ac94fb)) (q (w 0x2a2655686de950f 0x2a6e010801f0521 0x114436f82e71379 0x41c38687170c52) (w 0x22c1474aa78e4e 0x27d412389d105a2 0x23fa554c1070e1a 0x21f43144aad89c6)))) (q (q (q (w 0x2aae1738aaa8c53 0x186a55ac1070e1a 0x29ec0be871d0966 0x1c3417282e30e42) (w 0x59416989f5020e 0x12cc390461b8a5e 0x2ad41654abd8e4a 0xcf255fc1070e1a)) (q (w 0x1624271895907a6 0x19dc42187270b1e 0x199434185a10cd2 0x1c7c473851d120e) (w 0x162438c87050e1e 0x194c39187250b16 0x41c38689f5156a 0x2af43908abf045a))) (q (q (w 0x65c0f984d887a7 0x2744483c3010ccb 0x2ad4329849d0912 0xf4c083870d13ea) (w 0x2566110869287a7 0x1c4255ec9d10601 0x29541484abf873a 0xf4c38e89d1030a)) (q (w 0x2a9c2f24ac193ea 0x1a22560caa91582 0x27d44e880b9086a 0x1a4c55f85148d13) (w 0x61434482909587 0x1a0c3348aa70bca 0x8b4560847b0a3a 0xf4c38e87210596)))))) (q (q (q (q (q (w 0x1c944e8858b0b12 0x2ad432987231552 0x2414083870d13ea 0x27d455a86530e46) (w 0x17921e9c1070e1a 0xa3414780250116 0x41c38680550592 0x1a261e989f513a2)) (q (w 0xa3a553c3510879 0x1a241664aa9817e 0x18a2344c1070e1a 0x179439389f50342) (w 0x29ec0ba817d02f6 0x7ac16382e705c6 0x27d4083870d0d12 0x27d44e8828d07a6))) (q (q (w 0x1c740c289c28343 0x1c9c48287250a36 0x1c6c4ef89c90906 0xf4c16487210366) (w 0x91c2f282490e46 0x41c38689f50342 0x1c6c53a864683d7 0x7ac0bd823b13a2)) (q (w 0x27d40d082470bca 0x2af228dc1070e1a 0x41c38681a10586 0x22fc388462987a6) (w 0x146c3848721086a 0x1c4c05182a90d26 0x9c256871d0182 0x17940bd89d10522)))) (q (q (q (w 0x1c344fa81a1048e 0x7ac31481a9020e 0x2afc390417b8e4a 0xa440be89de8343) (w 0x68434941eb851e 0x1c8c30d828c8343 0x196c53d872710aa 0x7444fa89d1059a)) (q (w 0x75c38f80550396 0xf4c083870d02f6 0x146e0be860a886b 0x1c7425988e7093d) (w 0x6842c587110a36 0x2774241871b13be 0x75c38f82490e42 0xc0e583e7086a))) (q (q (w 0x1c344fa83d302f6 0x92421a449f820e 0x162e4fa81070e1a 0x5f438e8a7d0e4d) (w 0x75c39081b313ea 0xf4c083870d02f6 0x23e230dc58b0e46 0x163c2c484b311ce)) (q (w 0x75c38f87210366 0xf4c083870d02f6 0x2aba314c58b0342 0xfec25885fd0c5a) (w 0x1c7425784ab0636 0x277430d82910c52 0x27442c8871b13be 0x1c7c02c81cb0e42))))) (q (q (q (q (w 0x6844fa849f0e26 0x75c2c584830e22 0xf4c083870d02f6 0x279a0bdc725086a) (w 0x15fa0d0c55f0cf6 0x19dc1e9c42f12a6 0x158c43988450c3e 0x68224fc463086b)) (q (w 0x8a450b41a18a7a 0x1646080898c8b17 0x261a2fec3210e21 0x1c7a30dc563108a) (w 0x155a314c723007e 0x191e4bc88c90826 0xa6c20a80a90bad 0x157c2e0851c8baf))) (q (q (w 0x252c30283908b83 0x15402c89228d13 0x2c00686be8e13 0x1afe36880070da2) (w 0x3400580070c9d 0x1c0a646d18fee 0x271c13848bf801a 0x1d9a47cc2a511cf)) (q (w 0x201a4a9c7b302de 0x1f424c3c50109fa 0xafa4e8c7ad06ae 0xbd43b142bf8ade) (w 0x63431349dd820e 0x29436449f582b2 0x1c39b40a58166 0x192364c00b001a)))) (q (q (q (w 0x196092811f0092 0x1b7a524c1071491 0x2a5a074c0e901e6 0x29c3b44a7d89f6) (w 0x1a9a052c0a50d82 0x1b22360c135026e 0x1c2f646c98fca 0x17b63f9800b001a)) (q (w 0xe32538c00d14e1 0x16da54bc203113a 0x13f43da4a47948e 0x4e43924aaf8a06) (w 0x287421c4ab58d6a 0x229a4a0c3c31282 0x2cc14248a7820e 0x212e083884a943b))) (q (q (w 0x1fc255eca2d0801 0x9f41684ac18aca 0x18b408181d709be 0x1fa42b087f084fb) (w 0x1e1424e827d158b 0x158c3f84ac79582 0x1fa2563cac70fa2 0x158c2b087d106ca)) (q (w 0x1f02563cac70fe2 0x13544a14ac98786 0x40433683c705a2 0x2b360e686529597) (w 0x2b3e17d82a111f2 0x1f44565873712ce 0x1fa450f8ac70ac6 0x1fc42af87ed0ac2))))))) (q (q (q (q (q (q (w 0x1eb2565cac10f0a 0x24a44344ad18642 0x2b22569c3c312fa 0x18cc2ab893d0ce6) (w 0x12041bb8573127e 0x128428b851308f6 0x171c41d89270ca2 0x1e7448b82050b92)) (q (w 0x160c2c285890fc6 0x157c3f685630fa2 0x1fac25987f10ac2 0x1db40b787170fde) (w 0x28d43e04ac99596 0x13642ab86730592 0xddc27085730c66 0x145c289847b0902))) (q (q (w 0x20ec49386510942 0x1f8c3ce85c90b8e 0x2b043c285830b0a 0x157c3f685630fa2) (w 0x12cc3f885610fd2 0x8121bbc7ef0fd6 0x16245648377122e 0x1db40b787170b0a)) (q (w 0x1fac0fd88251596 0xb2c17e898c86ef 0x286a2b9c1d30ab6 0x74c2b9824314ea) (w 0x1f9400283770eb2 0x157c3f68ac10f0a 0xdde3f885610fd2 0xf1c4f584d50a55)))) (q (q (q (w 0x1cdc44481010cda 0x1f443f687e906ee 0x1fc42b1855f0ac2 0xdde5608785158e) (w 0x15ce1258a5d051d 0x13ba2c4ca2d14b9 0x97c0aa45c98706 0x18e20cac493032a)) (q (w 0xbe40bd46738c26 0x1dcc0b78806922f 0x19d250dc2050cba 0xa241084a5d89c6) (w 0x72c3294ac18596 0x9242944ac785ca 0x2b2e04684009593 0x2b5619084ff071d))) (q (q (w 0x156256bc1651385 0x17aa42ec55f10ba 0xe7c4e54ad9889a 0x19940fa8a80873f) (w 0x272e0e984d9032e 0x2b6e227844d0be1 0x9c416e81d70cb1 0x9244a1886d139e)) (q (w 0x2b6216ec7070c56 0x18cc0b14659889e 0x80c00981729287 0x216c4e141738402) (w 0x262c23c42018956 0x167256cc6591317 0x15ea56ec299052e 0x8c516457b8cb2))))) (q (q (q (q (w 0x216c3138a3b051a 0x12bc4e181a9035a 0x15f242dc8970302 0x5ca44bc5130aa6) (w 0x12820b9c59b0b7a 0x75410a45bd8c7a 0x190c334463d9226 0x2b7e16983008c87)) (q (w 0x1d12570c9190995 0x2b8e2b0874589e2 0x1f0435181390e25 0x2b9656e85f08d47) (w 0x268a4b9c4c512e5 0xe7c1d185eb0cb2 0x268e33b86510a22 0x268c28784bb15b1))) (q (q (w 0x223c0aa450f8cee 0x23d444d86770a1e 0x138c27b8a5d0c96 0xd9413e450f843a) (w 0x2a6c0bf821684fb 0x27ae08089ea9347 0x165254dc227138d 0x2b844534ad981de)) (q (w 0x2b9e2b284f109c6 0xf224fdc9fb0b6d 0xf4a574c52b07b2 0x229a1e9c8c50c32) (w 0x2bc2ca4aeb8b42 0x2bbe1d3851495db 0x2ac05782991205 0x81c09682869207)))) (q (q (q (w 0x19d44d8857c825b 0x3ac56c49b18aca 0x5b40b3859b15b3 0xaec177812d05ae) (w 0x16942ed88bb116e 0xbbe08385650b6e 0x1282576c0ab15d9 0x59c4804af18902)) (q (w 0x2bce0da81bb02da 0x246a57ac41b08f1 0x246e08384fd037a 0x147257bc21f0761) (w 0x18cc0aa847f0a62 0x1cc03785988a63 0x1ce052871280df 0x159422180f307a5))) (q (q (w 0x2be6242860a87a7 0x41c07987a907a5 0xd5c20843d38aca 0x7a40f984da8f53) (w 0x189c50c8a2c95f7 0x2bf60c08a3b051a 0x94a3e5c53d0f95 0x14bc3814aff82ea)) (q (w 0x23bc4034b018dfe 0x158c3ec487b90f6 0x157c3ee4b038ac2 0x15042a3881e8fbb) (w 0x26f60e889bc960b 0x11b2583c31b0959 0xc1c1f94b09875a 0x13ac26d4b0b8606)))))) (q (q (q (q (q (w 0x1f762b187dc961b 0x204e2b0855f1025 0x1eb2586c1cd1619 0x13c43db4b0f8a06) (w 0xd3401b4b1189f6 0x1a841cc86b09627 0x15a4410426d84da 0x1f23eec7dd0fc2)) (q (w 0x14043d94b158766 0x152c3b84b178a06 0x110c30d4b198a9e 0x140c27b87b68c37) (w 0x29405486ba9637 0x2c45f40a987ce 0x21864308aa4917f 0x1534280816f1171))) (q (q (w 0x29c63ff8a709173 0x1a9258ec14b0519 0x1c9a58fc6b70886 0x181c3d04ab7956e) (w 0x2b52590c3070f36 0x212a55dc16f1576 0x15943f04b23845a 0x2c9e0be8252964b)) (q (w 0x2ca6249848f0aad 0x2cae37385430e01 0x2cb63df80b30ed5 0x422597c0ed1165) (w 0x2c72598c003000a 0x68c1484b1d829e 0x2c962b88b249667 0x1ee241bc837040d)))) (q (q (q (w 0x8fc3384b358a7a 0x3dc39b42a38546 0x17641434b3781f6 0x146e242851a8bb3) (w 0x2ce62a482351095 0x1f2e58287cb0f99 0x1f36243818502a1 0x20421cbc39715e9)) (q (w 0x205a57ac81d0ac2 0x2c0e58187e10ada 0xb32252c3210949 0x138c3db4b058486) (w 0x15343b44b3b8f6a 0x1c723b4cb190f8e 0x17ca3e3c7250a7e 0x17ce0058007001a))) (q (q (w 0x179a599cb3301bd 0xb0259ec22d15ba 0xd6c21942c1837a 0x22fa59fc56d01e2) (w 0x15143b84b4183d2 0x5bc4c74b438a92 0x159e2b38816931f 0x1aba5a2c9470e4d)) (q (w 0x2d2638f8b478272 0x1ac25a5c1390d39 0x150c3b54b4d8272 0x67c2554b4f8fbe) (w 0x4e43484b518352 0x4e43524b538266 0x61c4e14b558e2a 0x25664ac872096af))))) (q (q (q (q (w 0x1e525acc5650f19 0x20425adc56f0ac2 0x208a5aec78f037a 0x1c9a5afc77b0a86) (w 0x21c25b0c71f0ac2 0x1eb4353866b00da 0x57c0b0822a96c7 0x2a265a98a8896cb)) (q (w 0x2d9e3bf80770e19 0x1c825b4c9250e4d 0x2dae386872710e2 0x1a82521ca430f1d) (w 0x1a9a5b6c7b70442 0x2dbe37987170262 0x229259cc56b1671 0x126445f48a5964a))) (q (q (w 0x4e43934b25832e 0x4e43504b718d6e 0x15944104b738e22 0x157c3c84b758ad6) (w 0x2dba5bacb750f2a 0x150c3c94b6f9512 0x158c3524b778ec6 0x2dee09c86aa96f3)) (q (w 0x1ada5bec5630fad 0xd940ab4b7996f2 0x2e0623e867496ff 0x2e0e3ba85431035) (w 0x2e163b585710ec5 0x1a3e09c81370d1d 0x2e1e09b81330d71 0x4ee5c3813b0d75)))) (q (q (q (w 0x2ac22f9c7fb0be5 0x284435d4ab18ada 0x174c0f789a4970f 0x2e1e3478b869713) (w 0x2e2e38085410ddd 0x2e363d5806d0d49 0x1a945c682210409 0x1ef25c6cb1b0fb6)) (q (w 0xa244e14b8f9676 0x1ef459d85808513 0x4841f1809e9723 0x2d6c5ac409f8236) (w 0x2e4e285855696b3 0x2e56343883b0d0a 0x20825cbc48505b9 0x11522b3c8130ace))) (q (q (w 0x204e21d843d0a46 0x2d6c410cb59102d 0x10140148a3296b3 0x282449e4b5b8522) (w 0xe9c11088709733 0x17c0924b9b80d2 0xde402d4b9d85da 0xa8437188f8973f)) (q (w 0x2e8e25384049743 0x2e963ca80f30fc1 0x2e9e3c5853f0f25 0x25b25d4c34b084d) (w 0x23e23a9c15f0ea6 0x3040a848f98542 0x14fc4054bab817e 0xbb44d64bad8a7a)))))))) (q (q (q (q (q (q (q (w 0x2ebe2a2881e935b 0x2ec640e88e51031 0x1ad440a8b9b1035 0x2c9a5d9c7931046) (w 0x138c5c04b2782be 0x1ac435986b70d3a 0x2ebc4064b818d5e 0x8ec32d4bad975a)) (q (w 0x125e24b84a8975f 0x70a254cbb11035 0x1d3c31887f30abe 0x17cc26e89df14e2) (w 0x14f440d4bb18476 0x2cd43dd4bb59032 0x1ecc2a287b8966b 0x2ede0eb84de8f73))) (q (q (w 0x1eaa44cc8451131 0x10125dcc77f0ae2 0x22621a1c4010686 0x4fc34e4bbb8966) (w 0x21142bc8536977b 0x14fc25981c30d02 0xa2454145378732 0x284609b8a108513)) (q (w 0x21cc44d8b9508f1 0xa3c0458596972b 0x259c55582cd0596 0x121c38345978492) (w 0xfe449d4acd959a 0x7cc115493b804e 0x2f064d68300977f 0x2c18682a312e5)))) (q (q (q (w 0x13be24c848509de 0x1b443718b9b0d55 0x17cc4bb874f04e2 0x7cc1804973938e) (w 0x52c54284ef03ea 0x276443284851386 0x291c23d8ad689df 0x21c256bc1bd15ce)) (q (w 0x2f0410d826d14ca 0x1a7435886ab001e 0x245c5a986af0d6e 0x13bc09c89d910ca) (w 0x191411689b090e3 0x21144ae891b0cee 0x21c6438868e9363 0x58c16b82d513c1))) (q (q (w 0x15040de8ae71236 0x1a7435486950d62 0x2d645d986b70d5e 0x8b4351851b0272) (w 0x5f4148828d017a 0x1a3c4ec88710322 0x21c624e89170a32 0xbb44e38b250b3d)) (q (w 0x2994102459f85d6 0x14f44538165115e 0x1ad435b869d04a6 0x245c0fd8b650d66) (w 0x2d44a249e18436 0x167c4f08300816b 0x4e443881fb164e 0x14c24a2ca891636))))) (q (q (q (q (w 0x270455242318462 0x171c3028651071e 0x1dc1cc82050b9a 0x1aba2e3cbb5166a) (w 0x195c35b869d15ae 0x171c5238b5d03f6 0x195c5ba83010436 0x120c4e1816503f6)) (q (w 0x19e22e3c139164e 0x18c43a784e30a7a 0x1b4453884dd0be6 0x171c16982eb05da) (w 0x245c4388b2716ea 0x2a240fd89450cae 0x173605e82908b8f 0x2764277817d0a36))) (q (q (w 0x146e09c86b489df 0x2a9233cc6a3081e 0x21c625983a70442 0x1a824a2c0bd16b5) (w 0x1adc34e85650a6e 0x4e435686b10d6a 0x171c0fd875b122e 0x148c4a286789383)) (q (w 0xc0411581e90cca 0x25160fd89690b3e 0x251459980bd0cf1 0x171c34789c1080e) (w 0x7a433246799512 0x167e2cf83010456 0x4e410380770d41 0x94c0cb81650366)))) (q (q (q (w 0x2a242cf815f02ba 0x2dd42db88bb0912 0x1d6c33c8bad122e 0x80a2cfc1fb0b8e) (w 0x12cc430467994ca 0x2e6c35648618a7e 0x20243c5880f100e 0x1ac427183aa928b)) (q (w 0x4e44e0c6b70d5e 0x14fc422865113c3 0xbb4180821b128a 0x25a411f89731766) (w 0x25ce4c38b5903f6 0x4e434e891b0d5d 0x194410d89e0964b 0x2c924f0c53f108a))) (q (q (w 0x14fc4f0830105a6 0x25143a98bb3045a 0x245c4c38b5912e6 0x25ce544859f0b8e) (w 0x206440889f914bd 0x251409c8b809033 0x245c5d6895d0c8a 0x171c2cf898716b2)) (q (w 0x29945b5459f92e6 0x245c4ac8693074e 0x167c01f871f0e42 0x7ec5df839a807f) (w 0x13dc4538603115e 0x1c8439187250a7a 0xc0410d870d0e4e 0x167c01f8b270d1a)))))) (q (q (q (q (q (w 0x1c9455c81a08737 0xe6c36f845105b2 0x1c9c48b803f0e46 0x1a4a01fc59f0e1a) (w 0x2114328872110e2 0x159448b87250a7e 0x1c74280870d0e4e 0x5ca01fc59f007e)) (q (w 0x19dc24d888f0a1e 0x193447a88bb0ca2 0x1b540de84e314ba 0x1274144847b090a) (w 0x1af4367891704f6 0x1afc0f086db0d8a 0x1b742b282a50542 0xa9c36b84f70d86))) (q (q (w 0xba0b9ca11007e 0x87c0ce82050022 0x14d42d4815502d2 0xe7c2ac830b0bd6) (w 0x22ec20b841b10e2 0x1a1c44c86510cd2 0x14fc25988450b6e 0x1b5c27b81730da6)) (q (w 0x1af43678295122e 0x1afc0f086db0d8a 0x1b742b282a50542 0x284401f82a70d86) (w 0x196411889788023 0x19dc29781a10afa 0x14f44ae8661108a 0x25e42bd402f8aca)))) (q (q (q (w 0x138c017417382aa 0x12f40b982d5111e 0x19a433b85590966 0x239442284170836) (w 0x14f429786d709ee 0xa5448b80110db2 0x1b6c36286bd0d9e 0xa9415086bf03c2)) (q (w 0xa9c36186dd0aca 0x1a12008ca11007e 0x2b1c4e3402f89c6 0x1d4c32d814b04e2) (w 0xfe1248b97139e 0x5ce0e580fb1271 0x1ffc2f780bd03d6 0xa9c479853d0f96))) (q (q (w 0x7ae4df8b1c833b 0x8c60be81a90955 0x24e403480fb001d 0x22ec11581e9040a) (w 0xb9c180821b0b6e 0x59432b856703f6 0x7ac24182311386 0x7ec1738301033a)) (q (w 0x1ab20cec2a711e6 0x73411541eb9382 0xb9c18042318cca 0x65c0eb8b1c8737) (w 0x143e429892488a3 0x23cc0ae82a908a1 0x23741cd8b5288a3 0xa9c4b388f3007e))))) (q (q (q (q (w 0xa9c4ec819c807f 0x27042288230833b 0x19440ce84890d5a 0x86c35884f7108a) (w 0x1acc1cd853d0abe 0xa9c48b8a890d6e 0x146c347803f0272 0x206a01fc1fb0022)) (q (w 0xb3a118c6b515de 0x179454281d70cce 0x145438e84e113b2 0x1d14328871f10e2) (w 0x13dc1d3853d108a 0x23cc39089590e4a 0x157c48b86931556 0xa9c2cb87230e4e))) (q (q (w 0xfc0088a110d76 0x1a441d386fc8023 0x114629781c2807f 0x1b0a144c4850511) (w 0x5645d0451b977a 0x17222bdc739054a 0x50c0ca41f783ee 0x2a613d80a8832b)) (q (w 0xaea15ec1070579 0x41c32e42bb820e 0x117e3f9845e8b2f 0xafa2cfc5491491) (w 0x11ac56a42bf820e 0x16a62338a7c88d7 0x1922234c469167d 0x153c50e45c78ada)))) (q (q (q (w 0x162600285888b93 0x12fa141c54f0505 0x150c2eb448f891e 0x175e1248ace897f) (w 0x2bca2f7c56f1235 0xbd445c4649828e 0xb062b682c08c9b 0x141232bc107116d)) (q (w 0x140c54b45058b1e 0x196e0838a1a8b1f 0x27ea32ec1471201 0xbd42ec4667820e) (w 0x1a4629f884e8bb3 0x27d235dc15f10a9 0x119c34446bd82ba 0x1afe27f8aba8d13))) (q (q (w 0x2702361c10716c5 0x14fc40c46c591de 0x4b617c812c8d9f 0x14c217cc5410c8d) (w 0x11741e945318a7a 0x191e279896a87a7 0xeaa2e4c2f70b91 0x11841cb43ab89e6)) (q (w 0xa0e17b8282872f 0xb02230c4671561 0x161428242c1820e 0x14164c3865a88cf) (w 0x1afa22ec45d0c35 0x2bd4367458585ea 0x273230dc81b1012 0xdac1e583d70626))))))) (q (q (q (q (q (q (w 0x25f401189ec8797 0x7be0f788be8cb7 0xe9235fc4e30fd1 0x145c29a8533053e) (w 0xe962ab855d0a26 0x1a922fec5fd0e39 0x1aba367c69d0ae2 0x1b560de8b5d0442)) (q (w 0x13dc05386731295 0x1fac3e884d30d9a 0x1fbc3e087ed0e2e 0x25a2053c011122e) (w 0x8b40ce828d033e 0x198c03e851f0de6 0x13dc4a586870c3e 0x1fac3e883b30a5e))) (q (q (w 0x1fbc3f687f10e2e 0x440fd83010d46 0xa9c3ee89170f96 0x1fc43af81a080fb) (w 0x1fac27b87ef0fda 0x29c03e82d305ce 0x18ba03ec9170022 0xfcc0978413002a)) (q (w 0x111c14780a30c72 0x10bc116823706e2 0x3cc1d9851f0866 0x1c5c3e887850a5e) (w 0x1cd43f187ed0fe2 0x168c351879d0fde 0x21cc30786630c32 0x1f2c008868712ba)))) (q (q (q (w 0xa9c03e87dd122e 0x1f60088b0f014e 0x44053c6c10d99 0x20e447b87ac846f) (w 0xb9417184dc8c5f 0x19ce1738a028c73 0x4c410186f30366 0x7ec353882500d2)) (q (w 0x164c45780110e2e 0x1fc43f5855f122e 0x1f43e580110fda 0x1c5a03ec011161e) (w 0xbac18046d9814e 0x594129873996ca 0x1a409882050de6 0x1fac0fd86a7104a))) (q (q (w 0x1c5c11b82a70e8b 0x1f2c0088593115e 0x2c6c03e8b75122e 0xfc4583883880fb) (w 0x1e7426986cd074a 0xe962d687350fde 0x1fa43e88b7f1025 0x4bc2cb80e301e6)) (q (w 0xe94154871700d2 0x22bc334860f0b46 0x211434388730b42 0x287c0518107114e) (w 0x25b414887850496 0x1fac58786a7139e 0x6a40cf85ad0fe2 0xa9418086a30436))))) (q (q (q (q (w 0x22aa154c07d0022 0xe8625e84bb0742 0x2a521d2c4e30755 0x297424d888f091a) (w 0xe7423547c189c6 0x23745cb81dc8f97 0x257240cc2ff03d2 0x138c2658645122e)) (q (w 0x175c23d87e90ac2 0x6cc40c83010e0e 0x7ec12486530b76 0x20660088b0f0fe2) (w 0x138c56b83ab0fcd 0x16842b281070fde 0x18ba427c7eb114e 0x8ac0f986a70bd2))) (q (q (w 0x7ec10d884f0fd2 0x1fc43c288a70b42 0x16b43f5807d161e 0x1f043f441f38022) (w 0x226441c84b30512 0xa9c5d084d303c2 0x19dc0f98301052a 0x229c42285a11232)) (q (w 0x20643c281070aca 0x16b43f887eb161e 0x443f787e50e6a 0x7ce154807d0a32) (w 0x2262144cb0b0f31 0x9ae43c826b1072 0xb9417186bb0d91 0x41c4d842a985f6)))) (q (q (q (w 0x158427182a90f0a 0x443f882d30fd2 0x11ec1bb85bc8553 0x245c0b287e71072) (w 0x2c3c4e78b9705ba 0x7d40cb45bd8022 0x17a624288d503eb 0x20e4317c66b0a2d)) (q (w 0xb4c17881b30bd2 0x1fac45385a10b6e 0x1e1408387f10aca 0xaa42de88250b5a) (w 0xbec2d687eb161e 0x7cc03e801103f6 0x1fec55687f280fb 0x277c4c888050ffe))) (q (q (w 0x7ce4ef87f7045a 0x1f9a154c1811385 0x1fc43f687eb08a2 0x1e04207878485e3) (w 0x202427f87b688a3 0x11f432145bd9052 0x74c0cb45e989c6 0x13fc3d6464385ca)) (q (w 0x112c58046bb8fce 0x15f454f85810afa 0x145c1d3866a8f03 0x2eea3e0c6c50966) (w 0x103c3e747f389e6 0x4fc35a47cf8fe2 0x29ac3f846db8db6 0x1fac09f86b08fff)))))) (q (q (q (q (q (w 0x261414646d78dae 0x2066328822d1066 0x2172414c8250fd5 0x1fbc3f8852f1072) (w 0x20ce5d687ed0fd6 0x9242438baf04e1 0x1f4429f8434909f 0x1f9c3f787f10ebe)) (q (w 0x202411086ac90a7 0x248452c878090ab 0x11f42e0478189c6 0x12cc28889f30a5e) (w 0xeb431645c189c6 0x14bc470851f0fae 0x170440587b30df2 0x19fc45186830b42))) (q (q (w 0x17ca28fc7810cee 0x86c22f86d1074a 0x17b21d2c2270452 0x17cc31885590966) (w 0x2bac1d245c1975a 0x7ec43d8977118e 0xeaa1d2c2270452 0x12cc27188ff1032)) (q (w 0x1e343c5852f08fa 0x41c3ca87910f1e 0x23dc59d462d90f6 0x1ffa318c4b30756) (w 0x1c72341c3a50546 0x1e0635686d3026a 0x14fc1d282a30dad 0x2a4437946d79012)))) (q (q (q (w 0x2a9457b85108f23 0x12cc415882d0ab2 0x18cc0b48af08fff 0x14d42f885eb0b3a) (w 0x216433483950ab2 0x211420f84190b42 0x14fc3f981e1114e 0x20e43d6879d0e6a)) (q (w 0x1f9c3f186c90d9a 0x57c57f41698aca 0x10644bc833c83c3 0xa7614f829d083e) (w 0xaf214fc3c3086d 0x1ada072c2d901ca 0xa9c0534135826a 0x1d8400887f085b3))) (q (q (w 0x78615281e08833 0x1c9438e817b0385 0x221438f441f8e42 0x1f4411682c08ec3) (w 0x15642968a3d0a4e 0x16dc34385a51076 0x1c5c41c853f0ade 0x1fac3f387ef0fd2)) (q (w 0x1f5a160c4870f0a 0xaea405c78b0ae2 0x84240cc2d30366 0x103c36441df83be) (w 0x1faa398c73109ba 0x1f2640d87c9081e 0x238a228c4510f25 0x100c148831b02ca))))) (q (q (q (q (w 0x1b32415c0bd054e 0x91c554429d853a 0x221603e869890bb 0x168414ec82b0539) (w 0x164c20388c5124e 0x20cc178895d0d0e 0x20e41bb852f122e 0x1fbc3f1879d0e6a)) (q (w 0x443f587e70fda 0x10643ad8699175a 0x674053482b910a 0x1c5c48b87ef16de) (w 0x67634c882b0022 0x1a64008891710a5 0x24dc16982e701c6 0x21b45d5830104fa))) (q (q (w 0x213c2eb82dd11ba 0x22140ce82490eb6 0x129c4bd814a85bb 0x2b1c5d58935030a) (w 0x1d4c5d78271138e 0x92444282dd172e 0x22bc3a2419d833a 0x1fbc3f6853d114e)) (q (w 0x1e143f584f7020e 0x4438b82d90022 0xb7620c819d0d32 0x1b040b285cd0d99) (w 0x1a9c4128069040a 0x229c457871709ee 0x41c3f787e70a7e 0x10643c287eb09ee)))) (q (q (q (w 0x5a22e6c6990022 0xa9c15282c1098e 0x1f42e682950542 0x41c3f584f70fde) (w 0x67434c80110f0a 0x1f616e85190832 0x1a643f488250d85 0x8da0b4c7850fd6)) (q (w 0x1c5c20c816909de 0x1a64008807d05ba 0x2acc256407d833a 0x1c5c16c807c82d3) (w 0x107a03ec6990022 0x1c943918905081e 0x277c0f98802833b 0x190c0e9890683e7))) (q (q (w 0x189c4c68a2a846f 0x82416542c183a2 0x1cc45d842d9851a 0x8a416c823b03e6) (w 0xb9c180821b044e 0x1f4244823716de 0x1d3c2f485c08477 0x13742f986d10bda)) (q (w 0x2b040d981c514e2 0xbec51c856710f6 0xa5415082ff054a 0x8ee03e823b05bb) (w 0xb342dd808b1639 0xb8c17288e68833 0x273c4b381750832 0x23e220cc24910da)))))))))) (q (q (w 0x92420c82fb159a 0x1fdc1d38ae28833 0x1aac0f988050ff6 0x8a416c823713be) (w 0x2eb4244821b044e 0x147a0f9c3010832 0x17cc368874f045a 0x5d414780530c72)) (q (w 0x189c1608215131a 0x2aac4d18b1d03a2 0xbf417382e305ca 0x159c43d81f305a6) (w 0x2eb4244885d046e 0x7ce03e84190476 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948624),(8,100611824271407),(23,20771662180299868307491891451347566654),(31,85768417189916),(32,12483256350),(50,8117486230121823314068),(55,122406174417886809864421391),(57,963870386016665623),(61,1425551),(62,12282347614),(79,56826155056903920744022156),(82,963870386016215063),(83,10201333791),(84,83568722632727),(90,828762948898070675),(110,34760565381074805980643366),(114,94905289075238411090255901),(116,85768014356507),(130,119859250954395),(131,516155),(145,1094475876803190950),(150,422000315732401271932901431418968512651291),(154,8321753113),(157,10470228065),(165,91819019944070),(166,94018043199622),(167,98416089710726),(168,124804368777350),(169,1393957206962846245367628086171025980195725326),(170,14905419600110310195234),(171,92918531571846),(172,95117554827398),(173,99515601338502),(177,194621209362531),(180,1040450824223269030),(185,102815948316811),(189,516126),(195,819750800968704134),(196,1035927981531660455),(197,9039940540592490430638),(198,1035927981128999046),(199,1035927981531652230),(202,1819518574713471015),(203,129207784276138),(206,73148498138451458625560606),(208,309521584070634995852744572988),(223,10994520702001000833034),(224,10994736874783114616842),(225,302093943871829718097587798078),(236,837765199746654346),(237,1053944579064430763),(238,1053937981860438154),(239,8633913992795529773222),(240,1089973376687399081),(245,111229809516666822274187280),(247,1067478468093370536),(249,8486344548204063498334),(250,1067482319471222954),(251,1941645),(256,1040455770481934478),(261,12550848575),(280,13577344130685902528560),(284,126452159619177),(286,1026919682966675598),(295,837769598330101906),(296,1089971177462849682),(297,8929061902373466046630),(298,1089973376620322962),(305,127243722429311588778786836),(306,102816753819818),(307,102816485294234),(309,313095337499378986584719855855079606698040),(310,794705),(312,133605830852786),(313,121508719665298),(318,1058472370967634059),(321,11437373169657520209951),(324,12618536781615085412374),(334,704099138011050564809933090673827469978251071198557279768517841744034125905862690),(335,1094495670428688586),(337,1094492919233421465),(340,1040455771018879144),(349,11585104750433446281258),(350,11585104750433446281242),(351,11585037196439035658266),(364,56826413432934087280435375),(365,8966176092744169619654),(366,8929260062406472032431),(375,11419297435355251057101802397398068619661736689695),(376,599232496750302436551631241278),(377,8412566580757278351528),(380,4192710258614144095408718211193115768867061794),(389,14499591248083033849922),(403,12027736546106405347334),(404,55501881161928667857851224503502848072),(414,2329668603827992449123508991316224334333540157312899424290),(417,968390482211307670),(418,601709891897330404602477609114),(420,1094503917571219657),(430,12175328519691929477130),(436,10201276503),(437,1053962723422060682),(442,1058466873409249419),(443,8255234144),(446,13624508557),(458,13577366650333038239821),(459,12987052816778924777545),(461,102816686669981),(463,111225787599531549473382477),(464,164715443065075300034691428554462762123281),(466,4746653355894254391310251893637214),(468,209),(469,13577348635934797389872),(471,2028466291749516060052333485178886),(472,2535600817311215543840439949131810),(475,282280555275775397087943393298),(476,12470512453668838203410),(479,118211795427475),(485,73148646149317537614151818),(489,8458542304514273450104985848602655),(492,133605831123122),(498,1094498966547349654),(511,68916704763853643288092819),(520,12765561280205473407007),(524,1094501165839081647),(526,10201276446),(527,8486051776838916309022),(530,14564376781),(538,330784038505651788419230822538409901785114),(546,119857237205085),(552,117660227149882),(553,1026942225773822109),(554,129207784677578),(556,14832844956),(557,2292184664666116030829683582632016),(558,309520677413163774677482979388),(559,1035926882221416550),(560,12765628834750780792858),(561,95),(562,12618090910408166268998),(563,309521584070648515997811310680),(564,12765628834200420605963),(565,12322888959833724805134),(566,12617969311018801094687),(567,166077403401646185465248023896401411293215),(575,194620672491619),(576,194621209395299),(577,16242262243),(579,15705358563),(580,16242229475),(581,16443482301),(583,297137347494716228791800496162),(587,127008962789574),(589,13577348635934796931113),(591,40378910950396946828510379765939011610),(594,886400735498758529248056172582),(596,73144144652805217972633656),(603,2454431560583041301546289728946210),(604,108203325463027739284398121),(607,36573843357957120254591001),(609,128108541436054),(610,15638003880),(617,14362542169),(622,98967590600824),(630,15906717868),(642,747786514375139103323181146126),(643,1026942225639629000),(644,1094493471136735379),(647,911193386760862707519299788848),(653,102264782725178),(664,4505254168279410255556399132841752717999538210),(667,170161456641856321438740209595631268388926),(668,16443654356),(669,16443408564),(685,1058448728716075162),(691,16242262139),(697,1099011912090706067),(701,8965950886369018593414),(706,2089320948200596116642836349575182),(707,2535605770280298477968316596682832),(708,1099011909875818634),(709,127005338452137),(710,12322934001327489499150),(711,1906744597028558015456429025345550),(712,8080516174183870578843),(713,15643388478538807754814),(714,14351864145614343323654),(715,11142315338119512449038),(716,14942159955973048975366),(717,14315123789751604543522),(718,15089887040847405711394),(719,11437499272096421175334),(720,3481969),(721,3514655),(722,3547451),(723,2535581007247571375893920432644156),(724,12322906976431257542726),(726,14362271840),(727,3547423),(729,2150183021712667094620374800023562),(730,14794739135668052885538),(731,15938536383718160580670),(732,3187043),(734,1884271),(735,3187015),(737,8560329705972183711912),(738,3350827),(739,32342381650910976496230442),(740,11437373169657520111647),(741,11179276412701096263742),(743,2292184663456304609848237603733518),(745,1094503917571096746),(746,14647165200672710262850),(748,2393596696664114799487050347364366),(749,3547447),(750,3416379),(751,886400735498758529246915125295),(753,3350845),(754,80273610948638),(755,2474746158743703448008567464280086),(757,14942313105852063088706),(759,35667259705234688779370543),(760,15052993570294320398402),(761,98967590600816),(763,3187019),(765,7969822201690302128264),(766,126449676247070),(769,3481935),(770,3514703),(771,35667259696244533498601534),(773,1040455773099180166),(774,2842967),(775,3449175),(777,3514711),(779,13356005721448725102666),(780,3416411),(781,13651680614313188261938),(783,3514715),(784,702641815480746012),(786,103371201321300480420937750),(787,96768768655499),(788,127001244287006),(789,1099011914909311159),(790,40213893525849599557332418325798969392),(791,13577312605488242491440),(792,911194595686718354244095049745),(795,36876296178307006592376863),(797,2941263),(798,1058470169058599051),(800,896305464738879200475201789994),(802,3416427),(803,13208413754460270772294),(804,247607957310063223079140941863),(806,36876037950893978760372238),(807,1053922586415644778),(809,1094478076094898346),(810,13909353998815282921552),(811,302093036956018485656063131674),(812,122408351372412926619615298),(813,73148055835457595490033799),(814,2028404386284037923462673126735878),(815,109412682375302),(816,3416435),(817,3449203),(818,129207784317098),(819,302093036956018486206422925338),(821,7584088145),(822,1094495119531794579),(823,911161652162949919973512552528),(824,968375087236792473),(825,120409073991837),(826,13355929156955920621615),(828,11142328850567662002218),(829,14056968488199786315838),(830,916113412504594915006008148018),(832,302093037066712479041694851134),(833,2709859084136574767548517445229365453139132510),(834,2535603293493636254492482014511166),(835,15495814525949131341886),(836,2454456321499705461409618837618702),(837,34760417753075723381891134),(838,103915124400158),(839,10201341983),(840,299614738804488115304308080678),(843,100949254004974105169363023),(844,1425454),(849,1753174),(861,15435948128),(862,69519950035413761118060678),(863,1053911039865626720),(866,13577857547090400772112),(868,98967590600800),(871,119859250683920),(872,1053941280395296874),(874,8633913928465642807339),(875,330793345231515474554262383450850073641054),(876,1245280),(877,10201530465),(881,1026919683100868776),(899,1094498966815842487),(900,1094495120404078731),(916,8670987648018593210506),(918,837749804301860922),(923,80273610948704),(924,101167217885341),(926,8633918497494601515146),(928,1053958323832209555),(931,7342534367140935344304050072412187),(933,1062978716488294539),(936,12215238719),(941,15436464239),(942,133605831188693),(943,14631010397),(944,747786512751789624077268008974),(948,126458199982199),(951,819754099772031030),(960,15436284006),(968,85772108242972),(980,104576031414278396255363103),(988,133056342974542),(992,111229809025770064844742704),(994,14315123807345938333762),(995,15436013598),(996,14362214489),(997,100949475365900790123339790),(998,8634098644228005576842),(999,117656066662489),(1006,16242131067),(1017,2474753588802491960462753829208120),(1023,34349392301697869285126405178398000854771276644399),(1029,1035947773545898086),(1033,8966176086145354850458),(1036,11585406552635603378226),(1040,128655343706218),(1042,95665095704625),(1043,12322934001327489499206),(1044,11677728817),(1046,13208400242012188368931),(1047,108203325463028289376108614),(1048,747749031476021552104815714321),(1049,73148498084407713341095992),(1050,104577802436819111333552210),(1051,108505150873358202770341902),(1052,126451421356128),(1053,3449209),(1054,837722313356206107),(1055,129208119345182),(1056,1026940026482163865),(1057,13872496542763753201752),(1058,15237560108917197619262),(1059,1040456873416392902),(1060,8633913992245169733770),(1061,302093036956018486206422990874),(1062,2474753588802602672452393478111288),(1064,36574286196931022469922886),(1066,126450682699823),(1067,6510223390),(1068,3481959),(1069,127008761110703),(1071,111225344864159682556985361),(1072,20273181387089707052892361249954070575),(1073,584376615431939793531317059724),(1074,1094475876802961555),(1075,73450766883216111613165715),(1076,1058448728514674830),(1077,747749032988717620942231429162),(1079,828762948495417479),(1080,111225640025575111036100625),(1081,15790962431128484167742),(1082,1058439924568932382),(1083,8412683683694915035271),(1084,15436791927),(1085,15705358447),(1086,115459191160925),(1087,14362787959),(1088,15436529783),(1089,13577312604388730871887),(1091,1044962120431952007),(1092,1094477525801844870),(1093,1094498968695120022),(1094,16443408569),(1095,14020088512500382261301),(1096,13392885701546242457662),(1097,12618090910408166268950),(1098,837771247731761298),(1099,517290344743235864994702917160069933506608),(1100,2474753588802381284501911199268920),(1101,3514721),(1102,2744623),(1103,3449143),(1104,968374537145409671),(1105,3383643),(1106,14631256187),(1107,15643401989337689866299),(1108,80273610948732),(1110,1094495120471548102),(1111,3481903),(1112,16617114724944771795730637837180223498),(1113,2028448957264014187361744988487686),(1114,12214788174),(1117,3547439),(1118,2393596706639118028016075976294470),(1119,1026919682631098536),(1120,117659958714422),(1121,916112505662633731795905634391),(1122,3416445),(1123,98967925784622),(1124,2535600816102142132265419658395682),(1125,111225787599529900205940815),(1126,12214788126),(1127,909342),(1128,1062978718233223343),(1129,12214788192),(1131,3383631),(1132,1094503917571162290),(1133,101251891319779729364008998),(1135,8929260079443331440723),(1137,886401642488316187993707167782),(1138,309521584070634995852476137528),(1140,309519165923820841466545766479),(1141,8080597228530393317516),(1142,16309330130),(1144,8375655076012326510764),(1146,3383659),(1149,8080646800016091431062),(1150,8486484158686758821927),(1153,164713282278461703394822068178980731805706),(1154,7852679198),(1156,747749033136291575730863915022),(1157,119308287025286),(1158,309520677302469803284835729470),(1159,114852565098911132447154205),(1160,129207784136843),(1161,129207784038539),(1162,916112505662629218849355423799),(1163,516143),(1164,3481963),(1166,133049028091982),(1167,7416487435123968778406),(1168,14020088508102268911676),(1169,1094495120404332698),(1170,13577366650333239574576),(1171,3449191),(1172,118211594215559),(1173,1026942225639637192),(1174,1026942225236975816),(1175,128452869835063674763034666),(1176,896342341883292443312474710090),(1177,779209057533853835),(1178,1094477526070509718),(1181,14564253847),(1182,133605831114962),(1183,1094498968963555482),(1184,8966144560948835467414),(1185,222109000056931),(1187,10469998623),(1188,2474746158743703583135799550918682),(1190,309520677191744295698673778750),(1191,2028466290842674116885172300431366),(1192,1053963273782313164),(1193,1035927975088218151),(1194,12765709902292852490266),(1195,102815746990234),(1196,3288719390),(1197,1035946675981140168),(1198,15348240573359454928958),(1199,15200680133768086650940),(1200,127558852821127),(1201,118761685926023),(1202,130870573684138420438614038),(1203,1094477526137757831),(1207,7969961829223346929810),(1208,2535603292889062664220725840937040),(1210,15200554017583746711632),(1211,837768498281513018),(1212,2535581007851665260734022372622370),(1214,118211594018951),(1215,1058471821681836236),(1216,102816283861146),(1217,1040449725516931207),(1220,1040450275608289415),(1221,517287686287244295162772619581169108484176),(1222,792729753094414482),(1223,7261394826717245441077138673819695),(1225,111225787599531549674766416),(1226,224308023345251),(1227,103366642786331),(1228,126452159406151),(1229,7627097171416302116710106792591401),(1230,792729752087707787),(1231,8929264583050610270409),(1232,8966176092744169717970),(1233,828762948562706567),(1234,1094504467595583690),(1235,1044962121573015718),(1236,100949364644907249755070534),(1237,930968692939112474409955991640),(1238,1026924630164873355),(1239,118207567044679),(1241,127008761258150),(1242,16443408573),(1243,8966180598543021744346),(1244,1040450275608019079),(1245,8929066404872709161106),(1246,846779546028187787),(1249,127008760987814),(1250,136128068501605072126751667825461470355474),(1251,124806650757288),(1252,129205167038618),(1253,129207784399023),(1256,119853948862539),(1257,8929070911221921120426),(1258,2474746160557867156877481502982206),(1259,127006881423459),(1260,1040432681274515591),(1261,1094478076094898330),(1262,102266795712559),(1263,8412557571359201657000),(1265,8670987639222433071242),(1266,8412701696994047139994),(1267,14020088512500852293692),(1268,851282596369686674),(1269,1094495118525022355),(1271,1040456873416532166),(1272,15200662117170553880664),(1275,8965964399367460831366),(1278,123615100291544634567647238),(1279,122407096840658888262115334),(1280,119858981978175),(1282,1053911039865626654),(1283,1490998),(1284,133605831155925),(1285,1094503917571219669),(1286,120960977551507),(1287,1094478076094881962),(1289,1094478076094660755),(1290,972895727079514247),(1291,1040428282691272873),(1292,96768768532615),(1296,16241303582),(1297,972895730300936330),(1298,113643491687329515422146616),(1299,130870278536229392593797134),(1300,986399381686542483),(1302,98416425255046),(1303,8966135548799832473746),(1304,114852565098911132379742253),(1305,1035946125889290374),(1306,1094498968963571890),(1307,73450582456316567458594962),(1309,1040432681274695830),(1311,8523413684433464967302),(1312,8523422700980582056135),(1313,102258474098735),(1314,126035018231867612016033842),(1315,2474746158743703448004168880832550),(1317,128107534688406),(1318,13060772240176380764199),(1319,1058470169796755610),(1320,127008760782983),(1321,1040450275608436886),(1322,1040455769877831815),(1323,599229175598864247485581377675),(1325,1089992620221554834),(1326,109412398870107956040917039),(1328,129207784546474),(1329,1094495120471548039),(1330,385039),(1331,990912328102273181),(1332,1491007),(1334,1058466323049701515),(1335,1058442130840731787),(1337,1026919682966675591),(1338,8412526043962652614802),(1339,68915671624574580309745810),(1340,8412526042313250930856),(1341,98967590600734),(1343,12483739711),(1344,846779546095444138),(1345,133605830893746),(1346,129758144512139),(1347,8634121186418619629703),(1348,1278049),(1349,1094503917638443174),(1350,995415378779332754),(1351,7969898747490334834823),(1352,702645111263797276),(1353,224308023312483),(1354,282281160255261575416230772770),(1356,8966153565944704819334),(1357,1022416083339305128),(1358,981884786002575423),(1360,819711762869313590),(1361,2028466291749516073564784185065478),(1362,13577312602188096602159),(1363,120410617364555),(1364,968375087236792467),(1365,12685107230),(1367,15704383535),(1370,983137),(1371,119853277749278),(1374,7969961829223145488518),(1375,62127843033105),(1376,56826413437437686773571754),(1377,13577312605488510533662),(1378,15704481888),(1380,1099011913835569335),(1381,972895731106341011),(1384,56631291994183),(1385,73450914497709894297575559),(1388,117570471193471488694116358),(1389,123315045737123898500644930),(1390,123617129618052973334986786),(1391,12349472829),(1392,128452869835063674763231274),(1393,309520677302469797786337919024),(1394,20106601885204116591857456178595725346),(1395,309520677302469799986300674090),(1396,8966135553199758000274),(1397,13614260141229639188539),(1398,117570471175457090184601610),(1404,8966176092743229816966),(1405,129206173704365),(1406,1040432681274704047),(1408,1089956879851757596),(1409,15705260155),(1410,1094478076094881946),(1412,12618523254323059023903),(1414,1058458625931436205),(1416,909419),(1417,128104380047494),(1418,104576695600647841765384221),(1419,15435948079),(1420,126456051982423),(1421,909359),(1422,828762946549137542),(1423,119853277749264),(1424,70730203759347282951561278),(1425,443219410655591433639253467162),(1428,1693419988264460376),(1429,100066028085276),(1430,8043744286519219970071),(1431,136128068440738034159215693611858126782470),(1432,119859250946183),(1435,842259452384034912),(1436,34760676020988159155691546),(1437,128651249950798),(1438,37361631687044376361803788271953516418055830519830),(1440,1026919682966642856),(1441,126456051982451),(1442,1278076),(1443,128649974784031),(1444,15704342625),(1445,102261091418143),(1446,7516987423),(1447,119858982215770),(1448,127008761061545),(1450,14630527066),(1451,8523413675636835025030),(1452,15704998011),(1455,12214829175),(1456,15704481822),(1459,102258474082319),(1460,13577312603837364043806),(1462,5234892847),(1463,156),(1464,1015905),(1465,794702),(1466,16241868923),(1467,102266796171322),(1468,14630739984),(1469,15368724511),(1470,1035947769452257382),(1471,8670956114573656211590),(1473,12214788208),(1474,981886985562972214),(1475,1245281),(1476,1094503917571096749),(1477,117658214129692),(1478,11142815254721520328742),(1479,15704367182),(1480,14020579405408447873084),(1481,930967483902603390338627993681),(1482,1393962652810188412132481320961990973362733118),(1484,133605831155922),(1486,990887036314615947),(1487,66800715464475091397607563),(1489,8523418197380820164758),(1490,981886981669904411),(1491,126456320417850),(1492,119311239938185),(1493,1022435325195247754),(1494,16242229367),(1499,1058470170803527819),(1500,119859250683982),(1503,130304007585960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570691,get4 s2570691 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570691 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6211bc41905b9 0xc04113822913be 0xa3451682908477 0xbcc4d181750c4e) (w 0x7cc3f2823b05fa 0x29da0f9c07d046e 0x6041468afd048e 0x23c40e28ac0846f)) (q (w 0x125411b82ff05f6 0x7ce03e81f310b6 0x2eb4083862d0f25 0x21ec09c81ea846f) (w 0x2054271823083d7 0x7ac0ce423b9046 0x19842d0861b0476 0x21ec11b895d0b26))) (q (q (w 0x7cc5ba821b048f 0x1a3a160c6a3175a 0x7540ad819d0172 0x23412982c10cca) (w 0x7cc5ba807d0516 0x2e611686a30912 0xa441048197048d 0x2dd403e82270436)) (q (w 0x2e45d6848903e6 0x7aa05cc6a3045a 0x7ae43d85930b42 0x67211dc23b1035) (w 0x164c2d0823b03d6 0x8240cb887b046e 0x86c35180b9051a 0x7cc5ba807d044e)))) (q (q (q (w 0x107a05ccbad0912 0x1b120f5c41d1442 0x201a123c4b310be 0x8ec123880f0a1e) (w 0x164c33085a10c36 0x2dd443d823712ba 0x3045164237975a 0x19940ea82090522)) (q (w 0x122410d822d046e 0x19c434781ea846f 0x7cc5ba80b9046e 0xe9426e40b980fa) (w 0x1a720f5c229044e 0x1e543c7878b0c62 0x184c2d08873020e 0x2d6420783ef0c22))) (q (q (w 0x2bac11d423790f6 0xeb411b88230f26 0x8fc1f2852b0146 0x7cc351887903d6) (w 0x121c05c807d0436 0x14fc0f5423790f6 0x8a4113845f09ba 0x24943e0880683d7)) (q (w 0x164c2d086d70d06 0x8ee43d8b590436 0x14fc356813f0da5 0x146c08386db0476) (w 0x8dc0f582a304da 0x4fe05c807d03e6 0x229c35585a110bd 0x17cc37184b309e6))))) (q (q (q (q (w 0x25dc463845f09ba 0x89c10d81fb047e 0x4e40bd41eb8452 0x3a11bc1070d3a) (w 0x49409c808b0092 0x10fc5b7841f023e 0x9b4296827708f2 0x226c1f783ad0a52)) (q (w 0x22e05188730c26 0x2074407899910a1 0x146c2b985650a5a 0x316351840f018a) (w 0x7dc02d80fd16dd 0x21940a5836509b6 0x8dc04588a5018a 0x11ec106817f051e))) (q (q (w 0xa341048197138e 0x7cc05c887903d6 0x1f41148227027e 0x3162de86a3081e) (w 0x8c428b84b512f1 0x22c2d08409081a 0x41c2b283a7114e 0x20343c986b509e6)) (q (w 0x1d243d288231036 0x65c4e38257018a 0xa3c146817f0412 0x7cc351887903d6) (w 0x1f411482270436 0x1372045c13f0172 0x8fc0f5845f0a7e 0x2e1a062c229044e)))) (q (q (q (w 0x2e404580c50ce2 0x852045c1f300fa 0x22c18040b980b2 0xbac3558a788117) (w 0x6745b7813905da 0xbf40f98b7503c2 0x316351807d0116 0x5d43468b7b14f1)) (q (w 0x219458e8627027f 0x2dbc5c382ed05d6 0x22c17e89a3018a 0x92c55440c580fa) (w 0x2f409f829082eb 0x2dbc5c382ed05d6 0x22c17e807d018a 0x2d443787368117))) (q (q (w 0x2a1426c81c9117e 0xcf427084e30fd2 0x20cc29784d30816 0x78424487ed05e2) (w 0x1cd43ce87e30fca 0x211433b86511072 0x1fc43c28565020e 0x1f9c29f87eb09e6)) (q (w 0x18ba05ac6a30fde 0x3163f380bd89e6 0x189c0b28ad111c5 0x14fc39b80c50436) (w 0x70a062c7e709e6 0x15cc432852d09a6 0x1a8c06287ea827f 0x5fc0918a72818b)))))) (q (q (q (q (q (w 0x2d409f80c51346 0x194441c87e500fa 0x41c3438927108a 0x1f9c29f87eb09e6) (w 0x7cc3c285650fde 0xa7205ac08b0fe2 0xbc4419852f080e 0x1cd43ce87e30fda)) (q (w 0x211433b86511072 0x13cc0838687124e 0x1fbc3f3853f0fd6 0x1fc40f987850aca) (w 0x1fa4335890c818b 0x594250847b0c7a 0x14fc05e821b0c4e 0x19443f8873709e6))) (q (q (w 0x13cc3438927108a 0x29ca05ec53f0fd6 0x2f445089a3047e 0x159405a80c502ea) (w 0x1fbc3f38839020e 0x1fc43f587e50f0a 0x22e0f9807d0116 0x11c027811b16dd)) (q (w 0x9a417e8b1d14de 0x125453a823f0906 0xa3457e8a3b011a 0x22c03e818110b6) (w 0x2d44ec8b86816b 0x13d43d640b58116 0x1474330895d018b 0x1fb4083853d0a5e)))) (q (q (q (w 0x1fc43f587850fde 0x29d411f8b75016a 0x8b4046847b092a 0x28ec146885b15fa) (w 0x7cc03e808b0302 0x22c1538b868117 0x48e0a68196816b 0x2fc29483df0685)) (q (w 0x2fe1e285090496 0x5fc50c8a15042d 0x9ac20380bf017a 0x14fc27987f31066) (w 0xa5403e87e71072 0x1fac04582a705fe 0x41c3f885650fde 0x2f60f980b50f0a))) (q (q (w 0x15ec14985231305 0x2b9c2d680bf1756 0x6cc0e484830fd2 0xaa4313821108f6) (w 0x1e1436480bd0302 0xa9405a87f10fd6 0x22c15082ff054e 0x35a045c07d03e6)) (q (w 0x1f6a05ac0db1216 0x18f205ec78f0ae2 0x14aa05fc1d50cca 0x1ef209fc0910126) (w 0x1045b380770aca 0x6763ae845682ff 0x11e44aa836f096d 0x188c30c85350a66))))) (q (q (q (q (w 0x21144ae884d1132 0x259a0f0c4430a7e 0x1432d41eb8e0e 0x240818a5683e7) (w 0x8361fd843c8207 0x552118c49713dd 0x1e5c3da85eb036e 0x25441b28436836f)) (q (w 0x8ee0de84ce846f 0x1152039c0a900e5 0x2a63ae893d125a 0x48a123c4150d8d) (w 0x55c4e1412382b2 0x544091414b8296 0x55e52088ac8247 0x36406f826f0141))) (q (q (w 0x5662a187728143 0x205c3de84610fc1 0x9ae1bc836684a7 0x9be58884f51021) (w 0x9de011801f0805 0x1c5438886070e3d 0x118c079842e8517 0xa3e5b987ac851b)) (q (w 0x1c82149cb870db1 0x4e435b429d969a 0xa8e5b887f08543 0x19dc4ae89211705) (w 0xa9623188a30c32 0x133423082b51241 0x211448c861f0cee 0x138c08388a710e6)))) (q (q (q (w 0x56440a42a788c6 0x1f6c3d4872082b3 0xd5c3a384608553 0x10d2160c8f51146) (w 0xb6623181071646 0x115a16ec49512fd 0x81a178c30d061e 0x118c0b7854d0b96)) (q (w 0x12141bf819c867b 0xa843f8419d936e 0xa9e1ab82a68543 0x1ed21a1c4630b4d) (w 0x16a2137cb1104de 0x19dc1fe88d70636 0xe641a18921075a 0xd0e4698b8302b2))) (q (q (w 0x23340ac82a50f51 0xa9c15442a5820e 0x4bc03b81c0854f 0x21404085c50cae) (w 0xd4c16b83b70be2 0xa341e9841706b2 0x1a041cb80f30822 0x1fd440888150e3e)) (q (w 0xa3c59082a70fd2 0x16bc2d286191136 0xf9c2db895d10e6 0xabc45281070a32) (w 0x22d2040c46304de 0x123a042c4630116 0xd040cc898b0e92 0x19dc23c8511124a))))))) (q (q (q (q (q (q (w 0x138c16086230ca2 0xb5416b8399093a 0x234c4408b8302b2 0x214231808b0686) (w 0xabc452843f0102 0x1544486408184de 0x118c1cc8681005e 0x2140458b4e810b)) (q (w 0x1f6c3ef87d90fa2 0x10fc13780810f56 0x118c15788a5020e 0x5c60b888e28103) (w 0x5ae14c816b0509 0x105c4a7832502e1 0x1c143858537072e 0x1c8438c871d0e22))) (q (q (w 0x10bc21680f50e2e 0x22c4ad83ad051a 0x257430c82f1087e 0x1a1c49388731136) (w 0x2294040819d0b7a 0x3d62318107055e 0x1b1a0b8c29d0fd5 0x7063d68711026e)) (q (w 0x3d4154cab50fdd 0x3d4045888081eb 0x3d62318081033a 0x25e42bf825d0ab1) (w 0x120425081930762 0x145c20b87c50b72 0xe6429b8883072e 0x19a449383950fa2)))) (q (q (q (w 0x1a1c462889b0ca2 0x10fc4ae8873108a 0xabc45281070a32 0x1ccc3e9879b098e) (w 0x1f5c25987ab09ea 0x1f7c3ed8081033a 0x1f5c29f846301ea 0x20407a87df033a)) (q (w 0x3d607982d88103 0x1324465831b13ad 0x235c47a85a10b52 0x138c1cc86770cfe) (w 0xf4a0c9c3571242 0x281439043258bba 0x20604082a28683 0x3d21a1c6bf0fd5))) (q (q (w 0x3d63f387170a7e 0x2574231808b11a5 0x10fc38b84110c32 0x1fa41ab84fb020e) (w 0x22943e884630f5a 0x2bb459e4353855e 0xe8c3e285f10a52 0x14b4299835b075a)) (q (w 0x2e54208828d08f2 0x1edc30c889b05ae 0x3cc4ae887305b2 0x1ed438888b50ece) (w 0x1ebc3cb872f0f76 0xf74045845706da 0x2294040840706a6 0x118c21f8107055e))))) (q (q (q (q (w 0x1864153881085b3 0x118c083895d0d02 0xe641608974854f 0x2e0c0ac82a509c6) (w 0xd4c04582d9054e 0xabc4528081080e 0xd4c5aa8463087e 0x1ac0a042a584de)) (q (w 0x166c2d88aed025e 0x24f423d84b90b6a 0xb5416b8359075a 0x3d40798411051a) (w 0x18642d189270e2e 0x1db44ae88730d0e 0x1eb43f386bb0fde 0x1f443f1879d0e6a))) (q (q (w 0x32415788a5020e 0x326231808b1102 0x3d63d583990fb5 0xe1c0f08903025d) (w 0x104416a82d706b2 0x20243ba80f307a6 0x206c3fc87430f46 0x17745b986810e42)) (q (w 0x11e42d1895d0c32 0x41c44088731136 0x1a043ed414188c6 0x3242de81410f56) (w 0x41c213808b1102 0x42c20382af114a 0x1164178819d08c6 0xa9421f808107ba)))) (q (q (q (w 0x5061d686068193 0x22c5af86811039 0xabc4528107087e 0x3243f887bd080e) (w 0x21da040c4630102 0x23429540c9865a 0x3620f0c401145e 0xa32152c099016e)) (q (w 0x22542fd428d8ae2 0x5043fb42a7849e 0x62a0a0c7b111da 0x2e420c5c62b0492) (w 0x118c13788b50cf6 0x191429689308493 0xd5c4ae802f0c0e 0x5bc34d42c188c6))) (q (q (w 0x71437142d98d5a 0x2b2c4b7432d8486 0xd6e4de89f686a7 0xcb6167832d0599) (w 0x24d21b3c8890e79 0x532060c1850182 0x194c4ed805501ee 0x19dc4c588ca830b)) (q (w 0x192c47a889b0ca2 0xdbe231839909c6 0x257416686191069 0x9bc12488b505a6) (w 0x3dc0a8424988c6 0x1fac46982c0874b 0x20421dbc7f10fd2 0xcc444343d38732)))))) (q (q (q (q (q (w 0x1ed459d84ca87cb 0x12ba206c26f0f7a 0xb2a208c3310306 0x105644480f7029a) (w 0xe921adc9bd06b6 0xd5c1e943a581f6 0xf4e2318391071e 0xf4e1e9889d0405)) (q (w 0x1cf220cc3430fe1 0xd4e4b783530012 0xd9c20ac0fb0829 0x10765a7808486cf) (w 0x1d8c4ee85430581 0x1e543c787930d32 0xb06137877f0f1a 0x1714396803b037d))) (q (q (w 0x24f42088635078a 0x11ec0b181e50eba 0x64c1b78617099a 0x1e4c3c2835709c6) (w 0x1dfc3c687950f1e 0x12741378519087e 0x6b4180419383f6 0x60c25684c50452)) (q (w 0x64c173835b0662 0x1a6400882c08327 0x10320dfc4630f0a 0x118c13788b51122) (w 0x86c53283d283cb 0xff4156831b0736 0xb3c0d9826f06a6 0xb063a8869905ce)))) (q (q (q (w 0x1014532831b07a5 0x46c1cd80cf0436 0xb041ee8427055a 0x11ec29181e5076e) (w 0x6cc166826f087e 0x1d4434c82e7059e 0x4b40b689fe8583 0x227c4578633085e)) (q (w 0x1a1c2c981630c32 0x1c443b381e512ba 0x9bc3cb872f116a 0x2d441cd41e588c6) (w 0x12c509809f055a 0xb341218367059e 0x12c16082e7082a 0x61420a8367059e))) (q (q (w 0x150c0a042c185ce 0xb0445f84dd0ede 0x72c0c2843f0ea2 0xb341218367059e) (w 0x64c0df82e7082a 0x10fc0408b0305e2 0x6dc0f2414188b2 0x11e412483a3045a)) (q (w 0x26e42028407075a 0x126c43b80bb06da 0x194429a85330382 0x22d442286850c46) (w 0x1ec43dd8b3b0f6e 0x1eb43d7872f0f7a 0x118c198849d04de 0x26e405d8b86830b))))) (q (q (q (q (w 0x10fc581826f076e 0x25742e38158836f 0x10bc16586190366 0x2ec20283ad0a46) (w 0x38c0db83dd084e 0x61419882f104de 0x10fc28c8b030182 0x109a0c2c46308f6)) (q (w 0x258c20283dd0176 0xb9c0c28846836f 0x211a0c2c2f10662 0xb9c0c282cd0a46) (w 0x6fc06087510d32 0x6dc21f80811606 0x115c18a82f10662 0xbc40c981b707ae))) (q (q (w 0xcc40408b0308b2 0x6cc54040c18282 0x11ec26284cb0452 0xd6c0c18411150e) (w 0x2a7420e414185ce 0xdbc0a087570022 0x1f7c27182f10fa2 0x1f843c187d90fb6)) (q (w 0x20421f80c10f56 0x118c1378b0308b2 0x168446587848183 0xd5c259842d0c3a) (w 0x1e543c787930f16 0x118c21f877f0f1a 0x616156839a8283 0xcb41218a75013e)))) (q (q (q (w 0x186421780e3059a 0x7ac4408a6912ba 0xb9c243826f06b6 0x4b43b3409f88c6) (w 0xcf43b9412d92a6 0x4b43038077100e 0xb3c16681b3045a 0x227c457842f01c6)) (q (w 0x257434385930c32 0x2204534828b0d32 0xe04173809f0316 0x10fc0a08457062a) (w 0x9bc58184590102 0x1d7449e83c5075a 0x27e23180c1090e 0x25c4296862b1401))) (q (q (w 0x14fc3e880850732 0x1f7c3eb84e30966 0x1f843c187d90fb6 0x20421f809f0f56) (w 0x304243826f1606 0x3060e8814c813f 0xc2c27485d10449 0xe5428885170972)) (q (w 0x194449384170836 0x211434386810272 0x1e1c3b1870d14d2 0x13d40fd87950efa) (w 0x1e3c25987850732 0x2e9c23d808b08c6 0xbc40ce80a90f16 0x1dfc3c4809f087e)))))))) (q (q (q (q (q (q (q (w 0x118c0408793114a 0xf5c1ee895a825b 0x105c10e8ae48283 0xe6434088610ffe) (w 0x50422b836d0f1e 0x19443348927072e 0x21cc42286871136 0x2e9c008876313ba)) (q (w 0xbc40ce87850f16 0x1e4c09686990a06 0x1e1c3be8795114a 0x20421f872b0efe) (w 0x2342096c463013e 0x2a020c5c37f06f2 0x90c1268a7505ce 0xb741eb83e10a52))) (q (q (w 0x11640e9818b08ae 0x35a0c9c12d013e 0x109c446801d07f2 0xeb44ad8529036e) (w 0x38c0898415085e 0x504173843f059a 0x86c33c41b788c6 0x1b8c4ad8427030a)) (q (w 0x2c3426d81b30a46 0xdfc0a085bd0152 0x1ab20dfc24306f2 0x79638e81c18272) (w 0x186445781bf036d 0x16f4440895d0b26 0x6de23187510d32 0x1fc4393813916f1)))) (q (q (q (w 0x50422b81b70ac6 0x4b404f819d05e2 0x115a096c19308b2 0x2b220dbc315062e) (w 0x4b20dfc3d707c2 0x118c0c981b700fa 0x20240b7877480fb 0x1dc41b84a0825b)) (q (w 0x136c3ab81b302de 0x115c1bf83790316 0x1f5c0a084b308f6 0x1f6c054871514d2) (w 0x2d3c178819d0b7a 0x1eac3ea809f0fbe 0x1f43b580810f06 0x62c00887568153))) (q (q (w 0x2a40df87d108ae 0x20404f807d0f06 0x118c4a4401188c6 0x20648e87ba80fb) (w 0x27e2a18549103d 0x27c3bb853d0ef1 0x2a623183ec813f 0x10c2097c463025d)) (q (w 0x118c216414188c6 0x64e23184788317 0xfca0cec46307e1 0x118c1f741b788c6) (w 0x7ae2318432837f 0xe3a112c4630719 0x118c1c5424988c6 0xb0623183908517))))) (q (q (q (q (w 0x179a16ec46311c9 0x118c22d431588c6 0xcb62318844862f 0x16da1a9c4631099) (w 0x118c343435b88c6 0xdb6231895c86cf 0x164a1b7c46310e5 0x118c194438b88c6)) (q (w 0xe3623186568653 0x24321c7c4631351 0x118c06e439188c6 0xede23189d481bb) (w 0x163a0e1c4630385 0x118c34243d388c6 0x68623181a087bb 0x229a1f0c4631095))) (q (q (w 0x118c57343ed88c6 0xfc623185ee87df 0xbba1f9c46315c5 0x118c4c542ef88c6) (w 0x10462318a4687f3 0x161220ac4630c99 0x118c333441d88c6 0x109e2318b38883f)) (q (w 0x12a2216c4630fe5 0x118c017442f88c6 0x10c62318536805f 0xa22219c4631131) (w 0x118c045428988c6 0x10d6309819c8117 0x1ce05280730e15 0x632052c321036d)))) (q (q (q (w 0x1e410b40218042 0xd440c540798c4e 0x7ce00f81f2886f 0xf4a22bc31b0491) (w 0x1aca1e9c357037a 0x116639187ed0272 0x248222dc0770491 0x20c459445f887e)) (q (w 0x226c0c9408387a2 0x118e20783d186de 0x11e609785af06b5 0x1312240c0091339) (w 0xd2c01c448f82be 0x12560de838c8073 0x245c27b82211061 0x126e0f3859c892f))) (q (q (w 0x1f222fc2d308bd 0x40a254c5690766 0xa1a081c1dd00b2 0x40c0ed41dd846a) (w 0x1e2c20a87628207 0xecc0db44b58a0a 0x13265be880e896f 0x16f226ec5a10715)) (q (w 0x6da277c26f090a 0x29141b645058c26 0x7ac2348b2e8a13 0xc7430c8449088e) (w 0x11bc1b686070646 0x12341db446986ae 0x524267450f8926 0xc0c234451b828a)))))) (q (q (q (q (q (w 0x146c1d9846f0a1e 0x158c1ab836d0c8a 0x11be03b812e88d3 0x7ac0978389036d) (w 0x143e497838a8713 0x71417282271501 0x147e48c838a85cb 0x1584271832d12bd)) (q (w 0x19c22b84ac8a6f 0x5e450b82190352 0x85401082108433 0x115e302836e8043) (w 0x13ec2b683570a1d 0x158427e832c8a1f 0x15a6280886a8aa3 0x1c8c1d9835703d5))) (q (q (w 0x15ce38887150e3e 0x81410386d51485 0x15b422b86968af7 0xc8421a836e8aff) (w 0x14bc1ee443589fe 0x13c41b745858abe 0x147e28f84ce8b1f 0x11940ce8b2d0e29)) (q (w 0x1f6c079878e88cb 0x10e621c87d08b27 0x14722d3c96506b5 0x8d41c645ad8a5e) (w 0x13cc1b7438d8a92 0x6dc1e783b88b63 0xbdc0bd41b7833a 0x4043a0836a85ef)))) (q (q (q (w 0x13041a741018012 0x36c1a5892a8773 0x1dc160434b81ae 0x13061cc83f2879f) (w 0x6fa25bc321096d 0x136a2dac43511be 0x2adc38b45b786c6 0x9b433587ea8b77)) (q (w 0x17062b887d084db 0x14421cec39d0491 0x11e219bc3370676 0x22c534433b85ee) (w 0xb1e163859088f3 0x7ba2e2c40f1085 0x2e8c24341ef8932 0x1bea24cca350786))) (q (q (w 0x1b422e3c6e90ade 0x7ec46382290ac2 0x1abc09e87e88b97 0x15845a2413d8df6) (w 0x1736173813d827a 0x2c0c16680ff0279 0x4f65ac85cd16b2 0x173632785611151)) (q (w 0x3922c4c0090b11 0x140c22d40e58aca 0x15a617a856888b7 0xe721e7c503079d) (w 0x13cc471439d89ea 0x175e29e867c8ba3 0x5aa2b6c56d0c81 0xc34064416b8a86))))) (q (q (q (q (w 0x10b629f842c8193 0xf4a19ec5010679 0x151c25443d3820e 0x118e2a084628953) (w 0x263a280c1450b65 0x14f42c244f989f2 0x10d62a584348a83 0x20a2c2c4f70b9d)) (q (w 0xf9c2324083860e 0x119627d857e87cf 0x1742234c4fb08d1 0x157c2eb457f8a7e) (w 0x15b627d856c8b67 0xcf2064c3110191 0x153427c431185ea 0x13e62788536867b))) (q (q (w 0xf9a017c4f1005d 0x152c23243e78a8e 0x10c627a843088cb 0x212234c54708d1) (w 0xaac003408589ea 0x15bc3be4537855a 0x1ec01545cf8f42 0x29605980a48ba3)) (q (w 0x16ca2ebc2d71461 0x15943c245b38766 0x236c23545dd8fe2 0x1dea2f3c3210a96) (w 0x2e9412945e98ac6 0x12409242538e4e 0x1dfa082c109020a 0x42638887ab01e6)))) (q (q (q (w 0x14aa010c1c90041 0x218a2f6c3c5049a 0x106428745ef869e 0x17ce3e887ad0fd2) (w 0x181e38e8a250e49 0x29fa30ec3df0a75 0x2104152462b8116 0x18b622187bc854b)) (q (w 0x18be39080770f6d 0x13240b785e911f9 0x1c542b187268bd3 0x416082811e8c63) (w 0x2a2316c62d0f55 0x296c21e46398642 0x7bc26f463d8876 0x18ec2bf41ef89ae))) (q (q (w 0x13f424a463b8492 0x1dc4059871c892b 0x1adc2b2869c8c83 0x177602085dd0272) (w 0x190e37485650e05 0x2a42368aa10c81 0xddc3f341bf837e 0x2a40df85fc86ef)) (q (w 0x1e4c2b887de8153 0x1b4110841c837f 0x17f61ab8224883b 0x1906190847d0c8d) (w 0x39e07380e90dd1 0x1bf438081c30df1 0x1efc32087d681d3 0x1422320c7df0fb2))))))) (q (q (q (q (q (q (w 0x192e1d984a9132e 0xa6c326c08b0dcd 0x194e49180108c9f 0x1ae232bc0051531) (w 0x90c09e464f8c9e 0x121409f465b8ace 0xd2451189b28cc3 0x2af2333c4850656)) (q (w 0x19ae1de83d91412 0x25f2160c6050581 0x22242ad46718786 0x19ee1718b048cf3) (w 0x2c4a33ec2e3141d 0xd2418c467f835e 0x110c23143499416 0x3cc0f546838ac6))) (q (q (w 0x13dc26e8aa48d0b 0xf561ea80d889bb 0x1f4c3fe88c30f85 0x12363ee8493091a) (w 0x1a9435a85b30d6d 0xdf40fb84d68b67 0x7e41bf81208d0f 0xf6c1ea468d80c6)) (q (w 0xf6e2e0878487ab 0x170636585630db9 0x9f22c7c5610b1d 0x1bfc37881d70ba6) (w 0x1c0c2af85630c86 0x10fc21d844484fb 0x158413e86fa8d1f 0xd94378427d8e06)))) (q (q (q (w 0x22c0c646978df6 0x158434b827c831b 0x1d2c37d427d8ac6 0x220c4c9821b09c2) (w 0xe6438184f50a2e 0x86c24045178de6 0xd441ae843b07e6 0x1c0428b84b30652)) (q (w 0x22c59584f50076 0xca637983990e06 0x75c02d81f709b5 0xec37d835d01ce) (w 0x7de07183510dbe 0x14416885231375 0x7dc1fe891301ce 0x1a8c20386fb06ba))) (q (q (w 0x1a3c2318681010a 0x17dc576833b01c6 0x2438086eb0dc2 0xc6c38186e70076) (w 0x16341a8839908b6 0x180c37986df00ee 0x13d40458b2b0716 0x113420b868080a3)) (q (w 0x12ec4d5833681cf 0x7de27a83970836 0x1bac37a80510f89 0x1b7c22d81f701ce) (w 0xdbc44d83990c06 0xe2c2d083671076 0x2cac38186f309ea 0xe52028c7010116))))) (q (q (q (q (w 0x1441b8837307f2 0x1c0436f80770b1a 0x231437983990e06 0xe2c30185a106da) (w 0x2cac27a836f1136 0x86454d40518116 0x75405f874b04ae 0xfe437d84e11192)) (q (w 0xe6437586e1010a 0x226c301836d118a 0x1c0c37980e706de 0x1b9428b84b30df2) (w 0x2cac1c585a100a2 0x7de38084f50116 0x13a41d88add06a5 0x21f458486de8433))) (q (q (w 0x86428a821b0902 0x17542fa85f90652 0x113c56d84730616 0x7dc21f8443088a) (w 0x1b9428b84bb097a 0x180c30780e700a2 0x1bd41c583670b42 0x13d438086eb0dc2)) (q (w 0x1c0c0458b2b0dce 0x11e413e86f30732 0x14637e86ed0e06 0x4fc1e3893f1279) (w 0x866207835283ef 0x1b7c236860d0519 0x1bcc33d840f0dd2 0x22c37382710ebe)))) (q (q (q (w 0x7dc378813f0e02 0x2541e286ef075a 0x9f627a86ec84af 0x2e4c1ee430b8dfa) (w 0x1bcc3af840f0d06 0x20ec38186f10e02 0x14b437e830b06ce 0x15c4083824b1656)) (q (w 0x7dc378824d0dd2 0x149429d866b0dde 0x1412b852b048a 0x2e644b1424580a2) (w 0x95e0128a548497 0x60e52881830401 0x6b625581ad1385 0x93c16483451025))) (q (q (w 0x1a0c13881970de2 0x270c377815f02ba 0x1bdc0148331065e 0x1bcc01f87030e02) (w 0x13dc04586e705ea 0x91431081830dca 0x1ae2100c6fd00a2 0x59437784bf0142)) (q (w 0x8c4257830f1496 0xe4437d8201108e 0x1bf438086f70962 0xfc12b87031656) (w 0x60c37282f50de6 0x1b9c02882450c42 0x91431089610116 0x21a4372420180a2)))))) (q (q (q (q (q (w 0x128c37d864302de 0x184c42c858f0b62 0xca627987030c22 0x103c0ce80b30dbd) (w 0x22c59586e70e02 0x284548432f8de6 0x1bc43af85630d02 0x222c1fa83c30dda)) (q (w 0xca419786a30496 0x1c0c0458b2b0dce 0x80437c84b30de6 0xa418d87010dfa) (w 0x9143108023004e 0x4ea011c47900a2 0xe6437640278176 0xc84194819c8143))) (q (q (w 0x1c04259840f0dda 0x4ec01386a28277 0x9e37e802b0146 0x1bc43af856307a1) (w 0xfc2018671080e 0x7c37e84f30e06 0x1be40118479004e 0x1b9c59586f30402)) (q (w 0x14412286210116 0x3a42d0866e8277 0x12cc279838b08c6 0x1c0420786fd0df2) (w 0x15dc32a85c481d3 0x13cc07485870aea 0x103c37e86f90966 0x1bbc01f80e98e02)))) (q (q (q (w 0x22c59584790276 0x4ee10086f30e06 0x22c595847901d1 0x135a194c6f30e06) (w 0x188c27088a3086e 0x23a40c983170df6 0x101c378875f0ac6 0x100c1d683c30dda)) (q (w 0x28419486a30496 0x12cc011813b004a 0x1c0410086f909e6 0x1bf402882450c42) (w 0x10c2011c6f30e06 0x101c09dc6f10ac6 0x92c20183c30dda 0x11e437c80e90d46))) (q (q (w 0x6c00c80a1095e 0x1c0c3798023003a 0x188437e808b1656 0x8e0288701048a) (w 0x101420383c30275 0x1c0400c84790806 0x16241ef8ba88033 0xf1432b83fd016e)) (q (w 0x1be402880190c42 0xd1c19a40198dda 0x131200cc019003a 0x197a09dc34d035e) (w 0x80609d84ad003a 0x9162e3824d0279 0xa7c21f80850e05 0x16a414586f106a2))))) (q (q (q (q (w 0x13c4380838b0c06 0x2cac12282f70732 0x8040d581750dce 0xc6c00e86210dda) (w 0x14424284ad0df6 0x5d609d86fd0046 0x1bf40ba80190e05 0x101405b80388033)) (q (w 0xe60d1801b1446 0xf1401c84a70319 0x6400d81a30c42 0x63200cc02300a2) (w 0x1bca01cc01b0346 0x3a438140198032 0x28409d84ad08f2 0x1bbc00d801d1716))) (q (q (w 0x5d600c86f30dfa 0x4ec25683470665 0x1bb20c6c1750032 0xbdc32641ab89f6) (w 0xa2e05080e88403 0x63438186fd0de6 0x80400c8b8b0dde 0x227c2e486de831b)) (q (w 0x1bbc0b28b8b06ce 0x8c24282450032 0xe40c086e705ee 0x1440ba8621031a) (w 0xe424286fb0356 0x61a01cc023031a 0x6340d180390116 0x1214145403982ea)))) (q (q (q (w 0x645c586ef0046 0x1bf438186e705ee 0x1c0432788650de6 0xa5402881750c42) (w 0x28343af41818072 0x1a04376418d887e 0x246430b8351031a 0x1bec12284f10716)) (q (w 0x1bf4379840f0302 0x219437382f70e06 0x188401c82950c9e 0x643778b8b02ea) (w 0x8c23d80510e02 0x298c20385868033 0x19b414f8621087e 0x1bc432180510e02))) (q (q (w 0xc6c34840398ac6 0x2104013816f0c9e 0x19c449486e5080e 0x1c0437b8ad314c6) (w 0x1be404586e70032 0x661e18023090a 0xd7c00c89eb0c41 0x158c378803909aa)) (q (w 0x12cc27a80510c86 0x3a435187010df2 0x1bb41cc8023090a 0x13a456e8a248033) (w 0x144425c85f10762 0x19a4493841b073e 0xd9c21880e70ca2 0x1be42598019065a))))))))) (q (q (q (q (q (q (q (q (w 0x1bac37086f5090a 0x1b9c011847b0e02 0x1bb41cc84f50116 0x1bbc29a82188033) (w 0x78c14f8add0b3a 0x2b6c30b84cb06a2 0x12ec48c843f0ebe 0xe441c580850332)) (q (w 0x1bec2b084e307e6 0x1bb427a83990032 0x1b8437a808b0dce 0x8c23d87010dd6) (w 0x101200cc7030de6 0xa42013c3c510ce 0x1f344c4833102d2 0x2eac24280270c42))) (q (q (w 0x14fc5958b8b0df2 0x14438082010032 0x188200cc6fd0046 0x25e2011c0b70176) (w 0x1944334825b1336 0xcb40d085410a12 0x8c200827d075a 0x106c23b84730d46)) (q (w 0x1bcc2af840f082e 0x1e443818b010dfa 0x14f402886eb0dc2 0x101c38080190dfe) (w 0x142c2a040238402 0x157c19686230326 0xfc28a40278a7a 0x232456e857d03ce)))) (q (q (q (w 0x12ec013844d15b6 0x194433486770aae 0xc2c16e832d052e 0x2c0437e86f30abe) (w 0x80404586e70e06 0x6437f853d0046 0x1bac37086f50e02 0x145412e849a8033)) (q (w 0x96429840238afa 0x8c27184e91192 0x12ec56d86590142 0x1bd40e185570336) (w 0x113429786eb0dc2 0xcb433b86690ca2 0x157c29e83670cc6 0x22c56e86e68073))) (q (q (w 0x266c01184e9007f 0xe420d847115b6 0xcb432886690cee 0x14f437586e10dea) (w 0xfa011c52f0abe 0x1b8437a86e905ae 0x8e13e80228073 0x11cc380827d05b9)) (q (w 0x8e37987010046 0x12f4464825b0a61 0x157c29e8559144a 0xb7a01fc4e90a5e) (w 0xfc12e8039055e 0x139c2f885eb0bc6 0x6842a0866309d2 0x1bac37086f506ce))))) (q (q (q (q (w 0x157c297853d005e 0x106c13e832d0cd2 0x157c380853d082e 0x27c2017c0230de6) (w 0xbc233832d004e 0x157c29e86f30046 0x1362011c7010a5e 0x1bc4a1402f83ea)) (q (w 0xe60de85970ad2 0x16e4037831102c5 0x87410f859b02aa 0xe60de8a5d0072) (w 0xfe39383910e41 0x1464f4848b0a51 0x1be35a813911a5 0x2862a1872504f6))) (q (q (w 0x1f9a073c1e50fcd 0x153407340e98272 0xbac176800c82d3 0x5140a484ca82eb) (w 0x63607f89808303 0x666190840f0339 0x7e012801f10d1 0xe22012c4bd1529)) (q (w 0x4ba056c3b5015a 0x117c167419b81e6 0x132c1a881b30876 0x279a0cec4e30c2e) (w 0x13e2086c10f021a 0x64a087c53d0a5e 0xbba0d5c4410726 0xe20e1c4fd037a)))) (q (q (q (w 0x246411a822f0466 0xd6c1c581c31176 0x28d422c403989fa 0x78e19284588387) (w 0x1a9c3f5841d0f59 0x9b43ac87e70eda 0x7d60018a3e83cb 0x1f2a03bc0770335)) (q (w 0x22242b3420180d6 0x8660048005027a 0x149c1ec89b51425 0x1a62119c24d027e) (w 0x50c2ec42458ab6 0xf7212cc145028e 0x2b212dc44909ce 0x7fc2d340ad81da))) (q (q (w 0xbd41c68549046a 0xb64036895281db 0x7fe2b187bc80db 0x116213ec3c308b1) (w 0x90c22c423f847e 0xa2e29384588487 0x1162148c52508b1 0x121422c42df8a52)) (q (w 0xc2e28c853885df 0x120a188c88908b1 0x148c22c43178a32 0x94628c8250864b) (w 0x1162194c5190799 0xf0422c432f877a 0xcd61e284588667 0x116212ac51904a9)))))) (q (q (q (q (q (w 0x248c22c424d849a 0xd1628c8488866f 0x11621a6c93f08b1 0x268422c435d927a) (w 0xe264d2845886e7 0x11621c8c519133d 0xb6c22c4393915a 0xe5e51b845885b7)) (q (w 0x11621dec5191375 0x9c422c43c19506 0xf0e517845884e3 0x11621e2c70908b1) (w 0x250422c43c7893e 0xf465748458879b 0x11621ecc5d308b1 0x146421743dd9712))) (q (q (w 0xfd628c87b887bf 0x186a1fcc81308b1 0x14640f944178a32 0x4fe09f845883e7) (w 0x116204fc519013d 0x78422c40118022 0xa7e14f845883c3 0x2020abc15708b1)) (q (w 0x146408140818a32 0xf2e28c83ca8207 0x116220dc51913a5 0x2a2c22c441d91b2) (w 0x10de28c8572885f 0x1162220c5190b69 0x14643ee44458932 0x117e28c8566889f)))) (q (q (q (w 0x1162238c5190c79 0x14645ba44778ca6 0x12162f684588907 0x1162244c66708b1) (w 0x19f422c448b8cf6 0x126e33084588933 0x11621a4c34908b1 0x1464246405180a2)) (q (w 0x127e33c8458891b 0x1162251c66b08b1 0x7dc22c424b8496 0x12be57c845883ef) (w 0x1162119c23308b1 0x29942bd445989de 0x12fe20384328973 0x135e1c5847d15c1))) (q (q (w 0x21ec23c87b30f6a 0x103c3ef43f587ea 0x13f434c44d98fa2 0x1e3406e878a89cf) (w 0x13a6561872081bb 0xd9a26bc54509ad 0x13be2a388930c1e 0xd2e18983e30695)) (q (w 0x4227dc35f053d 0x272a27ec87f013e 0x1a420a450985de 0xaac156800a8a17) (w 0x1cdc09c800e8a2b 0x1f945bd871a801f 0xc5208a3e8a2f 0x13dc076833a8a33))))) (q (q (q (q (w 0x1bc409987d081db 0x3b62a480ec8a47 0x166c0b3821f0409 0x87e27b812b15da) (w 0x97417081e70405 0x65428e42b5856a 0xaec1f881b508fe 0x166431985e1056a)) (q (w 0x4a4075816f02da 0x3b418a828701de 0x16942ed88bb046a 0x13dc1b3866306b6) (w 0x14720cac56b0a92 0x974130859f149a 0x6ec2cc821f0c66 0x1254213838d036a))) (q (q (w 0x65405780ab024e 0xd9c45d85db0cc6 0x15ac2a484f706b6 0x2341e640ab846a) (w 0x2361cb81c3027e 0x49e19f831f105d 0x47c134808704a1 0x11e42f94087859a)) (q (w 0x6563318366827f 0xdb2018c03101ad 0x9762788921118a 0x135a130c44f09dd) (w 0x88428542b589c6 0xb86282836e859b 0x1a6c356833d0d5d 0xcfe3e78822863f)))) (q (q (q (w 0x1a4c3908abf007d 0x66c521403f8e3e 0x12cc2c243cd92b2 0x3c2f243f182de) (w 0x3a607486ac801f 0x1a5435780390d6d 0x125634e869f0d52 0xa3634e828d0d49)) (q (w 0x22c08e80510235 0x1f840cd879480a3 0x168c33b857d0e4e 0x66e452836f065a) (w 0x8d426bcb4b0f09 0x3a4503816f050e 0x113c5a18367113e 0x1c340b781dc81d3))) (q (q (w 0x227c074871d0e16 0x3a65a1844f06ce 0x26c29d82a705bd 0x48408d83e30196) (w 0x14ec04e805083bb 0x22c4f482df05d6 0x27a44da82de854f 0xf8e0458011020a)) (q (w 0x4141c282ed09d9 0xd0c2a087ee89df 0x13bc21f82530326 0xdbc30f889b09be) (w 0x22c44085bd068a 0x113c13683a90c56 0x16dc18b823084a7 0x1c3226fc05506fe))))))) (q (q (q (q (q (q (w 0x2c6c53284270676 0x1a640bc8a6e8a0b 0xbb401789c70a0a 0x41427782d305d6) (w 0x113c129809f09be 0x101c04583e3140e 0x15c02780e300c2 0xea407d805501fa)) (q (w 0xbe28b88410842 0x80c0c983cd0fa1 0x6cc2d1889b1176 0x299402d836f06b6) (w 0x18ac34c807b1636 0x64c09f43e384da 0xdbc129889b0366 0x1d2c18b826f0462))) (q (q (w 0x101c13683e30452 0x22c27e8011087e 0x4741bf84230a0e 0xb9c47588a50c56) (w 0x46c17582ed0016 0xbc28b884100c2 0x28c49d83f7019e 0x22c00180c3018e)) (q (w 0x4243028248805f 0x2c6c532850506de 0x1a62067c5490c56 0xff418d80cf0c4e) (w 0x69c1368a0704a7 0x2c19480e10346 0xbb400888a50a2a 0x47416982eb05ce)))) (q (q (q (w 0xc4c03088eb0236 0x1a62189c5170116 0x12c02380e9041e 0xf5c256811d0b7a) (w 0x18ac051808b07f6 0x2dca129c0a304a6 0x66c30284190492 0x284452862b06de)) (q (w 0xc6c109869914ca 0xbbc02580470a5a 0xb7c4ad83fd08b2 0x94c19781e100a2) (w 0x31c1898319140e 0xc061802f0146 0x11e28b88a50116 0x11c1dd8453046d))) (q (q (w 0xc0412782d304da 0x68c0d383190736 0xc4c0af8035035e 0x34405180c7005e) (w 0x145c04580030186 0x14628b89ac808f 0xe4c12a830b04f1 0x78619480108143)) (q (w 0xbc404583bd0141 0xc3c1a3837d08ee 0x2c08f811b006e 0x14408d805f0096) (w 0x30c06380d1008e 0x145c017808b0006 0x3844998514808f 0x22c00180c3008e))))) (q (q (q (q (w 0x3a2023c517005e 0x9ac4e480a18722 0x34658d808b0022 0x2d0c25a88bb06b5) (w 0x145c34c83170a32 0xe5c0ab848681d3 0xd944ab8b5901d2 0x16c1bc831901a2)) (q (w 0x1ec0908b1b14ca 0x17c0f487510d32 0xc0410d808b044e 0x1340ee40d18a2e) (w 0x9f419b83c512ae 0x2dfc074404d8116 0x22c3a8800306c2 0x45c21d40e98906))) (q (q (w 0xea4106834e822f 0x3a408b812108a6 0x32c0268251031a 0x2c6c0d4821b013a) (w 0x26c00582290d32 0x145c04580cd0602 0x3a6045809e809b 0x45e0308b9f0241)) (q (w 0xb3c08b80a10631 0xd6c45d82030366 0x28c045844f01d2 0x254c10240a18a2e) (w 0xd6c30288bb0492 0x5bc31d411786de 0x202c05e81bf1772 0xcac4408117170a)))) (q (q (q (w 0xb3c18c834f0636 0x12c03083a904da 0x13405080110242 0x1a6403d8b1b14ca) (w 0x2c0d482290ea2 0x28c180821b01a2 0x32c066802f018e 0x30c023809d0136)) (q (w 0x12e28b808b0006 0x13609e83751149 0xc7c09681fd092d 0xe4c25c84b5007e) (w 0xd9c4938a6506ea 0x18ac58d835b1176 0x5bc1e68b8c807f 0xfc50380e7082a))) (q (q (w 0xdbc1ad85a31176 0x247c0d884b11102 0x28c045818f05fa 0x299458d80510006) (w 0xfe173862b0d32 0x14401f832b0771 0x76c02d403f8752 0x1ba050c37506c2)) (q (w 0xa3a037c8cd0a86 0x1bc1b78605044a 0x1ec0ed805b06a2 0x18ac34c8a651636) (w 0xc6c06740d184da 0xe142688271108e 0x1a64068836300b6 0x9b450383a900f6)))))) (q (q (q (q (q (w 0x2e3202dc5170116 0x2db42d188bb00ee 0xdbc1ad89591486 0x39c0b4841502de) (w 0xc640508a0700b6 0x2c6c532804d007e 0x28c045869900f6 0xb9c31582ed05a6)) (q (w 0xc6c06e403f8a2e 0x13b413885ef046a 0x145c0ea8059090e 0x11742aa843080b7) (w 0x1e0c3c787930f2a 0xaa203bc77f0f0a 0x1284270819b0aa6 0x9c41fd847b0bde))) (q (q (w 0x14c03b8235054e 0xa1c02d821500ce 0x28c50380e7050a 0x5941d482ed05a6) (w 0xd9c493889f034a 0x189c0bc85bd1102 0x45401f8229009a 0xbc065809b013a)) (q (w 0x30c0668051018e 0x27a402381190006 0x12c173862b0116 0x14c05c404d8a2e) (w 0xfc114804d0876 0x32c066802f018e 0xc061809d0136 0x14404582e713d2)))) (q (q (q (w 0x11c02581150232 0xcec4ac8760807f 0xd6c45d869914ca 0x1bc023c62b04de) (w 0xf1a025ca07114a 0xcec38a87270b76 0x2c6c452862b0a0a 0x10bc0b4404d94ca)) (q (w 0x1a64025804d0a92 0x68c0d38a07041e 0x44428a80e1035e 0xb4c17689e900a2) (w 0x3f402780e30116 0x13628b80fb00aa 0x2ddc1ec83d302b1 0x3a444088b5169e))) (q (q (w 0x22c025405b8116 0xcec20a871c80df 0x202c1f880bc80ef 0x1de3158077037e) (w 0xcec30282490e21 0x12b4227831b06de 0x281c03b806f07b2 0x2994136805b0116)) (q (w 0x86c31586991636 0x8a40cf805b8602 0x38c15683010352 0xc5411a870c80f7) (w 0x286008844f0676 0x28c14a80cd173a 0x3ec31580fd01c6 0x61c071822b00b6))))) (q (q (q (q (w 0x3ec02a807b0006 0x22c051805701fa 0x334050810480b7 0x28631580a3052a) (w 0x26c01b82f10209 0x89c05cc00b0bf6 0x38c050830100b6 0x3ec02a804d00f6)) (q (w 0xbc01f805701fa 0x22c00180c70186 0xda02dc5170146 0x8f415585fb0722) (w 0x2c6c1ec8699042a 0x2f628b826f0b7a 0x1ec05e805b140d 0x15407d80a3009a))) (q (q (w 0xfc027805701fa 0x22c06380c3005e 0x145405c405b8006 0x145c0018215044e) (w 0xe441ee806e8173 0x1dc1d483850632 0x17ec089809d0016 0x12402d867f01c2)) (q (w 0x2841808bbf0436 0x1a6453280bd140e 0x15c03d80b901c6 0x154051804d018e) (w 0xfc02780fd01f6 0x22c00180c3005e 0x12a02dc26d0a2e 0x220404f80b907b2)))) (q (q (q (w 0x154026807b00b6 0x13c02b80fd01f6 0x28c017803f01c6 0xbe04580030186) (w 0x10441ad806d144d 0x145c18c403f962e 0x13628b88408097 0xdca027c51707fd)) (q (w 0x145c00640558a2e 0x2e28b800a801b 0x114a003c517000d 0x145c16d405b8a2e) (w 0x1be28b86e280db 0x29ca03bc51714e9 0x145c53c407b8a2e 0x2e628b82f28143))) (q (q (w 0x279205ec517117d 0x145c5a040c38a2e 0x32e28b8536818f 0x5d2066c5170691) (w 0x145c1a540cf8a2e 0x37628b82a481a3 0x232070c5170a29 0xaac149408d8a2e)) (q (w 0x2894296829081cf 0xf043f3824f012a 0x714265847b035a 0x1fac27882110366) (w 0xa543f7808b11a6 0x274430b40e9844e 0x28c222827108f6 0xa0414286a3045a)))))))) (q (q (q (q (q (q (w 0x1c5c07481650b92 0x20ec20c87f1052a 0xdb43228367113e 0x234c07386c9158a) (w 0x13c4045876d05ee 0x1e12074c7e90fd6 0x270c17281650b3e 0xc5c2978a250fce)) (q (w 0xd9c41d889f01d2 0x39c36487f1158a 0x1fac278876d05ee 0x1fbc04588d30fd2) (w 0xab405340e7852a 0x144a053c71701ce 0x86c1f783ab004a 0x175c27c83010562))) (q (q (w 0xa2c138852d04ea 0xcb433b888f0ca2 0x12f425f402589e2 0x9fc351865d0806) (w 0xcec05180b3015e 0x84410a84a700ce 0x24941d086a681cf 0x14cc073821b0a26)) (q (w 0xac40dc82b709f2 0x185c26580450366 0x1cd4012847b090e 0x194438b87e30f3a) (w 0x1fbc447836d0c8a 0xbdc19686770fe2 0x2b143c284190eda 0x13c404588d3014e)))) (q (q (q (w 0x2492012c7e90fd6 0x1fc4022c21b04da 0x1fac278832d0ca2 0x22c3b682f711a6) (w 0x6cc50b848681cf 0xbb415d82710d92 0x39c18082d305d6 0x1c5c01280e50de6)) (q (w 0xbdc1ad85a50fe2 0x29c56287850eda 0x1fac278808b11a6 0x3cc21c40258fd2) (w 0xf8404a8091087e 0x13c416989e904ba 0xc0204ac22d0f0a 0x9404a8045808a))) (q (q (w 0xcb432887f10e2e 0x1fac27880a7158a 0x1db417b88d30fd2 0x14c18840258116) (w 0x10fc3af81770876 0x2e412e8211042a 0xc0416982c50586 0x90c12680770736)) (q (w 0x22c469876d05ee 0x11ec4e140538fe2 0x12640d982090996 0x89c1d586c90fce) (w 0x1fac278821b0452 0xb1c0ce40778fde 0x974138875f08f6 0xc0416982e305ce))))) (q (q (q (q (w 0x1fc4012805300ee 0xcb433b86510832 0x29c562836d0c8a 0x22c3b682f711a6) (w 0x963f487eb09e2 0x9408782d30089 0x1fc4562832d0ca2 0x13c446987ef014e)) (q (w 0x1db417b87e90fd6 0x65428e40258116 0x11ec482855f045a 0x21d44e584990596) (w 0x7ec39383f30e3e 0x1c8404588cd02f6 0x233c53d870d05c6 0x86c114822710ae))) (q (q (w 0x2cc14440458e2e 0x6f428f40538f32 0xc24182869909ce 0x1df408384c70b9e) (w 0xc242b5891480ef 0x115c1e74095860e 0xc1434240a78a06 0xc0c05340e5860e)) (q (w 0x15c407240a7860a 0x39e1e7870e81cb 0x177a074c63f0c0a 0x1e8c27b83090606) (w 0x157c29783b68227 0x1c3a08ac3070612 0x25343ce40a7814e 0x1e9208cc307060a)))) (q (q (q (w 0xc0c1cc88bd081e 0x153c3ce8307060a 0x1e8c27b87970f32 0x4643d341218eaa) (w 0x128a08cc4f70f36 0xbbc53680550496 0x163c08987a10f3e 0x209c3008605124e)) (q (w 0x1e9c08a827d0f3a 0xc1418181190f4a 0x4563d184f705ea 0x45408cc5430f49) (w 0x4563aa87970242 0x234177823b0f41 0x186432280e50f36 0xc1418183cf0bfe))) (q (q (w 0x1524387877d0612 0x13dc08a858302d2 0x39613d87550f46 0x29e3cd8571014d) (w 0xbbc3cf80e90225 0xc1418180a7011a 0x1df43aa82f504f6 0x45407280770f42)) (q (w 0x2542b5819480ef 0x13dc17a80e500ee 0x4543be87a30eaa 0x153c029870e80ef) (w 0x180c07340538f32 0xc0c03b80530c22 0x1de3cb8755060a 0x181404ac8270f39)))))) (q (q (q (q (w 0x1e94323863f014f 0x1e7c18483050606 0x29a072c7970f46 0x1e5c3d183050606) (w 0x39e13d820a814f 0x252074c55f0f4d 0x180c3cb83050606 0x1e6c04680530c22)) (q (w 0xbbc284877d0ae2 0x14e03b87a304f6 0x14c3d085610f4d 0x1df2029c0e501d2) (w 0x1e5a03bc10701ce 0x1dc3d1836f09ea 0x14e08c80a700a6 0x1d9203bc35f13c5))) (q (q (w 0x170a029c0530116 0x256177815f047e 0x2540f7817d049d 0x1c9a04ac2ef085e) (w 0x157c15040a7826a 0x39e2af872701cb 0x9c2010c15d0041 0x33452940e985de)) (q (w 0x122403641078096 0x152036c0030662 0xbbc00483350946 0x93c24780948227) (w 0x9c40af8b56812b 0x29841bd81d5012a 0xf0c1978107061a 0x1b4089812305de)))) (q (q (q (w 0x41c1978400812b 0x2edc04a4107819a 0x41c177812306f6 0xe24045806d0226) (w 0x1b4089814d00b2 0x166177810714c2 0xcc411883250809 0x12cc2ae40959372)) (q (w 0xf41c788b2820f 0x253c344818b03d6 0x14c1d984130816 0x129439d403d88f2) (w 0x22c2089c1430292 0x4c4358411580a6 0x48637e81198e42 0x106a098ca4b134d))) (q (q (w 0x293a09ac2e9039a 0x75c1ec82ef00ae 0x50e16982ba80af 0x53610888190601) (w 0x1edc408826f0bf9 0x2c6c317833a82af 0x11e410241598e42 0x5d623c820282d3)) (q (w 0x4ba0bdc479040d 0x11e4142412f88f2 0x62e23c828682fb 0xc520c7c47905b9) (w 0x11e4196419588f2 0x67623c83528337 0xd6a0d2c4790d01 0x1af88f2))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,9799024774),(8,121510666362994),(12,1277980),(15,1058448728514551943),(16,8671005642625155195053),(17,5755947164180303822876),(18,15704907872),(19,20771641890461717615041486944733954110),(23,86321797415051),(24,6789163011584847675527),(28,11419342047736844119066773673977670690109711990815),(30,2121223768175686199295002012355088957203417605191363608582),(31,569507428697604404910288658474),(32,12483256350),(34,97318523584542),(35,579412159856186490589754376214),(37,14228750536),(38,119311441690777),(39,7933045819780329840787),(40,103915124400267),(41,67),(42,1058472920253874290),(43,1058472918575571058),(44,1058472920454709362),(45,121510733349021),(50,8117486230121823314068),(54,1058472920454586482),(55,98968060395688),(57,117659959230487),(59,71032730817081811550978186),(60,96768768655494),(61,98967926202503),(62,302093036956009496051142082586),(64,7852679246),(65,2028471242300489109506482273075206),(66,20771662187728113006100464118755090494),(67,66497856896849515814010995),(69,183),(70,8338914727845095194738),(74,8523364134390055624818),(79,12214788211),(80,810744701695393960),(82,846786653983299877028682457119),(83,1015833),(84,103371643899044710104883282),(85,1382802750975056111317535269870034035266543644),(86,471007626116469878267509846382961687257107),(90,6789158507985220305030),(92,851283145722814632),(94,98967590625448),(95,129207784300683),(96,842269349062525062),(97,986399382491603098),(98,7584211040),(99,98967926169768),(100,118210990121095),(101,101716369547399),(102,1058472920589369458),(103,103915124400275),(104,995412627986522262),(110,7933018772341022417032),(112,101716369547403),(114,8255332383),(115,1007731),(116,1058472918106128498),(118,2474738732008870796822583477223446),(122,119853277724753),(128,1053962721878720659),(129,70730241085226080816947315),(130,66498963705999737037684882),(131,113643491687327865483493432),(132,119859250315291),(134,14020088512500851777563),(135,37783396492999086156791868),(137,108207346889268452538310691),(138,2028456387322359838346022978994186),(139,313090019978913651965600175654446813274126),(140,917533),(144,1278064),(145,129202415288454),(147,886401642193123240219937218633),(150,1035927977369919527),(151,1288046537603203086),(152,1040449724912812182),(154,71031291804397131225342067),(157,1908873),(158,15704932475),(159,1053962167491756074),(160,12765696388745191309338),(161,11585406525693340565546),(165,1040455768535548038),(166,777481961752963220726891372594),(167,98416089710726),(168,124804368777350),(169,1393957206962846245367628086171025980195725326),(170,14905419600110310195234),(171,12323478945129543893006),(172,36876591434280983272308758),(173,99515601338502),(177,194621209362531),(180,11142328842871013425166),(181,93696215596104448922165270),(184,112),(185,102815948316811),(186,11142328842871013457934),(189,11142328842320922066958),(190,11437512781245968597014),(191,102262836158479),(192,13355992209000642732067),(193,127008761045127),(194,842269898684211353),(195,819750800968704134),(196,1035927981531660455),(197,11437512780695877238806),(198,120409074057373),(199,4612231017211601027128),(201,1585320401323098192),(202,36876591425274334310449174),(203,129207784276138),(204,846787561231138976052762238998),(205,227057339383918),(206,36876702141800562626854968),(208,37783396492997435882717244),(210,36876591438807675664269391),(213,12986944727089064566861),(214,127008761127078),(215,237502699847790),(219,6937420967582946143707958096347154),(224,126450683093023),(225,1017933926738837618),(236,837765199746654346),(239,8633913992795529773222),(240,8154442783510117376146),(241,1032479775902164654429017956383),(242,1035927981531070551),(245,12765696388194831515674),(249,981902925864427635),(250,8523413684433464967307),(251,124259511984242),(255,8255135822),(256,100949475365900790123454481),(268,128655411011707),(271,27587103532848423718288243475398351234539247034378),(281,124257364500594),(284,126452159619177),(289,102816485367922),(290,1058448728715903022),(291,684613669787197518),(292,12322920481182758518798),(295,837769598330101906),(299,127008760848519),(300,35667370210051597132808206),(301,2535603293493636268004380206800958),(302,309521886412783881898003251260),(304,539776617804433292611333636118),(305,127243722429311588778786836),(306,102816753819818),(307,102816485294234),(310,81),(311,1917039),(312,124256894992498),(313,121508719665298),(315,118761685377159),(318,120410953375858),(321,11437373169657520209951),(326,104580127014801674705559568),(329,152),(334,917601),(335,990912328974811250),(337,124),(340,120),(346,2535603292586831209316518724091946),(350,11585104750433446281242),(351,11585037196439035658266),(352,15827801854637481967630),(358,36876406926307849530499089),(364,1035927973007777808),(367,134154512908402),(368,302093036955986973104397598742),(370,12550791341),(375,129208120270962),(376,14832845001),(380,4192710258614144095408718211193115768867061794),(392,842271545871089778),(395,15705333875),(402,124808731189362),(403,12027736546106405347334),(404,981901281160478835),(409,120410819158130),(410,118211661160562),(413,302093036955842829875822116878),(414,108203104088588605979025455),(415,14362312793),(416,128651249950750),(417,128651249950816),(418,15436898419),(422,1017933926604423282),(430,124259042738290),(435,1891578921624649790),(436,10201276503),(437,1053962723422060682),(438,1873564523115167806),(439,1927607718643613758),(442,1058466873409249419),(443,15436046432),(446,13624508557),(453,1909593320134131774),(454,36876480744811541320515610),(455,12322920488329584156742),(458,13577366650333038239821),(461,102816686669981),(462,12322933991431280402446),(463,111225787599531549473382477),(466,1022419930287661190),(471,2028466291749516060052333485178886),(472,2535600817311215543840439949131810),(478,6899902032168378056819),(479,118211795427475),(481,8338874179505261527154),(483,29577858499603142346819539719080607770),(485,70730241085215083955568755),(488,8338910223695174844530),(490,959382729375531144),(493,119859250684000),(495,4243255600590507982904),(498,1044962121572802695),(499,103371201177185291808202822),(502,1909594969401573435),(503,37783285803524145505853482),(505,37783285803524144297918512),(506,70730646499232096820248618),(508,8670956114024571551858),(518,13356496618755306668074),(522,4501469454986541129742),(523,13651644583309428523058),(524,15704367200),(525,6936818044912748806259),(526,1058472920119394418),(527,36876591425276533602074650),(530,14564376781),(531,4243246565901516333082),(534,36876702119275416187813944),(535,1058473471284396146),(537,302093943945603184142896840760),(538,36876037923889975262691350),(539,856725237389260524556575293466),(544,465544497674590020982447058760333257064470),(551,14630740083),(552,117660227149882),(554,129207784677578),(556,15234646127),(557,12322785372643577421855),(559,15704481907),(560,12765628834750780792858),(561,302093943650396725571251470398),(562,32342566113845914806902846),(563,309521584070648515997811310680),(564,309519770386672096487546535967),(565,12322888959833724805134),(566,12617969311018801094687),(567,86441110967258649601458198),(568,8080637785666051260531),(572,63),(575,194620672491619),(576,96768768565387),(577,12483256435),(578,1017931725836279922),(581,102816485163122),(582,13651572516919498924133),(586,38883691706988105559690043412959191056),(587,11142342353119804121105),(588,102816485294194),(589,1058472916428152946),(591,71031291772857637833588850),(596,34760676011998004210286618),(599,8671010163816297185394),(603,846786654426093797340089016342),(608,309520677302469799435538251824),(609,128108541436054),(610,15638003880),(612,126458467934310),(617,14362542169),(619,12482723871),(620,119852807954519),(622,302093037066743997640271593519),(628,1657385143260020766),(637,8670960626972464095346),(640,262473513392659557448776220682),(644,1058472918575865970),(647,35667296657286675126796330),(653,13355992209000575352867),(655,302093036956077053893306466346),(657,119857237147679),(672,37783396492997436956704830),(680,15237573619715878141999),(694,13355924648408021327914),(703,13208413754460270542886),(709,127005338452137),(710,12322934001327489499150),(712,8080516174183870578843),(713,981886980864598043),(714,14351864145614343323654),(715,11142315338119512449038),(717,14315123789751604543522),(719,11437499272096421175334),(720,3481969),(721,3514655),(722,3547451),(726,916113412504594915006008279090),(727,3547423),(729,13651572462491592441872),(733,14630494238),(734,1884271),(735,3187015),(736,119856968982552),(737,8560329705972183711912),(741,8633886971747521364091),(742,1053922586415644795),(744,7305694370793677455495),(747,114852565098911132379734061),(749,3547447),(750,1523835),(755,272378244514514777173865578510),(756,8486484158688973414439),(757,14942313105852063088706),(770,3514703),(771,113647513077537584104013854),(773,1040455773099180166),(777,3514711),(782,16443449524),(783,3514715),(786,103371201321300480420937750),(787,96768768655499),(788,127001244287006),(790,119853277749326),(791,7516577807),(792,14630739998),(795,36876296178307006592376863),(796,103367511472571335861485647),(797,2454451369739991046252636676603918),(800,7261682063566961941832633420562511),(802,3416427),(803,13208413754460270772294),(804,247607957310063223079140941863),(805,255923413103693357490853988152906514882622),(812,122408351372412926619615298),(813,128655411290235),(814,2028404386284037923462673126735878),(815,109412682375302),(817,3449203),(818,129207784317098),(823,911161652162949919973512552528),(825,120409073991837),(826,13355929156955920621615),(833,309521583886109006670890401854),(835,129207784276109),(837,34760417753075723381891134),(838,61964385023750113577902234),(844,1425454),(849,1753174),(861,15435948128),(862,69519950035413761118060678),(868,98967590600800),(871,119859250683920),(916,8670987648018593210506),(924,101167217885341),(933,1062978716488294539),(941,15436464239),(948,126458199982199),(960,15436284006),(994,14315123807345938333762),(995,15436013598),(996,14362214489),(1040,128655343706218),(1042,95665095704625),(1044,11677728817),(1046,13208400242012188368931),(1052,126451421356128),(1054,837722313356206107),(1055,129208119345182),(1060,8633913992245169733770),(1066,126450682699823),(1067,6510223390),(1068,3481959),(1076,1058448728514674830),(1080,111225640025575111036100625),(1085,15705358447),(1087,14362787959),(1088,15436529783),(1095,14020088512500382261301),(1097,12618090910408166268950),(1099,517290344743235864994702917160069933506608),(1103,3449143),(1106,14631256187),(1111,3481903),(1117,3547439),(1120,117659958714422),(1122,3416445),(1127,909342),(1128,1062978718233223343),(1149,8080646800016091431062),(1150,8486484158686758821927),(1154,7852679198),(1156,747749033136291575730863915022),(1159,114852565098911132447154205),(1160,129207784136843),(1164,3481963),(1170,13577366650333239574576),(1171,3449191),(1187,10469998623),(1194,12765709902292852490266),(1195,102815746990234),(1196,3288719390),(1216,102816283861146),(1222,792729753094414482),(1226,224308023345251),(1228,126452159406151),(1239,118207567044679),(1241,127008761258150),(1244,1040450275608019079),(1249,127008760987814),(1250,136128068501605072126751667825461470355474),(1251,124806650757288),(1253,129207784399023),(1265,8670987639222433071242),(1267,14020088512500852293692),(1268,851282596369686674),(1278,123615100291544634567647238),(1283,1490998),(1298,113643491687329515422146616),(1300,986399381686542483),(1305,1035946125889290374),(1313,102258474098735),(1319,1058470169796755610),(1320,127008760782983),(1330,385039),(1331,990912328102273181),(1334,1058466323049701515),(1344,846779546095444138),(1348,1278049),(1350,995415378779332754),(1351,7969898747490334834823),(1353,224308023312483),(1361,2028466291749516073564784185065478),(1363,120410617364555),(1365,12685107230),(1367,15704383535),(1378,15704481888),(1388,117570471193471488694116358),(1391,12349472829),(1398,117570471175457090184601610),(1405,129206173704365),(1409,15705260155),(1418,104576695600647841765384221),(1419,15435948079),(1420,126456051982423),(1421,909359),(1423,119853277749264),(1428,1693419988264460376),(1430,8043744286519219970071),(1432,119859250946183),(1435,842259452384034912),(1441,126456051982451),(1442,1278076),(1443,128649974784031),(1444,15704342625),(1456,15704481822),(1459,102258474082319),(1460,13577312603837364043806),(1462,5234892847),(1463,156),(1465,794702),(1468,14630739984),(1479,15704367182),(1490,981886981669904411)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570691 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xdb20dfc47906cd 0x11e41b741d588f2 0x76e23c838a83af 0x17aa000c0530001) (w 0x14c3e241dd80a6 0x7be029859483d3 0xec2101c4790d15 0x14c4fe420580a6)) (q (w 0x54e23c8152840f 0x1962104c05305f1 0x11e40d0420b80a6 0x83623c83c68343) (w 0x2bb2107c47907e5 0x14c32e421380a6 0x8ae0298ad8844b 0x10b2118c0530c91))) (q (q (w 0x11e41ef423788f2 0x8f623c84328477 0x21203ec47900f9 0x11e40b5408588f2) (w 0x8fe23c84a882d7 0x1502125c47908c5 0x11e421a424d88f2 0x94e23c846884a3)) (q (w 0x143a12ac4790a3d 0x11e42a8426b88f2 0x9e623c846484eb 0x192a13dc4790881) (w 0x11e4013427f88f2 0xa0623c8682804f 0x8a142c47909b9 0x11e401c402388f2)))) (q (q (q (w 0x11e4260403980a6 0x96e23c825a850f 0x43a056c4790159 0x11e401f410f88f2) (w 0x45e23c8116807f 0xb82144c4790569 0x11e4237428b88f2 0x97623c825c851f)) (q (w 0x87a148c4791211 0x2aa10fc05308f2 0x1252029c05308f2 0x11e413040ab88f2) (w 0x16f4284826e84c3 0xbe004802e8543 0x2892152c54b0c71 0x78454642a78a7e))) (q (q (w 0x986214826083c3 0x662158c4ff0bcd 0x13cc14441998a7e 0xad62a284b68513) (w 0x2a209ac1610269 0x1f1c30340a99632 0xb1627a863a8577 0x54a013c467004d)) (q (w 0x151c13f4153850e 0x1ac4055869284ff 0x1c7443887248157 0x2da2143c7210d26) (w 0x1c8438f895910ae 0x26bc2bf42c78272 0xa6c36342db846e 0x13d4350429b8f76))))) (q (q (q (q (w 0xb7646781390d62 0x8fa170c2ef0785 0x4ac094889308e6 0xc8416081d685d3) (w 0x87a160c4ff0a96 0xe3445d82d50376 0x14c07681af084e 0x22c503854909ee)) (q (w 0x87c16b8426843f 0x22c50384f700a6 0x7ce0f9806c80a7 0x14740f784930b35) (w 0x51411a81b50376 0x6d40dd822483df 0x6bc2d282bd083e 0x6842258022843f))) (q (q (w 0x157c2178376844b 0xb5e17785c2857b 0x8e38180230df9 0x5640768b670675) (w 0xcea076c5491636 0x28c0be42138426 0xd72051c16f05b6 0x9c44f483bf066a)) (q (w 0x166c115821282df 0x6ec0da816702da 0x6bc45d817502d2 0x2dbc1558738836b) (w 0x2dc0ad41bb8526 0x1012109c15f016a 0x34402d81e1003a 0x1405d80c901ae)))) (q (q (q (w 0x2d4017821281a3 0x78604d82ab02be 0x1141078b470049 0x86c157817111a2) (w 0x281c15485430602 0xdf413682a30116 0x34403281250706 0x26c15581bb03c2)) (q (w 0x2dbc17581610526 0xa7c1a28686808b 0xdf40228b311092 0x49400d801707ca) (w 0x34406b84c5023e 0x78400180bb0192 0xaac04d82eb0376 0x2dbc149815f02c2))) (q (q (w 0x32c0f6898c808b 0x3e4007807b0602 0x2dbc08f812501fa 0x32c018800680cb) (w 0x68c03c40318176 0x1e605a80d70452 0xa4c05b802f001d 0xbec03c402f96de)) (q (w 0x1941768031005e 0x1960228b6f0526 0x1a7435280f3083d 0x107a04dc2dd0272) (w 0x1f443f380f309e6 0x26e04d87eb0f0a 0x1e601780790525 0x24c031804d0801)))))) (q (q (q (q (q (w 0x494024800f001a 0x1e415682fb023e 0x1145b78293005e 0x4140f68a80816f) (w 0x1ec01882ed024a 0xa4c03280b7000a 0x100a002c04516de 0x13406c8065803a)) (q (w 0x2de05d803100c6 0xab406b81a70601 0x37432f804e81a3 0x24c068800d00c6) (w 0x12405b802f001e 0x2dbc149811f024a 0x8843f5400d808a 0x16ac328807f058e))) (q (q (w 0x2abc532826d0336 0xdf41c184db0156 0x135c2dd404980ba 0x2c6c027c1a1084e) (w 0x38c049809105be 0xaa42a18049023a 0xab406d804d0c3a 0x2406782a303b2)) (q (w 0x1434c808b140e 0xbc17388a505a6 0x341768031005a 0x26149804516de) (w 0x87c03480af0675 0xb638b87850d4e 0x1c542dd804f0419 0x2dbc17382d30e4e)))) (q (q (q (w 0x1260458a070a86 0x1adc352842703c5 0xb402481390d3a 0x66c0ea86691652) (w 0x150c08e80e31636 0x101c02682a900c2 0x144070819101b6 0x281c004800f13d2)) (q (w 0xb4c00286990116 0xc401782e7114a 0x1145b7800d05da 0xbec06b40058526) (w 0xbb4018802f000a 0x1145b78293001a 0x3f407c800e800b 0xdf4061400996de))) (q (q (w 0x35c01a8009023a 0xc401782fb016a 0x1145b7829305da 0x23ec025400d800a) (w 0x13406c8033003a 0x2405d803100c6 0x14006811f024a 0x160228b6f0526)) (q (w 0x2621180bb151d 0xbc06c83470805 0xa4c02d84230012 0x1fc2004c00516de) (w 0x4413689e70326 0x66c3118677087e 0x22941548b1b0a86 0xe6c16984070d32))))) (q (q (q (q (w 0x3440d380db00f2 0x281c1788037055a 0x145b782930116 0x63a006c02f0012) (w 0x7e415181c904de 0x1fc200ec0450142 0x63c11d8081034a 0x7434c8b1b033a)) (q (w 0x2421f8011089e 0xdfc20382ad052a 0x22c50382a90a86 0x1406c804d0702) (w 0xbc00680d705f6 0x14c008401d8526 0x1fac11387850d32 0x1c5c3648b3707b6))) (q (q (w 0x2408587350fc6 0x1341c0811b01c6 0xbec5b7800501b2 0x3406b82ad003a) (w 0x760228293005e 0x113c0c781a50f79 0x7416e829d0022 0xa5420382a90a86)) (q (w 0xbc00680d701b2 0x10fc149808b140e 0xd02006c009000a 0x93409a820f168e) (w 0x10fc5b7801104da 0x106200eca070a86 0x4400e824d026a 0x2cc40b882a909ee)))) (q (q (q (w 0x7c403d811b0d32 0x2421f808b0436 0xa8c022803105da 0xa4c0068b6f000a) (w 0x26e415387e6803b 0x63c0cd84070cd2 0x1fac00880c50a5e 0x702019c7d10ac6)) (q (w 0x19a44dc82bb054e 0x2dcc0d2819b080e 0x10fc01982dd053a 0x22c5038543052a) (w 0x24008852f089e 0xaa405d80050546 0xc4176801d0602 0xa4c5b78045001a))) (q (q (w 0x1c005800e800b 0xa4c05d802e800f 0x2e58f828c8013 0x2a006c3610185) (w 0x974314400b8272 0x191c00585bb0e3a 0x75c0df861f124e 0x281c2a182dd053a)) (q (w 0x842008c5dd0116 0xb420f86990366 0x3cc22c87850fc6 0x4438b87850fa2) (w 0x34194816f08f6 0xc042ee82d30222 0x6440d381850346 0xc6c1a3804b006e))))))) (q (q (q (q (q (q (w 0x1142008403075a 0x281c1548543013a 0x3c00480df0116 0x2dbc14980050132) (w 0x2414980df00ca 0x14d416a82628023 0x6fc14b822f003b 0x1fac3c284f7036a)) (q (w 0x150c39a87e30e2e 0x5a40b285d0805b 0xb416e81af1176 0x23f41628b72805f) (w 0x5c416780ff0fae 0x45c1bb85630bba 0xcc43ad826d14ca 0xaa42a18b6f0636))) (q (q (w 0xc634c808b140e 0x10543f382c70d59 0xac0cd80670ca2 0x25433281891606) (w 0xb2c07f84f7064a 0x150c16781710836 0x240458a070552 0x1a64063821b05da)) (q (w 0x1404c8007044e 0xae0228b6f0526 0xac2ee8a65005d 0x150c04b8031080a) (w 0x240458a070552 0x31c10d801101a6 0xbb418082270d32 0x1140028099000e)))) (q (q (q (w 0x2bea015c29316de 0x1a4016402f86c6 0x2ac1638717005b 0x17740cd8651005e) (w 0x281c2a18b6f02e6 0x89c34c821b0116 0x1a64015800f1636 0x1c1768301044e)) (q (w 0x1404c8097008a 0x4402682a916de 0xb1c055402b8526 0x1c5c01686a6805f) (w 0x8c414b801c805b 0x6fc349869d036a 0x22ec0ba814502d2 0x12aa00ec543035e))) (q (q (w 0x20fc2bc851d08f6 0x1c7427481930462 0x7409c83a70e1a 0x299420a817502d2) (w 0x2ca4016829d005e 0x194433488bb0cc6 0x66c0d781bf0c46 0x86c0d4819f1636)) (q (w 0x177420382a90a86 0x6c425882848063 0x5a400e8165074e 0x6bc33488bb1652) (w 0xb416e829d0336 0x17740458a070a86 0x155c29780e8803b 0x2152019c4b10986))))) (q (q (q (q (w 0x155c250852f00b2 0x16041058154806b 0xd425d850d111e 0x5ec0d9819708f6) (w 0x249c01981b102ca 0x2ac33486771176 0x6fc10e86a90d2a 0xa7409c819b035e)) (q (w 0x2564521882905ba 0xc041698a65003a 0x25c12785dd0062 0x281c15485430132) (w 0x1145b780090116 0xa4c00880d3080e 0xac0c8815d000a 0x4e4143401d83f6))) (q (q (w 0xc4404a80318d5a 0xb3c20d82cb01f6 0x194445d81750366 0x1140cd81af082a) (w 0x22c50382a90a86 0x5c427b82e70012 0x16c27d403396de 0x39c5b08631006b)) (q (w 0x2de401a86ae806f 0x39c2b080370272 0x86c2118033006b 0x13400e839b14ca) (w 0xce5b782930022 0x12b418d839d0f59 0x75c20a86050fce 0xaf4562403789ee)))) (q (q (q (w 0x299401986a7006e 0x5c410d81a9033e 0x150c5b7801d0736 0xac0458a070552) (w 0x168433b8896803b 0xfb40cd823709c2 0x3c2de87e70e96 0xce3f5817702f2)) (q (w 0x29440f984d50185 0x84410b84c3001e 0xde5b781b10c4e 0x8f404d82970a01) (w 0x20e4111803b06ea 0x5e4019800f0b7a 0x94263803702ee 0x1c5c35387eb0f0a))) (q (q (w 0x281c15485430fc6 0x108c20380090116 0xb4c0c8801101a6 0xc04088809904e6) (w 0x8a41cd85dd000a 0xa4c015801d0d32 0x2c2dd403396de 0x9b45198193075a)) (q (w 0x5dc0bc800f001a 0x2dbc14980050132 0x187c0cd86230012 0x150c2ee82dd03ae) (w 0x2e0458a070552 0xcc005803703bd 0x8a4180839b0222 0xac0ae801d0d32)))))) (q (q (q (q (q (w 0x101c211804d01a6 0xa4c00280990022 0x3a005c00916de 0x36313821704ee) (w 0x45c302824916d9 0x9b4532803503ae 0x2744dc80c90096 0x281c154854316de)) (q (w 0x100c18d82dd0116 0xa4c002800b01aa 0x4c401840118012 0x73c0fc84eb0096) (w 0x176c493802f0146 0x66c0d781bf0ca2 0x3c02f81730bba 0x27400686990022))) (q (q (w 0x22c50382a90a86 0x35417d82950012 0x1404c82ad000e 0xb740228b6f0526) (w 0x4600582ff053a 0x71c195868d0095 0x3c0c386bd0902 0xbfc20180110052)) (q (w 0xbec004809d0116 0x2c156800701aa 0x2dbc14980050132 0x12c416b400f808a) (w 0xb3414281350fce 0x7ec38b8543005a 0x463f586a70442 0x76073805906ed)))) (q (q (q (w 0x1e140b2859f00b1 0x1a64172800d0042 0x740d780110bb6 0x281c1548543012e) (w 0x35414a80090116 0x2641568007001e 0xa4c5b78045000a 0x83a002c00b05fe)) (q (w 0x1401287e9104a 0x22c50382a90a86 0x9b4062800f0fd6 0x16151800f0fd6) (w 0x56c0a8814f04e1 0x11d40f38580800f 0x774288851302aa 0x26299839f040a))) (q (q (w 0x241d1866f0495 0x19a414c82970aae 0x66c11e88c50ca2 0xf22004c40f03aa) (w 0xc9a005c00507aa 0x62a006c1e90b7e 0xb9434c400f846a 0x760e286988023)) (q (w 0x49a014c1830d31 0xae5518001132a 0x1c7438882030e29 0x9ec3d5402d8e26) (w 0x2d243f4402f84c2 0x22c11380208063 0xce41e87d08043 0x22007c0b3001d))))) (q (q (q (q (w 0xe6413c40358966 0x1f7c40d880d102a 0x7fc3d540378f76 0x11659488008077) (w 0xa02024c0390fb1 0x32026c955070e 0x4bc19c80150816 0x16bc147828b04c2)) (q (w 0x187c0f58371035e 0x3611f83b303ae 0xd34199849b05c1 0x1394265401585de) (w 0x2c401e404f8372 0x80c19080ad056a 0x187c30986050b46 0x104c1d7403d83ae))) (q (q (w 0x4ac03a807104a2 0x1435181eb0582 0xa2c20989c480a3 0x111c028842b054a) (w 0x168c30980ad0892 0x1a8c19081d70c3e 0xe3c0284053800a 0x1a8c190846106ae)) (q (w 0x4c2bf4059800a 0x104c1f4812f075e 0xac235401387d6 0x9441ac812b0162) (w 0x187c302811300b2 0xed40df892703ae 0x4c015c0050d46 0x14351839506b2)))) (q (q (q (w 0x20b42d1819b0ca2 0x1f40df89270966 0x4e0eb861f0282 0x6ac152802b00a1) (w 0x14351840f007a 0x187c309819b0c46 0x115421d402b83ae 0x1cfc1f7874c80a3)) (q (w 0x1a6202cc1450292 0xae40c5405d804a 0x1da02fc58302f6 0x26cc305804b0006) (w 0x54046805f02ca 0x22c2b7882105de 0xd0c33a40038d32 0x2a4a02fc7850fe2))) (q (q (w 0x6f428d82550002 0x1faa000c1d50c8a 0x1eea030c7ad09ea 0x10940664063848e) (w 0x165c23f81ee80cb 0x22ec0df866302ea 0xc02034c56b035e 0x1c610d81fd0286)) (q (w 0x1a423f825f0a39 0x81c31a80710b2e 0x964007816d02ce 0x198c45d85a5052a) (w 0x65409480eb113e 0x8d407681bf035e 0x2cc2a7849d0ad6 0x14351808b140e)))))))) (q (q (q (q (q (q (q (w 0xdc404140699636 0x69418e832308da 0x153c0eb86130c6e 0x163422880438086) (w 0x120c07681d70c0a 0x1dfc3c78b670f0a 0x2c6c03487870e56 0x22c50380b30a9e)) (q (w 0x16b2034c0050d46 0x270c15482a308f6 0x3c0b2814d0452 0x227c33185a5052a) (w 0x8d40df81af032a 0x281c059854f0ad6 0x135c00286a30116 0x18616e8060801f))) (q (q (w 0x3e0348699001e 0x2082034c0cb0601 0x1f4c02440718ade 0x3cc2c98ba504b2) (w 0x1a8c059854f0252 0x1260458a07000a 0xd54248840903d1 0x17c33a831d08da)) (q (w 0x58c0db83ad081a 0xd4431a8609087a 0x5b4000822b040e 0x3bc07582590522) (w 0x6f405980e30252 0x22ec0eb86130062 0x153c0ea8645035e 0x621480050d46)))) (q (q (q (w 0x1643d780390f79 0x2cc0008159051e 0x153c0eb85a30062 0x3c24e80050d46) (w 0x22c50380710d32 0x11c03880488003 0x2cc2a780710002 0x14351808b140e)) (q (w 0xadc0bd40018d32 0x12c4d981650316 0x38c094805106be 0x22ec0df889f0166) (w 0x14351854f035e 0x11e532833a8073 0xbbc34c80b30072 0x281c00286a30a9e))) (q (q (w 0x176c0014039802a 0xeb423686151176 0x2cc0bf833f06ba 0x14351808b140e) (w 0xe42b28699001e 0x3c00082ef002a 0x7d44f140038116 0x163422d83510636)) (q (w 0x164c084803301ea 0x11c34c812901e6 0x2cc2a781d70c0a 0x14351808b140e) (w 0x3c00082ef0d32 0x4e436740018006 0x6001800107b6 0x1f2419f847304b9))))) (q (q (q (q (w 0xeb40c5846d0566 0x7dc30583c302ca 0x281c059854f0306 0x532001c0050d46) (w 0x6540c5829502ca 0x6bc2d281bf113e 0x11b42048114802b 0x124421e83ad0516)) (q (w 0x133c265835106aa 0x184c0598147056e 0x153c0ea864503ae 0xce07580ef01c6) (w 0x9b415189250539 0xcc20640398436 0xc400182b708f6 0x6fc44f81d70c26))) (q (q (w 0x1a8c2a781d50c8a 0x2b7a001ca07000a 0x6cc0be82bf052a 0x19c10b821502ca) (w 0x6fc44f80b30676 0x1a8c2a781af0b4a 0xce0458a07000a 0xcc05980030029)) (q (w 0x153c0cd86510072 0x22c50380050d46 0x1c4018800f004a 0x136402140038002) (w 0x164c08487d30b1a 0xcc09480f30006 0x181401c8015028e 0xc40cd81d70ca2)))) (q (q (q (w 0x2cc2a7802500e2 0x14351808b140e 0x36c26940038002 0xeb4047808908da) (w 0x5f41168295083a 0x6fc309889f0316 0x5940fb88a503ae 0x1940c184af0246)) (q (w 0x400182ef017e 0x22c50380b30a9e 0x18400780050d46 0x6645b9400189ae) (w 0x75c30981c10552 0x143b486a30166 0xb74000808b140e 0x181410086a68007))) (q (q (w 0x1f9c35187ad03ae 0x1fac04580050ed2 0x600080030d76 0xe00280350d45) (w 0x41a000c5dd0001 0x1ecc3dd829b00c6 0x2a9c12a400f8f6e 0x6fc3318521075a)) (q (w 0x960a8814a802b 0x1a62019c1d30d31 0x84434c403582ee 0x10e0e886988073) (w 0x1a62024c2290d31 0x7ec2e1404b82f2 0x166394869880a3 0x1a6202fc8690d31)))))) (q (q (q (q (q (w 0x164434c40618172 0x19e0fd810280c7 0x1a62038c1fb0201 0x127c34c40758b96) (w 0x1e64e5869880ef 0x79200fc01f0d31 0x30434c407b83f6 0x1fe150869880fb)) (q (w 0x1a62041c1fb1051 0x8434c40898b16 0x23600286a28043 0x153c39380410005) (w 0x13cc38c8705011a 0x1c5c392871d0e42 0xc3de408f8002 0x1ebc3db87bb0e5e))) (q (q (w 0x2463d6808d0a9e 0x18a423f82350b59 0x24140b14093893a 0x223c0aa804f0bae) (w 0x82c319809309c6 0x12ec25e86770cc6 0x240cd81bf1232 0x1c4446781a507da)) (q (w 0x1c64382849d0a9e 0x1c9420787270e42 0x1c3438b8041011a 0x22c503808f0002) (w 0x10bc0d180508003 0x55a020c2ef0276 0xba027c7db0c5e 0x1e2017c1d70c26)))) (q (q (q (w 0xfe2028c001068a 0xd403b824506ca 0x271c024803900c6 0x1e401980110932) (w 0x299a01ac0510002 0x934266843f06a2 0x11f4406880f09c6 0x6341168417002a)) (q (w 0x198c0ed891901fe 0x443d845f037e 0x2d0c018805d1512 0x19cc00040158366) (w 0x5402e8a890073 0xa243934015806a 0x18e120800080a3 0x203bc2430001))) (q (q (w 0x734000408f85c6 0xce01980008127 0x204ac3110001 0xb24000409781fe) (w 0x26e07d80008133 0x2050c2e70001 0xb2c00040a381ee 0x2be16780008157)) (q (w 0x2058c2d10001 0x10c000401d803a 0x2d616180008087 0x205bc1cb0001) (w 0x16400040b9949e 0x17e02f800080b3 0x205dc2650001 0x18400040bf94da))))) (q (q (q (q (w 0x306514800080c3 0x2061caab0001 0x61400040c5874a 0x3265338000818f) (w 0x2066c41b0001 0x255c00040cf848a 0x34e4c0800081a3 0x2038c0710001)) (q (w 0xef400040118022 0x36e32d800081ab 0x206ec4850001 0x122c00040e184fe) (w 0x3ae24c800081d3 0x203cc0790001 0x7c00040ed831a 0x3be10c8000803f))) (q (q (w 0x2079c2330001 0x1f400040f584ce 0x21e043800080fb 0x202bc0570001) (w 0x10fc064400180fe 0x31c380407f86a2 0x2a40248369081e 0xdac07483ad017a)) (q (w 0x32602e8043003a 0x23406480971511 0x42c54440c980ba 0x2d403486dc81ef) (w 0x15842e680a700ea 0x75c07780db027a 0x17407b80c90c26 0x1da401a803110f6)))) (q (q (q (w 0x54021801d000a 0x1bd42b08002802b 0x2d1438086f90dc2 0x17401c80f70242) (w 0x281c00a803110f6 0x22c0028769006a 0x203405287ba802b 0x2a4460840f0e4a)) (q (w 0xba01ac8810d46 0x103c1d9802d165a 0x174002808d006a 0x1e443d81d70c26) (w 0xaa42278881068a 0x31c00c402d802a 0x664007402f8092 0x14440878100e6))) (q (q (w 0x2f2007ca07011a 0x10e00e80e9005e 0x23407b8037001e 0x66c0eb86690c26) (w 0x220400a80331606 0x2a22016c5bd005a 0x4fa016c02d01a2 0x15f2034c1b30066)) (q (w 0xa5c2aa840b0412 0x2cc141816b04a2 0x2c4169822d011a 0x19a433b8069015e) (w 0x158c0d7819b0bb6 0x1cd43d687f10fa2 0x1fac38b87ef0fce 0x542de802d0eda))))))) (q (q (q (q (q (q (w 0x244402c402d9102 0x1eac32087da80b3 0x1ce1a283b300b2 0xaa44e3802f001d) (w 0xcc02c802101d6 0x1cc0cd866901ee 0x21640eb8613006a 0x2342de888103b6)) (q (w 0x1343d9400f800a 0x138c0c080030fae 0x2cc31b833b1332 0x76c48c81d70c3e) (w 0x1c9a01ac08d081e 0xd4382871d0006 0x1f6c01587b6806b 0xd43a188090e42))) (q (q (w 0xc401b840f008a 0x38c0cd8669001e 0x2204503808d0b7a 0x170401789c6801f) (w 0x164010813701d6 0x113c58186310066 0xb400a80f7001e 0x7c05d80d6801f)) (q (w 0xf4009401f8066 0x2343f8856300a6 0x1cd435d87d10f5a 0x1c5c3f787e70fc6) (w 0xb4071800f0fd6 0xfd2007c0151102 0x22c0074013971e 0x1f7c2b18822801f)))) (q (q (q (w 0x1c74028871e802b 0x1f8414487d88043 0xae3ed844f0fae 0x1c4438a834104d5) (w 0x1c82016c71f0e4e 0x1dd2010c45f0042 0x1de43b9877b021e 0x5c00d805e805f)) (q (w 0x201c129880e802f 0x113c0158013056a 0x3b407b80228027 0x2cc145401b80ba) (w 0xf9c26c88c10766 0x27c0eb86130d46 0x6407b805c8057 0xd606780d30033))) (q (q (w 0x12c02481ad0601 0xa403e8063017a 0x7605a801d001e 0x7418b80430525) (w 0xd4019805d01ee 0x22417e8060803b 0x3c00e80af006b 0x264019801a803b)) (q (w 0x4e417486a48037 0x9bc04f8069011a 0x10dc059833b0066 0x75c309861f0036) (w 0x38c0468a0704de 0x27c00e8099027a 0x25c00c401b8066 0x15b435240378066))))) (q (q (q (q (w 0x11ec206806b0062 0x140d980a307a2 0x2cc19d81db1232 0xcc04c813d011a) (w 0x6cc000802d01c6 0xdc002887f140e 0xcc00d8019003a 0x4404789c68003)) (q (w 0x28c04d80248037 0x5c00f402d801e 0x9a41498b6f018a 0x1e44e3801b0156) (w 0x7400780890022 0xa401640178002 0x5c18b8019001e 0x1bc0554017803a))) (q (q (w 0x2240758011006a 0x22c0008017001e 0x4b424b82d88003 0x299401f817b12b2) (w 0x3e58b81db115e 0x40d98b4301ce 0x441a280b88023 0x43c11287d8802f)) (q (w 0x203416686b48033 0x8e419e401b8e4a 0x6c00c880f102e 0xbc011811908be) (w 0x76c42c82d30142 0x1c45a18b1708be 0x400b80cd01aa 0x2cc00940118022)))) (q (q (q (w 0x3d40d980670042 0x234002801102c2 0x117c0eb8613140e 0x458b8b43002e) (w 0x4e04b80868023 0x5e3f0833f1125 0x30c48780130dbd 0x30423840138e2e)) (q (w 0x16c0b289b309aa 0x28411680870316 0x1404b80ed0072 0x66503808d0a8e) (w 0x1fbc3d6810d051d 0x6e4a380230266 0x168c50380b30032 0x19dc0d785db03ae))) (q (q (w 0x2342a380e50336 0x8a00cc0011636 0x760468523162a 0x38c069822d0b65) (w 0x75c2d180b3051e 0x151c22781bf0cc6 0x38200fc139011a 0x7c04087ab0c5a)) (q (w 0x7e050844f011a 0x3c4205825b0229 0x1894297800d015a 0x1fbc3d687350fa2) (w 0x5c00e801f0fd6 0x168c50380b30056 0x12340eb861f0c26 0x2c6c22781bf0cc6)))))) (q (q (q (q (q (w 0x36002808d0a8e 0x5e000849d0032 0xe41e580b700cd 0x1400d8071012e) (w 0x75c2d18a070166 0x5c22f819b0cee 0x458d808d0a8e 0x5c24e800c802f)) (q (w 0x25c5b7400d8002 0x11a00bc00d0022 0x2cc2a38017089e 0x458b808d140e) (w 0x22c006801101c6 0x1f4400187de801b 0xe39987d70fb6 0x16ec22682090025))) (q (q (w 0x9c25e8297087e 0x19a433b8009031e 0x1c142a384f70336 0x157c0458a070e32) (w 0x1c9420789050e4e 0x343908717011a 0x20c49240098002 0x83a006c7eb0fe2)) (q (w 0x463f086a50442 0x70c03680bf0129 0x4e00482ef04fa 0xbbc03680dd0245) (w 0x24c01c40178012 0x95c06f80cb16de 0x7dc00380650082 0x417780570026)))) (q (q (q (w 0x1e004808b0526 0x2dcc125807f0b19 0x1944302800d053a 0x2dbc2b0827503ae) (w 0x1a8c43f82a30552 0xc4532826d000a 0x22c0008b1b000e 0x2f410d80c6800f)) (q (w 0xe40a980770126 0xa745b9840f01da 0x1ec15182a916de 0xa4c00480050d46) (w 0x1c440800114ca 0x6cc00740138116 0xa8c5b785610072 0x1c00980311102))) (q (q (w 0xac2003c08b0002 0x13242f480150966 0x242007c08b0002 0x152009c7b30076) (w 0x2dbc00580d9013a 0x5c012806504ae 0xbbc02b804101e6 0x22c14980090002)) (q (w 0x1f4c0014009800e 0x4c140829d001e 0x281c15182a900f6 0x9b40048881011a) (w 0x2994003808b1636 0x110c04240038002 0x2494006801116da 0x1944154826d009e))))) (q (w 0x181401882a304ea 0x22c002887f03ae 0xc5818001155e 0xe) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h16 h72 h79 h95 h96 h97 h103 h112 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570691 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4149 u124 124),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1151,(R (R Z2219 u111 111) u123 123),Z3683⟩,⟨(R u1 Z421 1),Z1363,Z2512,Z3880⟩,⟨Z663,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u63 Z2824 63),(R Z3959 u124 124)⟩,⟨Z961,(R u98 Z1949 98),(R Z3201 u64 64),Z4054⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4166 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1192,Z2253,Z3756⟩,⟨(R Z510 u66 66),(R u96 Z1421 96),Z2616,(R (R Z3906 u72 72) u103 103)⟩,⟨(R Z721 u80 80),Z1763,Z2938,(R (R Z3977 u79 79) u120 120)⟩,⟨(R u82 Z998 82),Z2027,Z3335,Z4093⟩⟩,⟨⟨(R u1 Z207 1),Z1267,Z2331,Z3800⟩,⟨Z558,Z1473,Z2683,Z3923⟩,⟨(R (R u16 Z803 16) u32 32),(R u34 Z1813 34),(R u63 Z3024 63),Z4008⟩,⟨Z1046,Z2096,Z3517,(R Z4115 u112 112)⟩⟩,⟨⟨Z282,(R u18 Z1306 18),(R u63 Z2390 63),Z3835⟩,⟨(R Z617 u80 80),(R Z1526 u32 32),Z2753,Z3941⟩,⟨(R u82 Z910 82),Z1887,(R u63 Z3126 63),(R Z4033 u126 126)⟩,⟨Z1076,(R u98 Z2160 98),Z3603,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4154 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,Z2224,Z3706⟩,⟨(R u65 Z441 65),Z1369,(R Z2538 u97 97),Z3884⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1669 1) 34),Z2865,(R Z3963 u79 79)⟩,⟨Z965,Z1971,(R u63 Z3240 63),Z4058⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1213 96),Z2276,Z3761⟩,⟨Z522,Z1428,(R (R Z2641 u119 119) u123 123),(R Z3910 u72 72)⟩,⟨(R u16 Z726 16),Z1770,(R (R Z2961 u123 123) u125 125),Z3984⟩,⟨(R u82 Z1009 82),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z3352,(R Z4103 u103 103)⟩⟩,⟨⟨(R u65 Z225 65),Z1274,Z2337,Z3806⟩,⟨Z565,Z1490,Z2721,Z3929⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R u63 Z3031 63),(R Z4013 u124 124)⟩,⟨Z1053,(R Z2112 u97 97),Z3539,(R Z4120 u120 120)⟩⟩,⟨⟨Z308,(R u82 Z1322 82),(R u63 Z2398 63),Z3858⟩,⟨Z628,Z1534,Z2768,Z3945⟩,⟨Z924,(R (R Z1900 u97 97) u103 103),(R u63 Z3136 63),Z4039⟩,⟨(R u82 Z1103 82),Z2172,Z3632,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4158 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1177 u95 95) u119 119),Z2230,Z3721⟩,⟨(R u65 Z449 65),(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),(R Z3896 u72 72)⟩,⟨Z703,(R u98 Z1737 98),(R Z2880 u64 64),(R (R Z3969 u79 79) u103 103)⟩,⟨Z970,Z1984,(R u63 Z3246 63),Z4062⟩⟩,⟨⟨Z175,Z1242,Z2300,Z3765⟩,⟨Z530,Z1452,Z2647,(R (R Z3914 u72 72) u120 120)⟩,⟨(R u16 Z779 16),Z1792,Z2969,Z3996⟩,⟨Z1021,Z2074,Z3472,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1285,Z2345,Z3826⟩,⟨Z599,(R (R Z1499 u95 95) u125 125),Z2733,Z3933⟩,⟨(R u82 (R u65 Z866 65) 82),Z1852,Z3085,Z4017⟩,⟨Z1063,(R u34 Z2122 34),Z3546,(R Z4124 u112 112)⟩⟩,⟨⟨Z315,(R u82 Z1329 82),Z2446,Z3863⟩,⟨Z633,(R u63 Z1568 63),(R u63 Z2808 63),Z3951⟩,⟨Z937,(R u34 Z1910 34),(R u63 Z3140 63),Z4044⟩,⟨(R u82 Z1114 82),Z2195,Z3641,(R (R Z4140 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4162 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1181 u95 95) u119 119),Z2239,Z3735⟩,⟨Z486,Z1403,(R u98 (R u82 Z2586 82) 98),(R Z3900 u72 72)⟩,⟨Z716,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,(R Z3973 u79 79)⟩,⟨(R u18 Z983 18),Z2019,Z3325,Z4081⟩⟩,⟨⟨(R Z191 u66 66),Z1256,(R (R Z2325 u111 111) u125 125),Z3786⟩,⟨Z546,Z1465,Z2656,Z3918⟩,⟨(R u16 Z786 16),(R u34 Z1801 34),(R (R Z3012 u124 124) u126 126),Z4004⟩,⟨Z1032,Z2089,Z3495,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1290 18),(R (R Z2378 u112 112) u126 126),Z3830⟩,⟨(R Z613 u80 80),Z1510,(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R u82 Z902 82),Z1867,(R Z3093 u64 64),(R Z4025 u112 112)⟩,⟨Z1070,(R u98 Z2151 98),Z3575,Z4128⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1337,(R Z2456 u64 64),Z3874⟩,⟨Z651,(R u63 Z1573 63),(R u63 Z2817 63),Z3955⟩,⟨Z950,(R u98 Z1936 98),Z3194,(R Z4048 u124 124)⟩,⟨Z1126,Z2205,Z3665,(R Z4145 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4150 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1153,(R (R Z2221 u111 111) u123 123),Z3684⟩,⟨(R u1 Z424 1),Z1364,Z2513,Z3881⟩,⟨Z664,(R u34 (R u1 Z1663 1) 34),(R u63 Z2826 63),(R Z3960 u126 126)⟩,⟨Z962,(R u98 Z1950 98),(R u63 Z3237 63),Z4055⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4167 u124 124) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1198,Z2258,Z3758⟩,⟨Z512,Z1423,Z2619,(R Z3907 u72 72)⟩,⟨Z722,Z1764,Z2958,(R Z3978 u79 79)⟩,⟨(R u82 Z999 82),Z2028,Z3337,(R Z4095 u120 120)⟩⟩,⟨⟨(R u1 Z212 1),Z1268,Z2332,Z3801⟩,⟨(R Z559 u79 79),Z1478,(R (R Z2694 u120 120) u124 124),Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),(R u63 Z3025 63),(R Z4009 u120 120)⟩,⟨Z1048,Z2102,Z3521,Z4116⟩⟩,⟨⟨Z293,Z1311,(R u63 Z2392 63),Z3837⟩,⟨Z618,(R u96 Z1527 96),Z2755,Z3942⟩,⟨(R u82 (R Z916 u66 66) 82),Z1888,(R u63 Z3127 63),Z4034⟩,⟨(R u18 Z1077 18),(R u98 Z2161 98),Z3604,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,Z2226,Z3716⟩,⟨(R u65 Z443 65),Z1381,(R Z2539 u97 97),Z3885⟩,⟨Z671,(R u34 (R Z1729 u2 2) 34),Z2871,(R Z3964 u79 79)⟩,⟨Z966,Z1979,(R u63 Z3243 63),Z4059⟩⟩,⟨⟨Z139,(R (R Z1231 u72 72) u120 120),Z2281,Z3762⟩,⟨Z524,(R u96 Z1432 96),(R (R Z2642 u119 119) u123 123),(R Z3911 u72 72)⟩,⟨(R u16 Z729 16),Z1780,(R (R Z2964 u123 123) u125 125),Z3985⟩,⟨(R u82 Z1010 82),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z3392,(R Z4104 u103 103)⟩⟩,⟨⟨(R u65 Z226 65),Z1277,Z2339,Z3808⟩,⟨Z593,(R (R Z1495 u95 95) u125 125),Z2722,Z3930⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),(R u63 Z3035 63),(R Z4014 u124 124)⟩,⟨Z1057,(R Z2114 u97 97),Z3540,Z4121⟩⟩,⟨⟨Z309,(R u82 Z1323 82),(R u63 Z2399 63),Z3859⟩,⟨Z630,(R u96 Z1538 96),Z2789,Z3947⟩,⟨Z926,(R (R Z1901 u97 97) u103 103),(R u63 Z3137 63),Z4040⟩,⟨(R u82 Z1107 82),Z2174,Z3633,(R (R Z4137 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4159,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1178 u119 119),Z2231,Z3722⟩,⟨(R u65 Z450 65),(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R (R Z3897 u72 72) u79 79)⟩,⟨Z704,(R u98 Z1739 98),(R Z2881 u64 64),(R Z3970 u79 79)⟩,⟨(R u18 Z971 18),Z2013,(R (R u63 Z3247 63) u64 64),(R Z4063 u124 124)⟩⟩,⟨⟨Z176,Z1247,Z2302,Z3773⟩,⟨Z531,Z1453,Z2652,(R Z3915 u72 72)⟩,⟨(R u16 Z781 16),(R (R Z1794 u97 97) u103 103),Z2977,Z3997⟩,⟨Z1023,Z2076,Z3488,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z1286,Z2362,Z3827⟩,⟨Z606,Z1500,Z2736,Z3934⟩,⟨(R u18 Z896 18),Z1854,Z3086,Z4018⟩,⟨Z1064,(R u34 Z2128 34),Z3553,Z4125⟩⟩,⟨⟨Z317,(R u82 Z1331 82),(R u16 Z2448 16),Z3866⟩,⟨Z634,(R u63 Z1569 63),(R u63 Z2811 63),(R Z3952 u112 112)⟩,⟨Z941,(R u34 Z1911 34),Z3182,Z4045⟩,⟨(R u82 Z1115 82),Z2196,Z3642,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4163 u120 120) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,Z2240,Z3737⟩,⟨Z497,Z1404,(R u98 (R u82 Z2587 82) 98),(R Z3901 u72 72)⟩,⟨(R Z718 u80 80),Z1746,Z2933,(R Z3974 u79 79)⟩,⟨(R u18 Z985 18),Z2020,Z3327,Z4083⟩⟩,⟨⟨Z194,Z1262,(R (R Z2326 u111 111) u125 125),Z3787⟩,⟨Z547,Z1469,Z2664,(R Z3919 u79 79)⟩,⟨(R u16 Z790 16),(R u34 Z1802 34),(R (R Z3017 u124 124) u126 126),Z4005⟩,⟨Z1037,Z2091,Z3496,(R (R Z4112 u103 103) u124 124)⟩⟩,⟨⟨Z244,(R u18 Z1293 18),(R (R Z2379 u112 112) u126 126),Z3831⟩,⟨(R Z614 u80 80),Z1519,(R (R Z2750 u119 119) u125 125),(R Z3938 u124 124)⟩,⟨(R u82 Z903 82),Z1872,(R Z3094 u64 64),Z4028⟩,⟨Z1071,(R u98 Z2152 98),Z3579,(R Z4129 u120 120)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1341,Z2488,Z3875⟩,⟨Z652,(R u128 (R u96 Z1645 96) 128),(R u63 Z2820 63),Z3956⟩,⟨Z951,(R u98 Z1937 98),(R Z3198 u64 64),(R Z4049 u126 126)⟩,⟨Z1129,Z2211,Z3670,(R Z4146 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4152 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1154,(R (R Z2222 u111 111) u123 123),Z3686⟩,⟨(R u1 Z426 1),Z1366,Z2525,Z3882⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1666 1) 34),Z2860,(R Z3961 u79 79)⟩,⟨Z963,Z1955,(R u63 Z3238 63),(R Z4056 u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1203 u32 32),(R (R Z2270 u112 112) u124 124),Z3759⟩,⟨Z518,(R u96 Z1425 96),Z2620,(R Z3908 u72 72)⟩,⟨(R Z723 u80 80),Z1765,(R (R Z2959 u123 123) u125 125),(R (R Z3979 u79 79) u124 124)⟩,⟨(R u82 Z1000 82),Z2030,Z3339,(R Z4099 u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z1271,Z2333,Z3803⟩,⟨(R Z560 u79 79),Z1479,(R (R Z2699 u120 120) u124 124),Z3926⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R u63 Z3029 63),(R Z4010 u120 120)⟩,⟨Z1051,Z2106,Z3525,Z4117⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u82 Z1316 82),(R u63 Z2394 63),Z3839⟩,⟨Z621,(R u96 Z1528 96),Z2762,Z3943⟩,⟨Z917,Z1898,(R u63 Z3128 63),Z4036⟩,⟨(R u18 Z1081 18),(R u98 Z2163 98),Z3613,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4156 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2228,Z3718⟩,⟨(R u65 Z446 65),(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3886⟩,⟨(R u16 Z674 16),(R u98 Z1735 98),Z2872,(R Z3965 u79 79)⟩,⟨Z967,Z1982,(R u63 Z3244 63),Z4060⟩⟩,⟨⟨Z141,Z1235,Z2297,Z3763⟩,⟨Z525,(R u96 Z1437 96),(R (R Z2645 u119 119) u123 123),(R Z3912 u72 72)⟩,⟨Z735,Z1781,Z2965,Z3986⟩,⟨(R u82 Z1011 82),Z2064,Z3465,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),Z1280,Z2341,Z3809⟩,⟨Z594,(R (R Z1496 u95 95) u125 125),Z2724,(R Z3931 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1841 98),(R u63 Z3036 63),(R Z4015 u126 126)⟩,⟨Z1058,(R Z2115 u97 97),Z3542,(R Z4122 u124 124)⟩⟩,⟨⟨Z310,(R u82 Z1325 82),(R u63 Z2401 63),Z3860⟩,⟨Z631,(R u96 Z1540 96),(R (R Z2801 u120 120) u126 126),(R Z3949 u103 103)⟩,⟨Z934,Z1905,(R u63 Z3138 63),(R Z4041 u112 112)⟩,⟨(R u82 Z1108 82),Z2191,Z3635,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4160 u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1179 u95 95) u119 119),Z2233,Z3724⟩,⟨(R u65 Z452 65),Z1394,(R u98 (R u82 Z2577 82) 98),(R Z3898 u72 72)⟩,⟨Z714,(R u98 Z1740 98),(R Z2883 u64 64),(R Z3971 u79 79)⟩,⟨(R u18 Z972 18),Z2014,Z3317,(R Z4064 u126 126)⟩⟩,⟨⟨Z187,Z1248,Z2320,Z3774⟩,⟨Z541,Z1455,Z2654,(R (R Z3916 u72 72) u124 124)⟩,⟨(R u16 Z782 16),(R (R Z1795 u97 97) u103 103),Z2978,(R Z3999 u112 112)⟩,⟨Z1025,Z2077,Z3491,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),Z1287,Z2364,Z3828⟩,⟨Z607,Z1507,Z2745,Z3935⟩,⟨(R u18 (R Z900 u2 2) 18),Z1855,Z3087,Z4020⟩,⟨Z1065,(R u98 Z2145 98),Z3566,Z4126⟩⟩,⟨⟨Z318,(R u82 Z1332 82),(R u16 Z2450 16),Z3868⟩,⟨Z637,(R u63 Z1571 63),(R u63 Z2814 63),Z3953⟩,⟨Z948,(R u34 Z1916 34),Z3183,(R Z4046 u120 120)⟩,⟨(R u82 Z1120 82),Z2198,Z3644,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4164 u120 120) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1186,Z2242,Z3738⟩,⟨Z498,Z1410,Z2594,(R Z3902 u72 72)⟩,⟨(R Z719 u80 80),Z1751,Z2934,(R Z3975 u79 79)⟩,⟨Z995,Z2021,Z3328,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z205 1),Z1264,(R (R Z2328 u111 111) u125 125),Z3789⟩,⟨Z548,Z1470,Z2665,Z3920⟩,⟨(R u16 Z792 16),(R u34 Z1810 34),(R u63 Z3019 63),Z4006⟩,⟨Z1038,Z2093,Z3498,(R (R Z4113 u103 103) u126 126)⟩⟩,⟨⟨Z247,(R u18 Z1299 18),(R u63 Z2385 63),Z3832⟩,⟨Z615,Z1520,(R Z2751 u125 125),(R Z3939 u126 126)⟩,⟨(R u82 Z906 82),Z1877,(R Z3096 u64 64),Z4029⟩,⟨Z1072,(R u98 Z2154 98),Z3591,Z4130⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1342,Z2499,Z3876⟩,⟨Z653,(R u128 (R u96 Z1647 96) 128),(R u63 Z2821 63),(R Z3957 u120 120)⟩,⟨Z952,(R u98 Z1938 98),(R Z3199 u64 64),Z4051⟩,⟨Z1130,(R (R Z2217 u111 111) u123 123),Z3680,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1155,Z2223,Z3697⟩,⟨(R u65 Z440 65),Z1367,(R Z2537 u97 97),Z3883⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1668 1) 34),Z2862,(R Z3962 u79 79)⟩,⟨Z964,Z1962,(R u63 Z3239 63),Z4057⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1210 96),(R (R Z2275 u112 112) u124 124),Z3760⟩,⟨Z519,(R u96 Z1426 96),Z2636,(R (R Z3909 u72 72) u112 112)⟩,⟨(R u16 Z725 16),Z1769,(R (R Z2960 u123 123) u125 125),(R (R Z3980 u79 79) u126 126)⟩,⟨(R u82 Z1008 82),Z2031,Z3341,(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z221 65),Z1273,Z2335,Z3805⟩,⟨(R Z564 u79 79),Z1481,Z2700,(R Z3928 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),(R u63 Z3030 63),Z4012⟩,⟨Z1052,Z2109,Z3536,Z4118⟩⟩,⟨⟨Z300,(R u82 Z1319 82),(R u63 Z2396 63),Z3854⟩,⟨Z622,(R u96 Z1529 96),Z2767,Z3944⟩,⟨Z922,(R (R Z1899 u97 97) u103 103),(R u63 Z3135 63),(R Z4038 u103 103)⟩,⟨(R u18 Z1087 18),Z2170,Z3620,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4157 u126 126),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1176 u95 95),Z2229,Z3719⟩,⟨(R u65 Z447 65),(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),(R Z3895 u72 72)⟩,⟨(R u16 Z675 16),(R u98 Z1736 98),Z2878,(R Z3967 u79 79)⟩,⟨Z969,Z1983,(R u63 Z3245 63),(R Z4061 u120 120)⟩⟩,⟨⟨(R Z163 u2 2),Z1236,Z2299,Z3764⟩,⟨Z529,Z1447,(R (R Z2646 u119 119) u123 123),(R Z3913 u72 72)⟩,⟨Z750,Z1782,Z2966,(R Z3993 u103 103)⟩,⟨(R u82 Z1012 82),Z2065,Z3467,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),Z1282,Z2343,Z3823⟩,⟨Z595,(R (R Z1497 u95 95) u125 125),Z2726,Z3932⟩,⟨(R u82 (R u65 Z864 65) 82),Z1850,(R u63 Z3037 63),(R Z4016 u126 126)⟩,⟨Z1059,(R u34 Z2119 34),Z3543,(R Z4123 u126 126)⟩⟩,⟨⟨Z314,(R u82 Z1328 82),(R u63 Z2402 63),Z3861⟩,⟨Z632,(R u63 Z1566 63),(R (R Z2805 u120 120) u126 126),Z3950⟩,⟨Z935,(R u34 Z1906 34),(R u63 Z3139 63),Z4043⟩,⟨(R u82 Z1109 82),Z2193,Z3639,(R (R Z4139 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4161 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1180 u95 95) u119 119),Z2235,Z3733⟩,⟨Z459,Z1398,(R u98 (R u82 Z2583 82) 98),(R Z3899 u72 72)⟩,⟨Z715,(R u98 Z1742 98),(R Z2884 u64 64),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u18 Z981 18),Z2016,Z3318,(R Z4079 u103 103)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1254,(R (R Z2323 u111 111) u125 125),Z3784⟩,⟨Z542,Z1464,Z2655,(R (R Z3917 u72 72) u126 126)⟩,⟨(R u16 Z784 16),(R u34 Z1800 34),Z3001,(R Z4000 u112 112)⟩,⟨Z1027,Z2088,Z3493,(R (R Z4110 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z1288,(R (R Z2376 u112 112) u126 126),Z3829⟩,⟨(R Z612 u80 80),Z1509,(R (R Z2747 u119 119) u125 125),(R Z3936 u120 120)⟩,⟨(R u82 Z901 82),Z1866,(R Z3092 u64 64),Z4024⟩,⟨Z1069,(R u98 Z2148 98),Z3572,Z4127⟩⟩,⟨⟨Z320,(R u82 Z1334 82),(R u16 Z2453 16),Z3873⟩,⟨Z650,(R u63 Z1572 63),(R u63 Z2815 63),Z3954⟩,⟨Z949,(R u34 Z1917 34),Z3185,Z4047⟩,⟨(R u82 Z1121 82),Z2200,Z3661,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4165 u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1189,Z2243,Z3739⟩,⟨(R Z509 u66 66),Z1414,Z2615,(R Z3904 u72 72)⟩,⟨(R Z720 u80 80),Z1754,Z2935,(R Z3976 u79 79)⟩,⟨(R u82 Z997 82),Z2025,Z3333,Z4091⟩⟩,⟨⟨(R u1 Z206 1),Z1265,Z2329,Z3791⟩,⟨Z554,Z1471,Z2671,Z3921⟩,⟨(R u16 Z795 16),(R u34 Z1811 34),(R u63 Z3023 63),Z4007⟩,⟨Z1044,Z2094,Z3510,Z4114⟩⟩,⟨⟨Z281,(R u18 Z1303 18),(R u63 Z2388 63),Z3833⟩,⟨(R Z616 u80 80),(R Z1521 u32 32),(R (R Z2752 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨(R u82 Z907 82),Z1886,(R u63 Z3125 63),(R Z4030 u120 120)⟩,⟨Z1074,(R u98 Z2157 98),Z3596,(R Z4131 u124 124)⟩⟩,⟨⟨Z376,Z1344,Z2511,Z3877⟩,⟨Z654,(R u128 (R u96 Z1650 96) 128),(R u63 Z2823 63),Z3958⟩,⟨Z960,(R u98 Z1948 98),(R Z3200 u64 64),(R Z4053 u103 103)⟩,⟨Z1141,(R Z2218 u111 111),Z3682,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
