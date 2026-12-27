import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s2575632 : Store4 := (node (node (node (node (node (lf 155655) (lf 16175194347) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 2105591) (lf 15503646887) (lf 15503646887)) (node (lf 9076653869361651925142) (lf 3440993) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16107839694) (lf 119859653066816) (lf 16107839694) (lf 16107839694))) (node (node (lf 1237015) (lf 16376553650) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 3285391) (lf 12684992683) (lf 12684992683)) (node (lf 136902151184565) (lf 3539321) (lf 136902151184565) (lf 136902151184565)) (node (lf 5973401625) (lf 138552827412566) (lf 5973401625) (lf 5973401625))) (node (node (lf 3959644171) (lf 16577781975) (lf 3959644171) (lf 3959644171)) (node (lf 12953460905) (lf 3522847) (lf 12953460905) (lf 12953460905)) (node (lf 95509714816837451367415836) (lf 119856968712216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 51133398229021)) (node (node (lf 270353) (lf 1024059) (lf 270353) (lf 270353)) (node (lf 4094074931) (lf 3440961) (lf 4094074931) (lf 4094074931)) (node (lf 1564859) (lf 128655075131446) (lf 1564859) (lf 1564859)) (lf 66528037642343))) (node (node (node (lf 2617368583) (lf 16040943823) (lf 2617368583) (lf 2617368583)) (node (lf 11879653543) (lf 2023647) (lf 11879653543) (lf 11879653543)) (node (lf 35737953558553) (lf 3285391) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852466261) (lf 1753174) (lf 7852466261) (lf 7852466261))) (node (node (lf 47832447000599) (lf 139104933028083) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906349229) (lf 3482023) (lf 15906349229) (lf 15906349229)) (node (lf 9150418326558640242840) (lf 85771570872336) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564376728) (lf 136354072559706) (lf 14564376728) (lf 14564376728))) (node (node (lf 12483526811) (lf 1693419988130267224) (lf 12483526811) (lf 12483526811)) (node (lf 132504104607917) (lf 3326245) (lf 132504104607917) (lf 132504104607917)) (node (lf 139100906021037) (lf 105563585773596) (lf 139100906021037) (lf 139100906021037)) (lf 14967070935)) (node (node (lf 106113677893777) (lf 876635) (lf 106113677893777) (lf 106113677893777)) (node (lf 12685058227) (lf 3293509) (lf 12685058227) (lf 12685058227)) (node (lf 106115557171377) (lf 1523770) (lf 106115557171377) (lf 106115557171377)) (lf 136355549880488))) (node (node (node (lf 1171471) (lf 202317723697256) (lf 1171471) (lf 1171471)) (node (lf 15637815465) (lf 1153056760510791870) (lf 15637815465) (lf 15637815465)) (node (lf 66524816023577) (lf 3506545) (lf 66524816023577) (lf 66524816023577)) (node (lf 1540279456911376406) (lf 1966192) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 84628054252200188107210772) (lf 136355885498548) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16040419495) (lf 3490073) (lf 16040419495) (lf 16040419495)) (node (lf 102816351084699) (lf 128652524994576) (lf 102816351084699) (lf 102816351084699)) (node (lf 6107586587) (lf 136354877866086) (lf 6107586587) (lf 6107586587))) (node (node (lf 1288047087359016974) (lf 1693419987324829752) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 11289920815357093109778) (lf 3309875) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 106115557073053) (lf 128653330300956) (lf 106115557073053) (lf 106115557073053)) (lf 193520221224992)) (node (node (lf 1482921) (lf 8389566557) (lf 1482921) (lf 1482921)) (node (lf 16443220149) (lf 3342675) (lf 16443220149) (lf 16443220149)) (node (lf 9445602264933595480224) (lf 126456320278586) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15973834922))) (node (node (node (lf 1812111379) (lf 7852679219) (lf 1812111379) (lf 1812111379)) (node (lf 15772115115) (lf 17249018049) (lf 15772115115) (lf 15772115115)) (node (lf 106115288719513) (lf 3424633) (lf 106115288719513) (lf 106115288719513)) (node (lf 135254830145686) (lf 128656685744206) (lf 135254830145686) (lf 135254830145686))) (node (node (lf 1946378259) (lf 16712130743) (lf 1946378259) (lf 1946378259)) (node (lf 1071961176328683662) (lf 3359007) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 855786745484361882) (lf 102264782405656) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14765744282) (lf 138554169589866) (lf 14765744282) (lf 14765744282))) (node (node (lf 1318945) (lf 9445854497302006923448) (lf 1318945) (lf 1318945)) (node (lf 133603213631667) (lf 3522871) (lf 133603213631667) (lf 133603213631667)) (node (lf 12953575611) (lf 1490998) (lf 12953575611) (lf 12953575611)) (lf 135255904026855)) (node (node (lf 1324114368224616454) (lf 139104664527037) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 101717107957927) (lf 3539287) (lf 101717107957927) (lf 101717107957927)) (node (lf 12027736546106405347334) (lf 136351925076026) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 139104127639725)))) (node (node (node (node (lf 141838208024582) (lf 16175194343) (lf 141838208024582) (lf 141838208024582)) (node (lf 126456052383911) (lf 2105567) (lf 126456052383911) (lf 126456052383911)) (node (lf 9076653869361651826838) (lf 3490145) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033618214931) (lf 128655746220096) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 1677910035) (lf 16510771378) (lf 1677910035) (lf 1677910035)) (node (lf 15906218155) (lf 3293443) (lf 15906218155) (lf 15906218155)) (node (lf 136901614280857) (lf 3187075) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426882121) (lf 126458467762266) (lf 66526426882121) (lf 66526426882121))) (node (node (lf 6107389979) (lf 16577781943) (lf 6107389979) (lf 6107389979)) (node (lf 11879653521) (lf 3178789) (lf 11879653521) (lf 11879653521)) (node (lf 106115557187765) (lf 128653061865496) (lf 106115557187765) (lf 106115557187765)) (lf 139103053766813)) (node (node (lf 532513) (lf 942187) (lf 532513) (lf 532513)) (node (lf 7852171315) (lf 3506497) (lf 7852171315) (lf 7852171315)) (node (lf 1564855) (lf 133053121708086) (lf 1564855) (lf 1564855)) (lf 136904835915945))) (node (node (node (lf 4764852231) (lf 1958123) (lf 4764852231) (lf 4764852231)) (node (lf 12416524455) (lf 2023615) (lf 12416524455) (lf 12416524455)) (node (lf 66524816023607) (lf 3375473) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852433429) (lf 1785946) (lf 7852433429) (lf 7852433429))) (node (node (lf 5838921751) (lf 136905641320629) (lf 5838921751) (lf 5838921751)) (node (lf 11879669927) (lf 3514795) (lf 11879669927) (lf 11879669927)) (node (lf 1531963) (lf 102264245534736) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 138553095848026) (lf 1794139) (lf 1794139))) (node (node (lf 33537051025429) (lf 1693419988130267192) (lf 33537051025429) (lf 33537051025429)) (node (lf 106114751733905) (lf 3309863) (lf 106114751733905) (lf 106114751733905)) (node (lf 139100906021021) (lf 1277980) (lf 139100906021021) (lf 139100906021021)) (lf 14967070927)) (node (node (lf 106113677861009) (lf 876603) (lf 106113677861009) (lf 106113677861009)) (node (lf 16443154611) (lf 3293511) (lf 16443154611) (lf 16443154611)) (node (lf 106115557105825) (lf 113262180548666) (lf 106115557105825) (lf 106115557105825)) (lf 15973843179))) (node (node (node (lf 5301739535) (lf 202317723664432) (lf 5301739535) (lf 5301739535)) (node (lf 12550774955) (lf 17249050873) (lf 12550774955) (lf 12550774955)) (node (lf 106115288719541) (lf 3342709) (lf 106115288719541) (lf 106115288719541)) (node (lf 1540278906820018198) (lf 1982578) (lf 1540278906820018198) (lf 1540278906820018198))) (node (node (lf 84628054252200188107210760) (lf 138555110105268) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1071961176731369638) (lf 3522841) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 855787295844221098) (lf 136349106503696) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12765561280206010400794) (lf 138553901154406) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 157232310468630) (lf 136905641238745) (lf 157232310468630) (lf 157232310468630)) (node (lf 102816619602099) (lf 3359031) (lf 102816619602099) (lf 102816619602099)) (node (lf 139101174472877) (lf 131951865233436) (lf 139101174472877) (lf 139101174472877)) (lf 23623073824)) (node (node (lf 1482925) (lf 8389566525) (lf 1482925) (lf 1482925)) (node (lf 1396146674501828630) (lf 3359063) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 9445602264933327044768) (lf 128655343566906) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1941613))) (node (node (node (lf 3422773267) (lf 16510779635) (lf 3422773267) (lf 3422773267)) (node (lf 128655344107691) (lf 17248952513) (lf 128655344107691) (lf 128655344107691)) (node (lf 136902151184567) (lf 3449251) (lf 136902151184567) (lf 136902151184567)) (node (lf 1777753) (lf 131955220676686) (lf 1777753) (lf 1777753))) (node (node (lf 1946378251) (lf 16577880295) (lf 1946378251) (lf 1946378251)) (node (lf 1450033) (lf 3440927) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 105563317338136) (lf 1548349) (lf 1548349)) (node (lf 14899962010) (lf 138554572243056) (lf 14899962010) (lf 14899962010))) (node (node (lf 270365) (lf 1024115) (lf 270365) (lf 270365)) (node (lf 102266796671155) (lf 3277117) (lf 102266796671155) (lf 102266796671155)) (node (lf 12953575607) (lf 113261912113206) (lf 12953575607) (lf 12953575607)) (lf 1108016365787996326)) (node (node (lf 12282306727) (lf 1153060609204256956) (lf 12282306727) (lf 12282306727)) (node (lf 101717107957911) (lf 3539291) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033081294923) (lf 138550948364346) (lf 50033081294923) (lf 50033081294923)) (lf 139104396091565)))) (node (node (node (node (lf 1006706695) (lf 1974511) (lf 1006706695) (lf 1006706695)) (node (lf 3288670247) (lf 2105535) (lf 3288670247) (lf 3288670247)) (node (lf 1515577) (lf 3514795) (lf 1515577) (lf 1515577)) (node (lf 12470512453668838203410) (lf 136352327729216) (lf 12470512453668838203410) (lf 12470512453668838203410))) (node (node (lf 3691192343) (lf 2007157) (lf 3691192343) (lf 3691192343)) (node (lf 12685025453) (lf 3350935) (lf 12685025453) (lf 12685025453)) (node (lf 106115288604825) (lf 3383707) (lf 106115288604825) (lf 106115288604825)) (node (lf 66526426882073) (lf 128657491050586) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 85232590957988797898440714) (lf 16577650871) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953460881) (lf 3260709) (lf 12953460881) (lf 12953460881)) (node (lf 106115557187757) (lf 136349643374616) (lf 106115557187757) (lf 106115557187757)) (lf 16913244378)) (node (node (lf 4362346521) (lf 942171) (lf 4362346521) (lf 4362346521)) (node (lf 4094074901) (lf 3522881) (lf 4094074901) (lf 4094074901)) (node (lf 1441187618913452064) (lf 136351656640566) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 131957033582760))) (node (node (node (lf 92919001391241) (lf 1958119) (lf 92919001391241) (lf 92919001391241)) (node (lf 15637749927) (lf 1958111) (lf 15637749927) (lf 15637749927)) (node (lf 66524279136297) (lf 3457393) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 1884262) (lf 1761367) (lf 1761367))) (node (node (lf 118209782161559) (lf 139104664576181) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040468651) (lf 3547567) (lf 16040468651) (lf 16040468651)) (node (lf 4094124059) (lf 105562780467216) (lf 4094124059) (lf 4094124059)) (node (lf 6241869907) (lf 128658296356966) (lf 6241869907) (lf 6241869907))) (node (node (lf 51129237069845) (lf 1693419988130136120) (lf 51129237069845) (lf 51129237069845)) (node (lf 132504104607913) (lf 3162419) (lf 132504104607913) (lf 132504104607913)) (node (lf 106115557138589) (lf 119857237147676) (lf 106115557138589) (lf 106115557138589)) (lf 14967038159)) (node (node (lf 160532187676712) (lf 745531) (lf 160532187676712) (lf 160532187676712)) (node (lf 12685090997) (lf 3359055) (lf 12685090997) (lf 12685090997)) (node (lf 9445602264933595545776) (lf 117660227125306) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 130857723322538))) (node (node (node (lf 13825605775) (lf 9445818464107210014896) (lf 13825605775) (lf 13825605775)) (node (lf 15772000427) (lf 17249050865) (lf 15772000427) (lf 15772000427)) (node (lf 136901614297269) (lf 3252619) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881943) (lf 2031736) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 119307817394327) (lf 16712130803) (lf 119307817394327) (lf 119307817394327)) (node (lf 1071961176731369614) (lf 3244315) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 855787295844221082) (lf 85772107743256) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14899970267) (lf 133056611369066) (lf 14899970267) (lf 14899970267))) (node (node (lf 157232310468622) (lf 9445854497302812360888) (lf 157232310468622) (lf 157232310468622)) (node (lf 133602945179827) (lf 3424567) (lf 133602945179827) (lf 133602945179827)) (node (lf 139101174472861) (lf 102266795671606) (lf 139101174472861) (lf 139101174472861)) (lf 23623041056)) (node (node (lf 12081004712) (lf 8389369917) (lf 12081004712) (lf 12081004712)) (node (lf 1396146674501730326) (lf 3424599) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 178126521466952) (lf 131953878499386) (lf 178126521466952) (lf 178126521466952)) (lf 139104396091627))) (node (node (node (lf 5570256915) (lf 135256306770098) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 3162371) (lf 4094042157) (lf 4094042157)) (node (lf 101717107875993) (lf 3473785) (lf 101717107875993) (lf 101717107875993)) (node (lf 66526426882133) (lf 136353267253326) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 3959660571) (lf 16577880279) (lf 3959660571) (lf 3959660571)) (node (lf 12953460909) (lf 3473695) (lf 12953460909) (lf 12953460909)) (node (lf 35738221977629) (lf 1245208) (lf 35738221977629) (lf 35738221977629)) (node (lf 1810525) (lf 138554706460786) (lf 1810525) (lf 1810525))) (node (node (lf 4362346521) (lf 1024107) (lf 4362346521) (lf 4362346521)) (node (lf 133053122248883) (lf 3350935) (lf 133053122248883) (lf 133053122248883)) (node (lf 1581247) (lf 117659958689846) (lf 1581247) (lf 1581247)) (lf 135255904018598)) (node (node (lf 15503532199) (lf 1153060609204125884) (lf 15503532199) (lf 15503532199)) (node (lf 100617327796375) (lf 3318163) (lf 100617327796375) (lf 100617327796375)) (node (lf 1695823) (lf 1572928) (lf 1695823) (lf 1695823)) (lf 131957302050988)))) (node (node (node (node (lf 4764803079) (lf 16040943847) (lf 4764803079) (lf 4764803079)) (node (lf 3288670217) (lf 2023663) (lf 3288670217) (lf 3288670217)) (node (lf 66524279136309) (lf 3539297) (lf 66524279136309) (lf 66524279136309)) (node (lf 6241820755) (lf 1687630) (lf 6241820755) (lf 6241820755))) (node (node (lf 5838675991) (lf 13724936101522781667380) (lf 5838675991) (lf 5838675991)) (node (lf 15906250925) (lf 3449251) (lf 15906250925) (lf 15906250925)) (node (lf 136902151184553) (lf 83572547584016) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120901657) (lf 131956025983066) (lf 8120901657) (lf 8120901657))) (node (node (lf 120409073885339) (lf 2039929) (lf 120409073885339) (lf 120409073885339)) (node (lf 16174817457) (lf 3309861) (lf 16174817457) (lf 16174817457)) (node (lf 139101174472891) (lf 102265050841116) (lf 139101174472891) (lf 139101174472891)) (lf 16913244316)) (node (node (lf 106113677893785) (lf 942139) (lf 106113677893785) (lf 106113677893785)) (node (lf 12416622771) (lf 3547567) (lf 12416622771) (lf 12416622771)) (node (lf 1441187618644951072) (lf 105565599039546) (lf 1441187618644951072) (lf 1441187618644951072)) (lf 136355080093864))) (node (node (node (lf 1812062219) (lf 1958095) (lf 1812062219) (lf 1812062219)) (node (lf 12416589993) (lf 1827007) (lf 12416589993) (lf 12416589993)) (node (lf 66524279136281) (lf 3482023) (lf 66524279136281) (lf 66524279136281)) (node (lf 1540279456911474710) (lf 1917034) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 14362542231) (lf 139104933028021) (lf 14362542231) (lf 14362542231)) (node (lf 16040468647) (lf 3375385) (lf 16040468647) (lf 16040468647)) (node (lf 103916399648939) (lf 1179664) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869851) (lf 131956831289446) (lf 6241869851) (lf 6241869851))) (node (node (lf 51131384569883) (lf 13872496542763149099064) (lf 51131384569883) (lf 51131384569883)) (node (lf 1466419) (lf 3277107) (lf 1466419) (lf 1466419)) (node (lf 139101174472885) (lf 126454307012636) (lf 139101174472885) (lf 139101174472885)) (lf 122610177982670)) (node (node (lf 1417385) (lf 2072701) (lf 1417385) (lf 1417385)) (node (lf 16443187381) (lf 3457359) (lf 16443187381) (lf 16443187381)) (node (lf 9445602264933595545760) (lf 119859250413626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 130857723322538))) (node (node (node (lf 7674638256168252850312) (lf 1990771) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 129205167038635) (lf 17249050817) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115288719529) (lf 3375481) (lf 106115288719529) (lf 106115288719529)) (node (lf 135254427492502) (lf 2064508) (lf 135254427492502) (lf 135254427492502))) (node (node (lf 1269787) (lf 16712130791) (lf 1269787) (lf 1269787)) (node (lf 1071961176731336846) (lf 3326235) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 855787295844155546) (lf 100065759117336) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060556427418) (lf 136355146301546) (lf 122060556427418) (lf 122060556427418))) (node (node (lf 157232310435854) (lf 9445854497302812229816) (lf 157232310435854) (lf 157232310435854)) (node (lf 133603213615283) (lf 3506487) (lf 133603213615283) (lf 133603213615283)) (node (lf 9298010295745849426076) (lf 105565330604086) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 57731273252903)) (node (node (lf 1368103) (lf 139104664527069) (lf 1368103) (lf 1368103)) (node (lf 1396146124410372118) (lf 3490135) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 56630687948871) (lf 133053390143546) (lf 56630687948871) (lf 56630687948871)) (lf 132507057873069))) (node (node (node (lf 5570453523) (lf 135256306770098) (lf 5570453523) (lf 5570453523)) (node (lf 11879686315) (lf 3227907) (lf 11879686315) (lf 11879686315)) (node (lf 106115288703129) (lf 3506553) (lf 106115288703129) (lf 106115288703129)) (node (lf 8120901719) (lf 136353804124246) (lf 8120901719) (lf 8120901719))) (node (node (lf 6107144219) (lf 16577880247) (lf 6107144219) (lf 6107144219)) (node (lf 16174686381) (lf 3490079) (lf 16174686381) (lf 16174686381)) (node (lf 35738221912093) (lf 117657945423896) (lf 35738221912093) (lf 35738221912093)) (node (lf 6241869853) (lf 138555109113976) (lf 6241869853) (lf 6241869853))) (node (node (lf 270361) (lf 1024091) (lf 270361) (lf 270361)) (node (lf 133053390684339) (lf 3375425) (lf 133053390684339) (lf 133053390684339)) (node (lf 12819325111) (lf 119858981978166) (lf 12819325111) (lf 12819325111)) (lf 1908841)) (node (node (lf 127005875314855) (lf 1153060608667254972) (lf 127005875314855) (lf 127005875314855)) (node (lf 9076653869361651925158) (lf 3375457) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 183623744012302) (lf 113262583201856) (lf 183623744012302) (lf 183623744012302)) (lf 138554573168812)))))
set_option maxRecDepth 65536 in
private def p2575632 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9215cc3250571 0xdc09a42e5855a 0xf0e18d83188783 0xc6c18042e185c2) (w 0xf160ea83198632 0x78412443c7849a 0xf2e15c82fe8793 0xf361698325062d)) (q (w 0xb021e7c08d03d1 0x26405c42ad855a 0x9a4135836e8173 0xb3619182cc8583) (w 0xf021e8c0ef0465 0x8a410f43c18276 0x7d60fa81ea87a7 0xc0a1eac11f00e9))) (q (q (w 0xb8e17183d7860a 0x5ca177c30f05dd 0xa9c16a430f819a 0xb561e581d2854f) (w 0xf661b7825f06f5 0x2ca1eac12507a9 0xc9416943db8102 0xb86170824c85a7)) (q (w 0xb5a1eec2d305bd 0xf7e15f80f50556 0xbd615d831b05e9 0xc94179431b8322) (w 0xaea1f0c31705e7 0x2f40b843e3854e 0xafa1f3c15307cb 0x23403a42ab8556)))) (q (q (q (w 0xfa605e8074857f 0xb1406882a1059d 0xfa606083e88543 0xa9603682a50591) (w 0x4ca164c23f0521 0xfae0a2816d013e 0x95c12c822b057d 0xfbe0a3813487db)) (q (w 0x7ba1f8c0990165 0x31c0b643f38132 0xbb619282ec87eb 0x3fa15ec2ef0579) (w 0x9b41d242ef81d2 0xfa2160c2c106e6 0xbbe0ad808105de 0x2da0f3c1e70429))) (q (q (w 0x8560ad807b0182 0xc961b8803d069d 0x56c0a180d30265 0xaa6154830c869f) (w 0x7be05080a903dd 0xc3607380ed0269 0xc16183230539 0xf34128429d80da)) (q (w 0x42c1a2432381ea 0x43c12643458212 0x89409d827c879b 0xdf4085839487ef) (w 0x5941ee80f287f3 0x28405280b487bb 0xff608b816c87f7 0xe121ffc2890375))))) (q (q (q (q (w 0x6941264401821e 0x5cc07681708807 0x5bc0478128880b 0xc14188412982e2) (w 0x864150806c8623 0xbd40c7421981c6 0x9c02942a180a6 0x101e06c822285eb)) (q (w 0x102607983e300ad 0x5ba170c2e102c9 0x3c4099440b80ce 0xf2c0ea440d81d6) (w 0x14a02ac055081f 0xf141284411807a 0xa421e2c1e1034e 0xc44181441382be))) (q (q (w 0xc461f180f28607 0x14a20ac40f00a5 0xa4218dc02b0636 0xc1417b441782b2) (w 0xb6617382d885ef 0x3fa20cc02b00a5 0x35410e441b822e 0xf3c0ee441d8456)) (q (w 0x2340f243cf83b2 0x5d61748174883f 0x86c11180eb0465 0x108601580f285d3) (w 0x6ea211c11105c1 0x8fc20344258392 0x104e11f8412880f 0xfb21f5c15907d5)))) (q (q (q (w 0x5a417743ed846a 0xa8e151800282d3 0x1b2001c29f0005 0xb14036429f8586) (w 0x1b6163806c8587 0xaca158c3050561 0xc5400142b385ce 0xb0e18482c28007)) (q (w 0xa8a162c2fd05d5 0xbf40ba42a385fa 0xade16e82b682eb 0x5d20b4c24302d1) (w 0xb420bac1a3033a 0xfc20c419d8546 0xb460a3827e858f 0x93216ec029031d))) (q (q (w 0xb9418b816507ee 0xa42173c2f905e6 0x872101c2030486 0xb8c0e842eb845a) (w 0xa5c20b42e382ca 0xbf6023813485df 0x87216ac2d500a5 0x25c0ff430581ae)) (q (w 0x3fa184c1f103d6 0xc5611f815f01b2 0xfde08d829902d9 0xa4c117811504a9) (w 0x109e06e8132882f 0x10a60ac814502d9 0x9ea215c09103c9 0x68416e442d83f2)))))) (q (q (q (q (q (w 0xc6618c81d085bb 0x14a217c02b00ad 0x7520d8c18f0362 0x84a218c2110606) (w 0x95a109c1d50606 0x942044433845e 0x81c11d8290886b 0x10e61348360886f)) (q (w 0xb8a1b2c11106c9 0x4e2171c1a70222 0x9f209cc13701d2 0x35c099427d81d2) (w 0x32c09281728877 0x10fe0a6816e887b 0x7740ef80770645 0x2fc0f341df83b2))) (q (q (w 0x3ac06d40bf80de 0x86a06dc2230436 0x110611a83238452 0xcb2221c02b031d) (w 0xf41a9432d80c2 0x7dc0f6435386ea 0xa5c16844458402 0x111e118827a85a3)) (q (w 0x2ca1e8c3d10439 0xc641264449840a 0x112e07681328633 0x1136047808b0165) (w 0x2fa227c149084d 0x2fe14a81fb040a 0x25414ac1f903d9 0xfec09b44518416)))) (q (q (q (w 0x39c22543fb8126 0xea40d383408897 0x6fe0df834688a7 0x5ba22ac20b03e1) (w 0x2640fe44578286 0x3bc225845984f6 0x36006801688b7 0x2e200bc09908a9)) (q (w 0x2640f840b98416 0x117604c844c88ab 0x49e14c812702e5 0x5ba22fc1fd04f5) (w 0x116e0a1829708b6 0x2ca230c41f04a9 0xa3c14680a3014e 0x5640a3816c88c7))) (q (q (w 0xcf40d2839488cb 0x11a60d3833e88cf 0x11ae060811702e5 0xe7e2338469073d) (w 0x11b605e815302d9 0xa4206fc0df01fd 0x8f4111446f8416 0x103604c840c88e3)) (q (w 0xfca20bc239082d 0x18c19643f38416 0x11a60cf8468865b 0xf4a232c29708c9) (w 0x58405c43d3846a 0x107611c841c8173 0x11b21fac29b07e9 0x5841fd446d852e))))) (q (q (q (q (w 0x116e039845a87f7 0x11b21fac15d07e9 0x58422d446d82ba 0x19603282e288b7) (w 0x5b2171c2330439 0x11d603a84738226 0x814040807b03cd 0x8e4040846088ef)) (q (w 0x76a23cc2390206 0x7fc0f641db83d2 0x5140a1807483d3 0x33606683fc83ff) (w 0x9fa1e8c0d907a1 0x34c03a43fd83f6 0x10a605e842888f7 0x50c1a780ab02d9))) (q (q (w 0xb6e16182da88fb 0x92a23fc0c102d9 0x72c0dd448183c2 0x121611f821e8907) (w 0x117a243c0d90265 0x7c40fe44898462 0x1224053844683fb 0x29e05381ec8913)) (q (w 0xa42245c07f03b9 0x40a246c23d0392 0xa3c144811d00f6 0xf601e834c823b) (w 0x3fa1a6c1590265 0x99c1b4448f82b6 0x8d411482548923 0xf6021803c8927)))) (q (q (q (w 0xdca021c1470699 0xcfa1a6c26704c6 0xd7219fc02b004a 0xcfe19f8337004e) (w 0x106a1aec02b01e9 0xfda20dc15b047e 0x56c23943f782b6 0xa5604b829488e7)) (q (w 0x5c2247c11b091d 0x3e40594495818a 0x36424244978266 0xde404c83b6890b) (w 0x5fa24cc26d04d2 0x204231417f82ee 0x126e00880b688c7 0x47e0a6811f0815))) (q (q (w 0x39e07480e707e9 0x9ea053c09f014d 0x11dc224414d81da 0x3be077814c8817) (w 0x105a0a6c42b0925 0x35417541e583ca 0x6241134417847e 0x3fa0c4c24b04a2)) (q (w 0x37a076c0e901da 0x97c1d2422780f6 0x674068424b84ba 0xc15a8044833b) (w 0x11415b82f08007 0x672022c01d030a 0xc4420c401b8036 0xb6c0a041858056))))))) (q (q (q (q (q (q (w 0x6760d682a08283 0x6b612e825b0769 0x426084802907b9 0xcda0d4c1a904ad) (w 0xcea15ac34506ca 0xa5215bc3450802 0x38c00d4295851a 0xa0c0a483fc81c7)) (q (w 0x74c18182108293 0x86600f821885b7 0x37a178c2610755 0x6bc0ce407f80fe) (w 0x9d413882e0833b 0xab417981b0835f 0x7420d8c30705fe 0xbc20cec1b1033a))) (q (q (w 0x9b41d441b184da 0x9d614681f084e3 0x95a178c2890435 0xee2091c1230456) (w 0x92e12583ab04d2 0x95e1ad810b0739 0xd22115c22b04a9 0x27c03a425580b6)) (q (w 0xda4135838e813f 0xddc13583b48607 0x98c1dc4311869a 0xdac1358398866f) (w 0xdd42408378868b 0x9ac1db434986e2 0x184194434d86f2 0xa0c21e432980b6)))) (q (q (q (w 0x53c22f4365851e 0x9a41d4436b80e6 0x3c410e4399876e 0xdca074c28901d2) (w 0x9741bd421d84c2 0x9ac1b0437384d6 0x6c41ec436186aa 0x99c13083bc8363)) (q (w 0xdec12d8376874b 0x1ac1b2425b874a 0x18c02f833a86cb 0xd0413683388677) (w 0xd7c136835486ef 0xa3414481d886f7 0x9c0d0819c874b 0x17c02d8334833b))) (q (q (w 0xeae0bb83ae866b 0x10ca0d3c1a706f1 0x69c19c4115822a 0xe7c0e48452834f) (w 0x32c0348126875f 0x18402f832680d3 0x49e08b830e8197 0xef210ec3730439)) (q (w 0xee20d6c1ad066e 0xeb210ec373043a 0x1fa187c37104d6 0x10b203fc0710486) (w 0xc9e118829702a6 0x123a19bc15f090d 0xa4c24943738472 0xed610381f0875b))))) (q (q (q (q (w 0xc9a1d2c1e30749 0xa4c0a6432780e6 0xee60b18478829b 0x86a1dec16308f9) (w 0x8fc1e843d98476 0xef608983bc87a3 0x1d21eec34f00e9 0x78410943fd8146)) (q (w 0x49e0ad81268427 0x10061a1826b0671 0xde2215c11308ad 0x82c1f8442d84e2) (w 0x8340ed43f180f6 0xf720edc2430102 0x67c1b643dd8132 0xc26105830886db))) (q (q (w 0x7a2219c1ad04b6 0x7a610581450132 0x20421ec20d03b9 0x3360ad80cc8893) (w 0x79c03a81f70359 0xfd406382050226 0x56c1018433019a 0xfc40d641e78866)) (q (w 0x79c0b5815b03fe 0x44c03a416b84b6 0x2f4060815b02de 0x79c0f481ac83cf) (w 0x7a608b807483cf 0x10140b88173028a 0x11220f3c15b03ce 0x5ac0f341f78486)))) (q (q (q (w 0x101403a41e784b6 0x49e093815b018e 0x5c405480a10815 0x5ac0f381270192) (w 0xef418a40a982b6 0x8fc06c83d105c6 0x5ae237821c8193 0xe820f3c20b0591)) (q (w 0x8fc0b541ff833e 0x2a60ad80a90192 0xda2064c15107c9 0x2040ee415184c2) (w 0x89e038822682d7 0x1fe0ad811700fd 0x10aa18ac113087d 0x56c18a43a182b6))) (q (q (w 0x56c08b8226862b 0x1224056834e877b 0x67c10940ad828e 0xe241c8838d072a) (w 0x10c21a7c0bb00b2 0xe341ca83d183c2 0x7cc02c839f0722 0x11942398119088e)) (q (w 0xd3e0548147069e 0xc9c1ee80c107e1 0x3ec0cc432782b6 0x45c22383fd0086) (w 0xbbc056846508e6 0x2b61938147048a 0xd3c0b883a10911 0xc9c0a3815b015a)))))) (q (q (q (q (q (w 0x2fc23a40ad8152 0x2fe0ad80cd018e 0x2c4049841b00e9 0x104c06c833705d6) (w 0x51c05f80ad047e 0x9b41d140ad8152 0x53c23940b186e2 0x3360cf8394817f)) (q (w 0x3ee1b482670725 0xdb41bc4245815a 0x9140f3830285d7 0x5ca056c0ad02b6) (w 0x56c23541e78182 0x11b403a424580ea 0xbbc1de81da864f 0x90c0ad820d0592))) (q (q (w 0x2b410180a9015a 0xc240d640a982b6 0x2b605482970536 0x11ec07f80ab0265) (w 0x76e0498074835b 0x2b414b828105d1 0xa5c12d40ad8152 0xa0417480a9015a)) (q (w 0x1d2054c0a9052e 0x9a41c040ad80f6 0xb26136838a8407 0x101c1c9433786d2) (w 0xd9c1368380869f 0x98c00b838e86db 0x101c1d1c3930743 0x9560318254877b)))) (q (q (q (w 0xdf21eec1c3036d 0x18c1b643e580c6 0xdd413683a687e3 0x104e03d80b28817) (w 0x9f2132c2650725 0x8040fa427d81d6 0x106e131838e8403 0xadc1ab442b8726)) (q (w 0xd5e0318382856f 0xa421c0c0630701 0x10fe102843382ba 0x79a219c20b0865) (w 0xf7c02941e7824a 0xdae14b836a87bf 0x32c223c15d0929 0x35c0ed40cb80b2))) (q (q (w 0x4de0b08137026a 0x2ca0e9c3d703a5 0x57406440918122 0xd0c13483408193) (w 0xd0e21c835e83b7 0xe3a0a6c08f0299 0x86c13b826907e6 0xb241c58369038a)) (q (w 0x1240dd41c5847a 0x5fc15e80568093 0x4c02b42bd8026 0xc400c80528593) (w 0xbcc0c840198046 0x8ec21e4023862e 0xfce225842687af 0x4ca15ac2b5056d))))) (q (q (q (q (w 0x9941c5413382c2 0x8e4149811484cb 0x95e12b837e822b 0x5941e0805d05e9) (w 0x17414782e5055a 0xa0c08b847e8527 0x6b40b642b7851e 0x10a41478289056e)) (q (w 0x5410a41ad8506 0x6b60a181ac802b 0xc22090c1210455 0x20c0594215852a) (w 0xa560ac816c8457 0x27a0f3c15d03cd 0x23e0b8816f011e 0x1404e80e50539))) (q (q (w 0x59c00c8031010e 0x21e0b280570066 0x27e1bc810b06cd 0x39614182990151) (w 0x6b2140c2810445 0x51424b41ad8226 0x58c21480bd0126 0x6d20a2c28d0506)) (q (w 0x22405c42998386 0x2640b0820b016a 0x2e606c83a2816b 0xa0c14a80d307d1) (w 0x1d406084128613 0x4bc069828f051a 0x34c0f481450612 0x6b405640d3828a)))) (q (q (q (w 0xa3c07f828307d6 0x1d2056c0d30512 0x2b408b8113028a 0x2ac0f68310815b) (w 0x3bc05f80eb01fe 0xa3c1468289045a 0x712069c28304f6 0xa3c1468283091a)) (q (w 0x414112831881df 0x3bc1cf80cb064e 0x34c11883270232 0xadc13d827f037a) (w 0x26a065c0ad0506 0x30403d80b303d6 0x1d404dc28f051a 0x2b40658153029e))) (q (q (w 0x45c10d82268197 0x54c13c814f00ea 0x3ea069c28f0512 0xa3c14480ff01aa) (w 0x7f20a2c0ad0226 0xfd40a280ab051a 0xa0c03a8113017e 0x2b406580d3056e)) (q (w 0xcf41e283908157 0x41408c8059071a 0x11b41f381fb08c6 0xa3c14180cb0156) (w 0x31419440ab872a 0xa3c141811902e6 0x89a065c33500b2 0xa3c144811705d2)))))))) (q (q (q (q (q (q (q (w 0x2ac05681b0822f 0x5160f7821c8233 0xa3c146828302da 0x53e05e80ad0156) (w 0xa2413382e30725 0x25410e41ad80e6 0x7a6147828d0166 0x7a40a780f90359)) (q (w 0xda405680ab017a 0xa240b540f9815a 0x11b40a2414f851a 0xa341fb80ad0236) (w 0x96a07cc0f9017a 0x3ac06a83b90156 0xa24141810101ce 0x39e08980ad051e))) (q (q (w 0x4061b882610765 0x5160ff82130775 0x9841ba82eb0425 0x6c40e48101028a) (w 0x2ec05680ab072a 0x107412d4101818e 0xd40d44145815a 0xa0c08a822f032a)) (q (w 0x44c08081450512 0x96a01ac05901ce 0xa3c0b680ad01d2 0x44c1418035017e) (w 0x39e0e481b0806b 0xa34144816b0069 0x5a42308100806b 0x5bc06580ed01e2)))) (q (q (q (w 0xd418a812702e6 0xa3c14482830226 0x3e403a403581f2 0xa0c12240cb806a) (w 0x52074c0f9006a 0x26c069815700d2 0xa3c1468075056e 0x2b40e48119039a)) (q (w 0x1d200ac03501f2 0x3e405680ab022e 0x19c0174069806a 0x26c06981570206) (w 0x46c06582b700f6 0xd4074801500d2 0x2b4147828901f2 0x2240a680de802b))) (q (q (w 0x22c1868074805f 0x48420f8372806b 0x1a611c80e501aa 0x113a044c0b906e5) (w 0x67c0e8407380e6 0x57c05c80fe8137 0x9741cb40ab8472 0xd9c13583828173)) (q (w 0x34e0cf83888197 0x3c002804b0005 0x640198031025a 0xab4159816500ae) (w 0xa840c782f905ca 0xe22002c02700ba 0x54054405d88e2 0x3561e9842a8153))))) (q (q (q (q (w 0xcc2031c0630195 0x88a06fc32b04d6 0xd42074c42b047e 0xa64076c34704d6) (w 0x3c6160821d00b6 0x3b406f8155088d 0xa0c031805b00c2 0x18610e805901e2)) (q (w 0xbf2031c04707b9 0xa5c12a80f18296 0x51c12a40f9850a 0xca4223825481ff) (w 0x18c07fc0ff00b2 0x3fa07cc06101f2 0x3e4141828f01e2 0x9a41ab40f180c2))) (q (q (w 0x3c414b80f98702 0x3c607880f881ff 0x5c404780c708b5 0x3c40a381590086) (w 0x186030805901fe 0xe5a078c25d071d 0xe3a030c0f100c2 0xa5c05f40b98172)) (q (w 0x3c60e481b4817f 0xf9a04bc0970889 0xa6c21f40f982ba 0x4060b1822681ff) (w 0x3e2081c05f0339 0x25c10a40f9852e 0x63c10c824c812f 0x93400480e28227)))) (q (q (q (w 0x38e007835d0842 0xe001800f085d 0x4561db825d077d 0x2e208bc2030705) (w 0x8941e340d581aa 0x10ac1a68221021e 0x684074836100c2 0x46605c842b07a6)) (q (w 0xdaa090c2230855 0x5c4047822d018e 0xc0c0ac81470086 0x23e05c82970856) (w 0x1062093c19f0631 0x76c2018321055a 0x5160da83430732 0x5361c58269071d))) (q (q (w 0x119408283d50289 0xb4405183fd0182 0xdc021806101d2 0x8940ac8147026a) (w 0x4841448229045a 0x28e21580b90442 0xf5423383190729 0x1d40608465020a)) (q (w 0x8a4116822500c2 0x28c0de842b0442 0x2e402180930172 0x9240eb80788087) (w 0x6c11282cb01ee 0x41c08682210546 0xec01c80e30016 0x106421784110322)))))) (q (q (q (q (q (w 0xab416c82f30786 0x74418382ff0602 0x3b406a834d033e 0x10ac10b81bd0386) (w 0xac16080b900c2 0xe6074804306c2 0xdc1a281cb036d 0xac16084190592)) (q (w 0x67c03580df081e 0x1e602181188077 0x18403c803b0801 0xd340748361011e) (w 0xe6021803901aa 0x34a002c1a50009 0x38414e403b831a 0x21400e800f0016))) (q (q (w 0x3cc2218191013a 0x59c20c842f01ea 0xb9415682d905e6 0xb841268321062e) (w 0x42c11082250076 0xe406580610856 0x2e07483610056 0x10ac00583d30699)) (q (w 0xf4c1ca400b8172 0x49a00ec0b90856 0x6d41ac83f9037a 0x1840748289048e) (w 0x7411082250072 0xee21582230856 0x64a021c1d702f1 0x6a00fc043003e)))) (q (q (q (w 0x108409e800f0012 0x594217841906ba 0x2617282ad05b2 0x6240688001003d) (w 0xa7c1628313059a 0x38409f806d054a 0x10840b28167010a 0xae415382df06ba)) (q (w 0x6085802b0576 0x68c09f80850225 0xb7c000816502ce 0xf7c15c82f90642) (w 0xfc1638009030a 0x502000c02b0216 0x59c070809d010a 0x106415c82df02ca))) (q (q (w 0x6e015818507be 0x6c01b81610269 0x400dc3510296 0x9bc030842b042e) (w 0x42c005812b0172 0xe408b80e90686 0x6134803b003a 0x2e413780610035)) (q (w 0x45c085800b0256 0xec1a1801d0072 0x6ca00dc26901d2 0x3440e0817b0306) (w 0x1b408982cf02ea 0x4f409f80850586 0xc8416f816502ce 0xf7c15c82f905f6))))) (q (q (q (q (w 0xfc1638009030a 0x10ac10b80010036 0x42c005812b00c2 0xac00e8039022e) (w 0xe2c074803b0686 0x6215805d0076 0xba004c0bb0935 0x2a408d823902b6)) (q (w 0xeb403f400b80e2 0x2c054811b03c6 0x1c421e81e48017 0xc9a00dc0a90472) (w 0x2a408d800b03ca 0x1d41918100803b 0xfdc05f846502a6 0x7e054811b0472))) (q (q (w 0x11b4040801b00e9 0x7400580a90236 0x2bc148400b803e 0x7c00580ab015a) (w 0x2a411c811b02b6 0x8e4224400b81ca 0x5441cb401b8152 0x2c0548089003b)) (q (w 0x1d4214801c803f 0x2a408d80e500d2 0x6c00f807b0016 0x8e400a84330856) (w 0x3fa005c0e50152 0x2a40058239002a 0xd04012835e8017 0xce40888378802b)))) (q (q (q (w 0x7e03380c88037 0x65a017c07d03b9 0xe60ec821b04a6 0x25c0e484410495) (w 0xf3a01dc3a500ea 0x8f403a82e90292 0xbc01d80ef051a 0xf3a017c28d047a)) (q (w 0xee146823d03f6 0x9fc05080a507b5 0xa3414182290076 0x77201dc0ef051e) (w 0x3f401c403f851a 0xe611e828d007e 0x8cc01d848b00e9 0x86c238828d0072))) (q (q (w 0x8f401780db047a 0xe604a822a805f 0xee0e480170361 0xfe03a809504e9) (w 0xee0e4803b0495 0xd52016c02d0239 0x7241604043813e 0x5b413c81ea80bb)) (q (w 0xa0c22880750182 0x1052030c28f051a 0xf41368015075e 0x1841784015866a) (w 0xc7a01ec03b00ba 0xd1c1a4805b03a6 0x1d2030c36f037e 0x182034c12508a2))))))) (q (q (q (q (q (q (w 0x10b200ac1c9002a 0x102c1bb80b1078a 0x540aa812900b2 0xa0c01e810500d2) (w 0x1741788225051e 0x560e4802f0076 0x9d40f084990751 0x4ec13f81f30422)) (q (w 0xaa4058836d02ca 0xa0c190831d05ca 0x9b424083a8807b 0x102c01e83490162) (w 0xdb4085837a80c3 0x894030804304e2 0x72400a83f105e2 0xbc02e803b01de))) (q (q (w 0xe9c1d783d0802b 0x78401e82508087 0xdd41b3801b034e 0x2c4005804304da) (w 0xb41ca800b0676 0x7ac0f981f900ea 0x5414681c90402 0x174100802f01de)) (q (w 0x5601d84410076 0x5400b81c90299 0x6c4206824a802b 0x8f413e821e8037) (w 0xb600a80ef0506 0x39a00dc22d0035 0x5411e802d060a 0x540e4828f0036)))) (q (q (q (w 0x6e1d5839a802b 0xb61aa826706c5 0xbe00e844101f5 0x201dc4250389) (w 0x77201ec42b01ae 0x992021c2070476 0x10ea02ec1c9002a 0x108a030c1590286)) (q (w 0x82422a406988d2 0x3ec036c4070856 0xe3c10481ea80e3 0x86c0da826b04ee) (w 0xcdc1b481cb05d2 0x1b40178071047e 0x5dc0cf819080db 0x1e6007804480e3))) (q (q (w 0x1f614d806703cd 0x10da03fc00b06f9 0xc02940858502 0x10e02183928007) (w 0x4c403a822d0441 0xd60ac80350116 0xaec0eb83c3049d 0x894028831b07be)) (q (w 0xf5c1108011071a 0x41401a8131016e 0xe540ac817100b2 0xcf4014844108ce) (w 0x51c14b829507aa 0xdc00583590712 0x1134030807480a3 0x33c21a408982b2))))) (q (q (q (q (w 0x14405b83ef0022 0xf5419e8089006a 0x5c402c8295020a 0xd6414b8159028e) (w 0x33c0c240358016 0x24c09b8133006e 0xd6402c810500de 0x8c1e440518016)) (q (w 0xe1c1c8822502ee 0x814014821b071a 0x119c143820d041e 0x1441ea8035067a) (w 0x5c41ac8441072a 0x5640058389052a 0x1162011c297028e 0x2f403a8061045a))) (q (q (w 0xa5c01180c70182 0x5c22f4023828e 0xa60638297028e 0xa4075840d0001) (w 0xa60ac80c100ea 0x5641f980990855 0x8c01482950016 0x1ca014c297028e)) (q (w 0x2c01180290126 0xb4c157402382b2 0xd611183928053 0x2028c24105dd) (w 0x48a030c265010a 0x1340224073846a 0x13622080b8808b 0xe4a042c23d0725)))) (q (q (q (w 0x8841c940898436 0x25e10b80dc811f 0xe4a04ec23b0725 0xfb41c9409f81b2) (w 0x28e17483928143 0xe4a052c4850725 0x11041c940a9882e 0x2b61ec83928157)) (q (w 0xe4a057c1370725 0xec1c940b181b6 0xb610b802c8077 0xe4a00ac0150725) (w 0x1341c9407380e6 0xa60148030809b 0x2ee1fc8255024d 0x6e205fc2890161))) (q (q (w 0x16c1a540c1806e 0xa6c00f807480b7 0x1460288022818f 0x1f603e811f018d) (w 0xab40b3800900ad 0x5c1b4400985ca 0xed411540c784ce 0x2c03780bd012a)) (q (w 0x2f600a81ce812b 0x106c121820b02d5 0x31e063841a8193 0x2d41fd813900e9) (w 0x2d610581610132 0x117201cc06f0071 0xe2a065c28f051a 0x24412c40d184be)))))) (q (q (q (q (q (w 0xa0c06580990142 0x1bc147828d0512 0x54042819880df 0xa340538038802b) (w 0x1d201cc04d051e 0xe4026802f00de 0xe60cd828300e6 0xec4192819f00a9)) (q (w 0x204021405582fe 0x324016404386b2 0x10c0fb8360805b 0xab42178055005a) (w 0x75417f82ed060e 0x4c197402d833e 0xe241ca8329005a 0xbc0e583870392))) (q (q (w 0x10e0d081d4805b 0x2d202ac0270829 0x10bc20c8011006e 0x3cc1f1805280df) (w 0x1ce1e5809a80a7 0x132042c0cf01e5 0x20400440918836 0x8940444081860e)) (q (w 0x64400380028137 0xaac17b80330032 0x9421082d70562 0x1e14d807c8007) (w 0x12440fb809d0161 0x6f403984188033 0x6404c803c8067 0x77404680ae80e7)))) (q (q (q (w 0x4bc04e820d03b2 0x7dc00c80970262 0x77404982be80fb 0xa2c030408d83b2) (w 0x1f400c808d0512 0xca030c20d00e6 0xe241ca803707ca 0x8dc1ff81b500a2)) (q (w 0x83404682890482 0xd6400c807300c2 0x11c0e3403383ee 0x6401981bb036a) (w 0x26401e808c808f 0x34400c80470512 0x93200cc033072e 0x83400c403387c2))) (q (q (w 0xf600b814c8033 0xd4098828d0376 0xc0a01ac3a1050e 0xcda01ac0350416) (w 0x1460e58047807a 0x6d402481c30039 0xda4028826d0716 0x534098848280a3)) (q (w 0xe1c02880170002 0x20c0c0800c80a3 0x31419e80b7000e 0x16c1f2805f0016) (w 0x5741f2400780b2 0xe22003c011000e 0xd6421283f9030a 0xd3c05580cf0262))))) (q (q (q (q (w 0xe3c13180b90002 0x4c1978007002e 0x1440be8047006a 0xfe4093400d8032) (w 0x2241ca8359044a 0xe241318091069e 0x6ec0dc81c9037a 0x1c006803707fe)) (q (w 0x1440be8013065e 0xd40238017071e 0x119405c400d8032 0x31405b80830116) (w 0x5c0b0800d0016 0x144009832f0022 0xe22006c019006a 0x10c40de819f01e2))) (q (q (w 0x7cc1c881e105b6 0xbc0f581f5072a 0x1c0068303003a 0x5f401a8013065e) (w 0x11c00c838d00a2 0x6d40e18048800f 0x7240bf8388801b 0x14400c838d001a)) (q (w 0xc2c1084007800e 0x7cc1c882ed03c2 0x7ac0fa8007072a 0xd4181801d005e) (w 0x2ea003c019071a 0x70c1c48023044a 0x6e401d8089037a 0x4c41ac839507fe)))) (q (q (q (w 0x2e4000834f0156 0x1c00b838f04c6 0x14a008c047000f 0x23a009c10f004a) (w 0xc1c11282d9010a 0xe2200cc1d1024e 0x7619e805d0342 0x21a012c05d0711)) (q (w 0x10417282ad0566 0xd60218415060e 0xee063806d0179 0xc8420182250149) (w 0x106088809f0526 0x15c096804f00f1 0xc840c382ad05ea 0x89412680690632))) (q (q (w 0x9c0888005015a 0x1600e805d00fe 0x4441e2803506e1 0x70c1734035804e) (w 0x6c02a83530322 0x9c08881cb0506 0x8040d58005006a 0x31c01d8395004a)) (q (w 0x16005837d003a 0x6bc0328273024d 0x9841b3401b8222 0x7400283970036) (w 0x1601283950016 0x31c002804106f9 0x1601283950016 0xa3c146808103a9))))))))) (q (q (q (q (q (w 0x6e0138111003a 0x22403882250065 0xd14013801b061e 0xa240888001013e) (w 0x141be81cb003a 0x2c0638395004a 0x16005833b0076 0xe2a005c40f00dd)) (q (w 0x6e02e83890206 0x14012c0c7017d 0xce0028358804f 0x1741c4801d0015) (w 0xa2005c033004e 0x61407980030096 0x33c15a83850212 0xe2408a80010046))) (q (q (w 0x62c02240038256 0xc5c01882dd079a 0xb5c16982b105ee 0x4c20480f3001e) (w 0x43c00c8001019e 0xe24063801d0006 0x17400d833f0356 0xcc013812b000a)) (q (w 0xe19e805f0016 0x244002c01103e1 0x132001c003051a 0x1dc07a400b802e) (w 0x30420a40098012 0x461468004801f 0x7c03381e700e9 0xc1478283023e)))) (q (q (q (w 0x2616c80088027 0x2200bc03b0049 0x5a004c28f051a 0x53c0584017807a) (w 0x2a200cc0c70512 0x2ca00dc03f018e 0xa3c14680c3000e 0xaf41994007802e)) (q (w 0x3c0cf83b1073a 0x1c01681c3065a 0x6c08e807b0042 0xe2400b81cb0006) (w 0xa24051801900ba 0xac1ac4007818e 0x31c00380b0801f 0x1e181802f0512))) (q (q (w 0x6600482f900e1 0x6e02e80cd0711 0xd641ca83f903bd 0xef414682890036) (w 0xef41c4800f000e 0x31c005800700ba 0xef41ac400b800e 0xfe400c400f800e)) (q (w 0xac1ca837d071a 0x1740058389001e 0xc8404d824c8033 0x95c0cf802b0012) (w 0x641bf839d06b6 0x5c0e580c70512 0x1c1de805d0712 0xbfc01c81d48013))))) (q (q (q (w 0xc063806f0572 0xe2400780090016 0x13402e8007077a 0x1e1f28009018e) (w 0x1d404a80f90439 0x3141b2806b080a 0xa3c1468283005a 0xe00380170006)) (q (w 0xe0018013000d 0x8c06382890145 0xe02e80070006 0x31c00180110099) (w 0xac00a83888007 0x3419b40078042 0x260a883970006 0x6d2005c0030375))) (q (w 0xc031400d8006 0x1610580048007 0x22007c09f0011 0x3c00040038006) (w 0x1c16a40018836 0xd6401b81bd00b6 0x4005800d0006 0x1402380b90836)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2575632 : (runProg 5 (evenMask 217) (s2575632,get4 s2575632 0) p2575632).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h23 h40 h61 h67 h69 h73 h97 h99 h101 h105 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u87 := (R u97 (R Z4021 u23 23) 97)
  have u48 := (R (R u97 Z4086 97) u112 112)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have good : Claims4 f s2575632 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z2834 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z961 87),(R u127 Z3249 127),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1390,Z3760,Z1390,Z1390⟩,⟨(R (R (R Z2058 u100 100) u102 102) u112 112),Z4069,(R (R (R Z2058 u100 100) u102 102) u112 112),(R (R (R Z2058 u100 100) u102 102) u112 112)⟩⟩,⟨⟨Z512,(R (R (R Z2963 u105 105) u113 113) u125 125),Z512,Z512⟩,⟨(R u82 Z1107 82),Z3324,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1433,Z3864,Z1433,Z1433⟩,⟨(R u48 Z2230 48),Z4123,(R u48 Z2230 48),(R u48 Z2230 48)⟩⟩,⟨⟨(R u15 Z632 15),(R u127 Z3061 127),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u87 Z1213 87),Z3467,(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨Z1525,Z3930,Z1525,Z1525⟩,Z2338⟩,⟨⟨(R u48 (R u15 Z786 15) 48),(R u63 (R u61 Z3128 61) 63),(R u48 (R u15 Z786 15) 48),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u18 Z1293 18),Z3616,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u127 (R u87 Z1594 87) 127),Z4045,(R u127 (R u87 Z1594 87) 127),(R u127 (R u87 Z1594 87) 127)⟩,Z2652⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u127 Z2846 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z997 82),(R u127 Z3258 127),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1400,Z3823,Z1400,Z1400⟩,⟨(R u34 Z2131 34),(R u97 Z4082 97),(R u34 Z2131 34),(R u34 Z2131 34)⟩⟩,⟨⟨Z522,Z2992,Z522,Z522⟩,⟨(R u82 Z1120 82),Z3335,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1444,Z3896,Z1444,Z1444⟩,⟨(R (R (R Z2271 u100 100) u106 106) u112 112),Z4131,(R (R (R Z2271 u100 100) u106 106) u112 112),(R (R (R Z2271 u100 100) u106 106) u112 112)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R Z3092 u59 59) u64 64),(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨Z1223,Z3496,Z1223,Z1223⟩,⟨Z1535,Z3946,Z1535,Z1535⟩,(R u127 Z2420 127)⟩,⟨⟨Z817,(R u63 (R u61 Z3138 61) 63),Z817,Z817⟩,⟨(R u82 Z1319 82),Z3639,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1643,(R u97 Z4052 97),Z1643,Z1643⟩,(R (R Z2699 u100 100) u114 114)⟩⟩,⟨⟨⟨Z300,(R (R (R Z2880 u40 40) u55 55) u64 64),Z300,Z300⟩,⟨(R u82 Z1009 82),(R u127 (R Z3263 u125 125) 127),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1413,Z3831,Z1413,Z1413⟩,⟨(R (R Z2195 u47 47) u59 59),(R u97 Z4096 97),(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨Z588,(R (R Z3015 u106 106) u114 114),Z588,Z588⟩,⟨(R u87 Z1168 87),Z3437,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z1490,Z3913,Z1490,Z1490⟩,⟨(R u61 Z2295 61),Z4156,(R u61 Z2295 61),(R u61 Z2295 61)⟩⟩,⟨⟨(R (R u15 Z746 15) u47 47),(R (R Z3096 u59 59) u64 64),(R (R u15 Z746 15) u47 47),(R (R u15 Z746 15) u47 47)⟩,⟨(R Z1260 u17 17),Z3560,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z1540,Z3956,Z1540,Z1540⟩,(R (R u48 (R Z2458 u47 47) 48) u64 64)⟩,⟨⟨(R u82 Z907 82),(R u61 Z3183 61),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),Z3706,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1656,Z4059,Z1656,Z1656⟩,(R (R (R Z2752 u101 101) u113 113) u125 125)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R u61 Z2919 61),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u87 Z1064 87),(R u127 Z3297 127),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1426,Z3860,Z1426,Z1426⟩,⟨(R (R Z2222 u99 99) u105 105),Z4109,(R (R Z2222 u99 99) u105 105),(R (R Z2222 u99 99) u105 105)⟩⟩,⟨⟨(R u15 Z619 15),(R u127 Z3051 127),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u87 Z1181 87),Z3460,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1499 u125 125),Z3924,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2327 u101 101) u105 105) u125 125),Z4161,(R (R (R Z2327 u101 101) u105 105) u125 125),(R (R (R Z2327 u101 101) u105 105) u125 125)⟩⟩,⟨⟨Z777,Z3122,Z777,Z777⟩,⟨Z1274,Z3579,Z1274,Z1274⟩,⟨(R u127 Z1583 127),(R u97 Z4037 97),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2641 u99 99) u113 113)⟩,⟨⟨(R (R Z940 u17 17) u23 23),Z3221,(R (R Z940 u17 17) u23 23),(R (R Z940 u17 17) u23 23)⟩,⟨Z1369,Z3724,Z1369,Z1369⟩,⟨(R Z1769 u33 33),Z4063,(R Z1769 u33 33),(R Z1769 u33 33)⟩,Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u127 Z2837 127),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z967 u67 67) u81 81),(R u127 Z3251 127),(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨Z1392,Z3762,Z1392,Z1392⟩,⟨Z2077,Z4074,Z2077,Z2077⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z2964 u105 105) u113 113) u125 125),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u82 Z1109 82),Z3325,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1436,Z3866,Z1436,Z1436⟩,⟨Z2231,Z4127,Z2231,Z2231⟩⟩,⟨⟨(R u15 Z634 15),(R u127 Z3062 127),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u87 Z1214 87),Z3488,(R u87 Z1214 87),(R u87 Z1214 87)⟩,⟨Z1527,Z3935,Z1527,Z1527⟩,Z2365⟩,⟨⟨(R u48 (R u15 Z787 15) 48),(R u63 (R u61 Z3135 61) 63),(R u48 (R u15 Z787 15) 48),(R u48 (R u15 Z787 15) 48)⟩,⟨(R u18 Z1297 18),Z3618,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u127 (R u87 Z1597 87) 127),Z4047,(R u127 (R u87 Z1597 87) 127),(R u127 (R u87 Z1597 87) 127)⟩,Z2682⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u127 (R u87 Z2847 87) 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z998 82),(R u127 Z3259 127),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1401,Z3826,Z1401,Z1401⟩,⟨(R u34 Z2137 34),(R u97 Z4084 97),(R u34 Z2137 34),(R u34 Z2137 34)⟩⟩,⟨⟨(R u15 Z531 15),Z2995,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u87 Z1156 87),Z3337,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1447,Z3902,Z1447,Z1447⟩,⟨Z2276,Z4132,Z2276,Z2276⟩⟩,⟨⟨Z677,(R (R Z3093 u59 59) u64 64),Z677,Z677⟩,⟨Z1225,Z3505,Z1225,Z1225⟩,⟨Z1536,(R u97 Z3948 97),Z1536,Z1536⟩,(R u127 Z2422 127)⟩,⟨⟨Z820,(R u63 (R u61 Z3139 61) 63),Z820,Z820⟩,⟨(R u82 Z1323 82),Z3649,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1646,Z4053,Z1646,Z1646⟩,(R (R (R Z2747 u101 101) u113 113) u125 125)⟩⟩,⟨⟨⟨(R u15 Z309 15),(R (R (R Z2884 u40 40) u55 55) u64 64),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u87 Z1051 87),(R u127 Z3291 127),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1421,Z3849,Z1421,Z1421⟩,⟨(R (R Z2196 u47 47) u59 59),(R u97 Z4098 97),(R (R Z2196 u47 47) u59 59),(R (R Z2196 u47 47) u59 59)⟩⟩,⟨⟨Z590,(R (R Z3017 u106 106) u114 114),Z590,Z590⟩,⟨(R u87 Z1177 87),Z3439,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z1495 u125 125),Z3916,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2298 u47 47),Z4157,(R Z2298 u47 47),(R Z2298 u47 47)⟩⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z3111,(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1262,Z3572,Z1262,Z1262⟩,⟨Z1541,Z3957,Z1541,Z1541⟩,(R (R u48 (R (R Z2459 u40 40) u47 47) 48) u64 64)⟩,⟨⟨(R u82 Z910 82),(R u61 Z3184 61),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3716,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1657,Z4060,Z1657,Z1657⟩,Z2753⟩⟩,⟨⟨⟨(R u1 Z423 1),(R (R (R Z2959 u105 105) u113 113) u125 125),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1074 u69 69) u81 81),(R u127 Z3299 127),(R (R Z1074 u69 69) u81 81),(R (R Z1074 u69 69) u81 81)⟩,⟨Z1427,Z3861,Z1427,Z1427⟩,⟨Z2223,Z4110,Z2223,Z2223⟩⟩,⟨⟨(R u15 Z620 15),(R u127 Z3055 127),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1182,Z3463,Z1182,Z1182⟩,⟨Z1500,Z3925,Z1500,Z1500⟩,⟨(R (R (R Z2328 u101 101) u105 105) u125 125),Z4164,(R (R (R Z2328 u101 101) u105 105) u125 125),(R (R (R Z2328 u101 101) u105 105) u125 125)⟩⟩,⟨⟨(R u48 (R u15 Z781 15) 48),(R u63 (R u61 Z3125 61) 63),(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨(R (R Z1282 u73 73) u81 81),Z3602,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u127 Z1586 127),Z4038,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2642 u113 113)⟩,⟨⟨(R u87 Z948 87),(R Z3225 u125 125),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1370,Z3741,Z1370,Z1370⟩,⟨Z1854,Z4064,Z1854,Z1854⟩,Z2794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u127 (R u87 Z2841 87) 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z971 18),(R u127 Z3252 127),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1394,Z3763,Z1394,Z1394⟩,⟨(R Z2089 u33 33),Z4077,(R Z2089 u33 33),(R Z2089 u33 33)⟩⟩,⟨⟨(R u15 Z518 15),Z2965,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u82 Z1113 82),Z3328,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1437,Z3881,Z1437,Z1437⟩,⟨Z2233,Z4128,Z2233,Z2233⟩⟩,⟨⟨Z643,(R u127 Z3063 127),Z643,Z643⟩,⟨(R u87 Z1216 87),Z3493,(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z1528,Z3938,Z1528,Z1528⟩,(R (R (R Z2376 u102 102) u106 106) u112 112)⟩,⟨⟨(R u48 Z796 48),(R u63 (R u61 Z3136 61) 63),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R u18 Z1305 18),Z3619,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z1629 u31 31) u64 64),Z4048,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩,(R (R Z2696 u100 100) u114 114)⟩⟩,⟨⟨⟨Z184,(R u127 (R u87 Z2850 87) 127),Z184,Z184⟩,⟨(R u82 Z1000 82),(R u127 Z3260 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1403,Z3829,Z1403,Z1403⟩,⟨Z2170,(R u97 Z4092 97),Z2170,Z2170⟩⟩,⟨⟨Z548,Z2998,Z548,Z548⟩,⟨(R u87 Z1159 87),Z3339,(R u87 Z1159 87),(R u87 Z1159 87)⟩,⟨(R u61 Z1457 61),Z3903,(R u61 Z1457 61),(R u61 Z1457 61)⟩,⟨(R u61 Z2282 61),Z4153,(R u61 Z2282 61),(R u61 Z2282 61)⟩⟩,⟨⟨Z678,(R (R Z3094 u59 59) u64 64),Z678,Z678⟩,⟨Z1226,Z3553,Z1226,Z1226⟩,⟨Z1538,Z3951,Z1538,Z1538⟩,(R u127 Z2425 127)⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u63 (R u61 Z3140 61) 63),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1325 82),Z3680,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z1654,Z4054,Z1654,Z1654⟩,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),Z2907,(R (R (R Z348 u67 67) u69 69) u79 79),(R (R (R Z348 u67 67) u69 69) u79 79)⟩,⟨(R u87 Z1053 87),(R u127 Z3292 127),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1424,Z3854,Z1424,Z1424⟩,⟨Z2203,(R u97 Z4100 97),Z2203,Z2203⟩⟩,⟨⟨Z598,(R u127 Z3045 127),Z598,Z598⟩,⟨(R u87 Z1179 87),Z3445,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1496 u125 125),Z3918,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2323 u101 101) u105 105) u125 125),Z4159,(R (R (R Z2323 u101 101) u105 105) u125 125),(R (R (R Z2323 u101 101) u105 105) u125 125)⟩⟩,⟨⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z3119,(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1265,Z3575,Z1265,Z1265⟩,⟨Z1542,Z4034,Z1542,Z1542⟩,(R (R u48 (R (R Z2460 u40 40) u47 47) 48) u64 64)⟩,⟨⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u61 Z3187 61),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3719,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z4061,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,Z2781⟩⟩,⟨⟨⟨(R u1 Z424 1),(R (R Z2960 u113 113) u125 125),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u18 Z1087 18),Z3317,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1428,Z3862,Z1428,Z1428⟩,⟨Z2226,Z4112,Z2226,Z2226⟩⟩,⟨⟨(R u15 Z621 15),(R u127 Z3056 127),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u87 Z1210 87),Z3464,(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z1512,(R u97 Z3927 97),Z1512,Z1512⟩,⟨Z2329,Z4166,Z2329,Z2329⟩⟩,⟨⟨(R u15 Z783 15),(R u63 (R u61 Z3126 61) 63),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨(R (R Z1285 u73 73) u81 81),Z3613,(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u127 (R u87 Z1588 87) 127),Z4039,(R u127 (R u87 Z1588 87) 127),(R u127 (R u87 Z1588 87) 127)⟩,(R (R Z2646 u99 99) u113 113)⟩,⟨⟨(R u87 Z950 87),(R Z3226 u125 125),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1381,Z3756,Z1381,Z1381⟩,⟨Z1958,(R u97 Z4066 97),Z1958,Z1958⟩,(R (R Z2802 u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R u127 Z2843 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u18 Z982 18),(R u127 Z3257 127),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1398,Z3764,Z1398,Z1398⟩,⟨(R u34 Z2122 34),(R u97 Z4080 97),(R u34 Z2122 34),(R u34 Z2122 34)⟩⟩,⟨⟨(R u15 Z519 15),(R Z2990 u50 50),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z1115 82),Z3333,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1438,Z3895,Z1438,Z1438⟩,⟨(R u48 Z2242 48),Z4129,(R u48 Z2242 48),(R u48 Z2242 48)⟩⟩,⟨⟨Z654,Z3071,Z654,Z654⟩,⟨(R u87 Z1217 87),Z3495,(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨Z1530,Z3945,Z1530,Z1530⟩,(R (R (R Z2381 u102 102) u106 106) u112 112)⟩,⟨⟨Z815,(R u63 (R u61 Z3137 61) 63),Z815,Z815⟩,⟨(R u82 Z1316 82),Z3620,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1631 u31 31) u64 64),Z4050,(R (R Z1631 u31 31) u64 64),(R (R Z1631 u31 31) u64 64)⟩,(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u127 (R u87 Z2852 87) 127),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u82 Z1007 82),(R u127 Z3262 127),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1404,Z3830,Z1404,Z1404⟩,⟨(R (R Z2193 u47 47) u59 59),(R u97 Z4094 97),(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z3004,(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u87 Z1162 87),Z3432,(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1478,(R u97 Z3905 97),Z1478,Z1478⟩,⟨(R u61 Z2286 61),Z4154,(R u61 Z2286 61),(R u61 Z2286 61)⟩⟩,⟨⟨Z681,(R Z3095 u59 59),Z681,Z681⟩,⟨Z1235,Z3559,Z1235,Z1235⟩,⟨Z1539,Z3955,Z1539,Z1539⟩,(R (R Z2430 u79 79) u112 112)⟩,⟨⟨(R u82 Z906 82),Z3177,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),Z3684,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1655,Z4055,Z1655,Z1655⟩,(R (R Z2750 u101 101) u125 125)⟩⟩,⟨⟨⟨Z404,Z2912,Z404,Z404⟩,⟨Z1058,(R u127 Z3294 127),Z1058,Z1058⟩,⟨Z1425,Z3858,Z1425,Z1425⟩,⟨(R (R Z2220 u99 99) u105 105),(R u97 Z4102 97),(R (R Z2220 u99 99) u105 105),(R (R Z2220 u99 99) u105 105)⟩⟩,⟨⟨Z618,(R u127 Z3049 127),Z618,Z618⟩,⟨(R u87 Z1180 87),Z3449,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1497 u125 125),Z3923,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2325 u105 105) u125 125),Z4160,(R (R Z2325 u105 105) u125 125),(R (R Z2325 u105 105) u125 125)⟩⟩,⟨⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z3120,(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1268,Z3578,Z1268,Z1268⟩,⟨Z1551,Z4035,Z1551,Z1551⟩,Z2604⟩,⟨⟨Z917,Z3220,Z917,Z917⟩,⟨(R (R Z1367 u31 31) u59 59),Z3722,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1763,Z4062,Z1763,Z1763⟩,Z2783⟩⟩,⟨⟨⟨(R u1 Z426 1),(R (R Z2961 u105 105) u125 125),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u82 Z1103 82),Z3321,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1432,Z3863,Z1432,Z1432⟩,⟨(R u48 Z2229 48),Z4122,(R u48 Z2229 48),(R u48 Z2229 48)⟩⟩,⟨⟨(R u15 Z622 15),(R u127 Z3057 127),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u87 Z1212 87),Z3465,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z1514,Z3929,Z1514,Z1514⟩,⟨(R u48 Z2333 48),Z4167,(R u48 Z2333 48),(R u48 Z2333 48)⟩⟩,⟨⟨(R u48 (R u15 Z784 15) 48),(R u63 (R u61 Z3127 61) 63),(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3614,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u127 Z1592 127),Z4040,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2647⟩,⟨⟨Z952,(R Z3227 u125 125),Z952,Z952⟩,⟨Z1389,Z3758,Z1389,Z1389⟩,⟨(R (R (R Z1983 u40 40) u47 47) u55 55),Z4067,(R (R (R Z1983 u40 40) u47 47) u55 55),(R (R (R Z1983 u40 40) u47 47) u55 55)⟩,(R (R Z2805 u102 102) u114 114)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2575632 ok2575632)
