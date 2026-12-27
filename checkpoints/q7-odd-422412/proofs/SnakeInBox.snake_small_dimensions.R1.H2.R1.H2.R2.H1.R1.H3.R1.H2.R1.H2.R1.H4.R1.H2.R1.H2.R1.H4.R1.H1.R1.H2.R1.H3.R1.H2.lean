import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2242484 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12819292319) (lf 9224480056519836844242) (lf 9518817198302440800262)) (node (lf 1269787) (lf 16040681615) (lf 16980599019) (lf 1269787)) (node (lf 129205167055019) (lf 138003542139083) (lf 3440987) (lf 129205167055019)) (node (lf 100617327796375) (lf 66528037642313) (lf 1597614) (lf 100617327796375))) (node (node (lf 13356032135) (lf 1679561) (lf 9298262528114529304756) (lf 13356032135)) (node (lf 12684845205) (lf 118211795902611) (lf 114852675792889672121417788) (lf 12684845205)) (node (lf 7010555477762724118670) (lf 14832853205) (lf 3391859) (lf 7010555477762724118670)) (node (lf 1515701) (lf 9224444022773874507946) (lf 128655343566906) (lf 1515701))) (node (node (lf 10671480967) (lf 127008023044231) (lf 16577880295) (lf 10671480967)) (node (lf 1417379) (lf 14832803989) (lf 909375) (lf 1417379)) (node (lf 1466419) (lf 1859683) (lf 3539327) (lf 1466419)) (node (lf 7010609527555859234970) (lf 7584211051) (lf 15369683030) (lf 7010609527555859234970))) (node (node (lf 10671546503) (lf 15772246155) (lf 1121531563521933496) (lf 10671546503)) (node (lf 127005875298439) (lf 14564384981) (lf 3482023) (lf 127005875298439)) (node (lf 12416622741) (lf 108203214782563847118798918) (lf 1425571) (lf 12416622741)) (node (lf 16980091061) (lf 111225898279995991998988336) (lf 16108003440) (lf 16980091061)))) (node (node (node (lf 1597575) (lf 12752224440) (lf 9224480055968940048562) (lf 1597575)) (node (lf 12550660251) (lf 130855441318030) (lf 16846315739) (lf 12550660251)) (node (lf 8633913990596238000266) (lf 990912328639266970) (lf 3342691) (lf 8633913990596238000266)) (node (lf 9076653869361651925142) (lf 9150634525732254580904) (lf 16241770610) (lf 9076653869361651925142))) (node (node (lf 10403045515) (lf 1876173) (lf 8121147495) (lf 10403045515)) (node (lf 120958896734348) (lf 133605092909203) (lf 1139548161054703836) (lf 120958896734348)) (node (lf 8781505959233624260750) (lf 16980353229) (lf 3424633) (lf 8781505959233624260750)) (node (lf 2039993) (lf 68727060930605) (lf 138550948364346) (lf 2039993))) (node (node (lf 12013723795) (lf 15638012103) (lf 16577781943) (lf 12013723795)) (node (lf 1876137) (lf 48934106488855) (lf 2056431) (lf 1876137)) (node (lf 100617462112403) (lf 8634112179769926238370) (lf 100066161770526) (lf 100617462112403)) (node (lf 9224227823600260169882) (lf 16175194343) (lf 133055269191766) (lf 9224227823600260169882))) (node (node (lf 14429642887) (lf 14832738507) (lf 2056315) (lf 14429642887)) (node (lf 12416524455) (lf 1777879) (lf 3178789) (lf 12416524455)) (node (lf 1499191) (lf 128108608413863) (lf 14362632278) (lf 1499191)) (node (lf 1564735) (lf 132507057660081) (lf 128658296356966) (lf 1564735)))) (node (node (node (lf 1335443) (lf 811075) (lf 136905641320629) (lf 1335443)) (node (lf 12550627467) (lf 16174948553) (lf 16846119099) (lf 12550627467)) (node (lf 12685025453) (lf 1810525) (lf 3359083) (lf 12685025453)) (node (lf 66524279136309) (lf 109412288176133265261609002) (lf 117659958689846) (lf 66524279136309))) (node (node (lf 13624369291) (lf 56630687899719) (lf 7986896983) (lf 13624369291)) (node (lf 104464276177038) (lf 8929206032956583854226) (lf 1139544861982818492) (lf 104464276177038)) (node (lf 132503030849709) (lf 6376087583) (lf 3391869) (lf 132503030849709)) (node (lf 94905178124558541550665754) (lf 139104127639725) (lf 1876163) (lf 94905178124558541550665754))) (node (node (lf 14161436819) (lf 14027399305) (lf 66528306077785) (lf 14161436819)) (node (lf 1026919682631073954) (lf 119311441748119) (lf 1958079) (lf 1026919682631073954)) (node (lf 133602945163411) (lf 827491) (lf 119857371365406) (lf 133602945163411)) (node (lf 12685107381) (lf 1958123) (lf 126458467762266) (lf 12685107381))) (node (node (lf 118209782145171) (lf 15906611405) (lf 8389615675) (lf 118209782145171)) (node (lf 15637815465) (lf 16711885001) (lf 3522871) (lf 15637815465)) (node (lf 93696104730989123407757334) (lf 9076870068535266394278) (lf 15436374118) (lf 93696104730989123407757334)) (node (lf 1564859) (lf 1085498367919390896) (lf 131957099724906) (lf 1564859)))) (node (node (node (lf 11208351879) (lf 1859779) (lf 139104933028021) (lf 11208351879)) (node (lf 102815008776331) (lf 1728595) (lf 68727329235005) (lf 102815008776331)) (node (lf 97318524510351) (lf 14832853197) (lf 3441009) (lf 97318524510351)) (node (lf 12416639145) (lf 9224444023324234498250) (lf 13087752250) (lf 12416639145))) (node (node (lf 96217938911371) (lf 118210990497927) (lf 16712130803) (lf 96217938911371)) (node (lf 1400995) (lf 14832836821) (lf 1007711) (lf 1400995)) (node (lf 16174686383) (lf 1802456) (lf 3383707) (lf 16174686383)) (node (lf 103916399648923) (lf 8855504637150434525356) (lf 16241942642) (lf 103916399648923))) (node (node (lf 47832447049751) (lf 15772262603) (lf 113643749955258445950943288) (lf 47832447049751)) (node (lf 127005875314855) (lf 1108004270018969750) (lf 8658034801) (lf 127005875314855)) (node (lf 12416622771) (lf 1908965) (lf 131951999451166) (lf 12416622771)) (node (lf 12685107381) (lf 1958063) (lf 136354072559706) (lf 12685107381))) (node (node (lf 118209782145159) (lf 16040730823) (lf 8255266907) (lf 118209782145159)) (node (lf 102816082665643) (lf 104576584825608357357895706) (lf 3342661) (lf 102816082665643)) (node (lf 135802102669491) (lf 1908841) (lf 16644333688) (lf 135802102669491)) (node (lf 12819325111) (lf 111830139851395719213367346) (lf 136355683172466) (lf 12819325111))))) (node (node (node (node (lf 1138823) (lf 12819226783) (lf 9224480056519836844210) (lf 1138823)) (node (lf 50031738740763) (lf 130855844004038) (lf 16980599003) (lf 50031738740763)) (node (lf 129204361715851) (lf 121510733373595) (lf 3473755) (lf 129204361715851)) (node (lf 135801968418967) (lf 66528037642281) (lf 14362722390) (lf 135801968418967))) (node (node (lf 900812294115631238) (lf 1745097) (lf 9298276040562678857908) (lf 900812294115631238)) (node (lf 14832607381) (lf 133605361361107) (lf 139105067180253) (lf 14832607381)) (node (lf 8781505959783715651750) (lf 139103053766861) (lf 3424627) (lf 8781505959783715651750)) (node (lf 16711622837) (lf 1941613) (lf 131953878499386) (lf 16711622837))) (node (node (lf 11745222791) (lf 8486466154191170060422) (lf 16577880279) (lf 11745222791)) (node (lf 1482915) (lf 1761367) (lf 778303) (lf 1482915)) (node (lf 32439284441139) (lf 63229100089443) (lf 15369109520) (lf 32439284441139)) (node (lf 9224227824150620029098) (lf 7584211047) (lf 126458199326806) (lf 9224227824150620029098))) (node (node (lf 12282224791) (lf 129207314768011) (lf 1121531563521802424) (lf 12282224791)) (node (lf 8486285992611741450374) (lf 14564384981) (lf 3514795) (lf 8486285992611741450374)) (node (lf 16443187381) (lf 108203214782563847118798886) (lf 12215148598) (lf 16443187381)) (node (lf 1548461) (lf 111225898279995991730552880) (lf 16242221170) (lf 1548461)))) (node (node (node (lf 1204363) (lf 12752224432) (lf 68727597867123) (lf 1204363)) (node (lf 14698143899) (lf 1712209) (lf 16846315707) (lf 14698143899)) (node (lf 11879686315) (lf 1126020867820241050) (lf 3359079) (lf 11879686315)) (node (lf 9076653869361651826838) (lf 9150666052578913616040) (lf 16912859260) (lf 9076653869361651826838))) (node (node (lf 11476787339) (lf 1876181) (lf 8121147479) (lf 11476787339)) (node (lf 1302559) (lf 133605361344659) (lf 1139548161054703804) (lf 1302559)) (node (lf 1450033) (lf 1810637) (lf 3449251) (lf 1450033)) (node (lf 1531963) (lf 139104396091627) (lf 14362894422) (lf 1531963))) (node (node (lf 14161207443) (lf 13490512009) (lf 16577650871) (lf 14161207443)) (node (lf 1482925) (lf 52232641470535) (lf 2056383) (lf 1482925)) (node (lf 133602945179827) (lf 8929260084949279064226) (lf 102265185058846) (lf 133602945179827)) (node (lf 1548349) (lf 1974511) (lf 136353804124246) (lf 1548349))) (node (node (lf 14429905047) (lf 15906480331) (lf 8389615731) (lf 14429905047)) (node (lf 15637749927) (lf 14564384969) (lf 3326245) (lf 15637749927)) (node (lf 31339772796967) (lf 131407143526567) (lf 14631067738) (lf 31339772796967)) (node (lf 4228341815) (lf 132506789224625) (lf 131956831289446) (lf 4228341815)))) (node (node (node (lf 1597587) (lf 1630403) (lf 139104664576213) (lf 1597587)) (node (lf 14698111115) (lf 1974481) (lf 9298289549712696230074) (lf 14698111115)) (node (lf 15906250925) (lf 68725718605909) (lf 3391851) (lf 15906250925)) (node (lf 66524279136297) (lf 109412288176133265261412394) (lf 119858981978166) (lf 66524279136297))) (node (node (lf 13624500363) (lf 14430052551) (lf 7986896951) (lf 13624500363)) (node (lf 855771350710796430) (lf 14564368595) (lf 1056863) (lf 855771350710796430)) (node (lf 11879702697) (lf 6376054815) (lf 3416479) (lf 11879702697)) (node (lf 94905178124557991190806554) (lf 139104396091597) (lf 15436636262) (lf 94905178124557991190806554))) (node (node (lf 1237015) (lf 15638143177) (lf 66528306077753) (lf 1237015)) (node (lf 1368103) (lf 1108004270019068102) (lf 137455464202430) (lf 1368103)) (node (lf 6863008549520194945170) (lf 860261) (lf 15369224222) (lf 6863008549520194945170)) (node (lf 12685107373) (lf 16040943791) (lf 128657491050586) (lf 12685107373))) (node (node (lf 100615985488007) (lf 14027415751) (lf 8255332459) (lf 100615985488007)) (node (lf 15637881001) (lf 1777865) (lf 3506491) (lf 15637881001)) (node (lf 93696104730988573316399126) (lf 8781695141208057757862) (lf 15704809578) (lf 93696104730988573316399126)) (node (lf 1564855) (lf 1085498367650955440) (lf 133056611369066) (lf 1564855)))) (node (node (node (lf 13355835527) (lf 11953940565911115726914) (lf 139104664330421) (lf 13355835527)) (node (lf 120407194820747) (lf 63228026216531) (lf 114852675792889672658419804) (lf 120407194820747)) (node (lf 97318524477583) (lf 16980353243) (lf 3457393) (lf 97318524477583)) (node (lf 1515703) (lf 9224444023324234498218) (lf 119859250413626) (lf 1515703))) (node (node (lf 10671480971) (lf 15503909063) (lf 16712130791) (lf 10671480971)) (node (lf 1466531) (lf 16443449557) (lf 1007679) (lf 1466531)) (node (lf 16174686381) (lf 1802448) (lf 3408255) (lf 16174686381)) (node (lf 138001394393267) (lf 9298226494919463764140) (lf 16644595832) (lf 138001394393267))) (node (node (lf 10671546515) (lf 129207314784459) (lf 113643749955258445950812216) (lf 10671546515)) (node (lf 100617059360903) (lf 1108003719927611542) (lf 3162371) (lf 100617059360903)) (node (lf 12685058227) (lf 1941733) (lf 133051511095326) (lf 12685058227)) (node (lf 139100906021045) (lf 1974385) (lf 138553095848026) (lf 139100906021045))) (node (node (lf 101165137297544) (lf 14027382927) (lf 8255266875) (lf 101165137297544)) (node (lf 102815948431499) (lf 104576584825607806998102042) (lf 3424599) (lf 102815948431499)) (node (lf 101717107859607) (lf 66528037642343) (lf 16912769148) (lf 101717107859607)) (node (lf 12819325103) (lf 111830139851395719213236274) (lf 138554706460786) (lf 12819325103))))) (node (node (node (node (lf 1204359) (lf 12685090993) (lf 9224480056519836713138) (lf 1204359)) (node (lf 10671579283) (lf 130855844003982) (lf 16980598971) (lf 10671579283)) (node (lf 6862972516324592599178) (lf 138003542139035) (lf 3490139) (lf 6862972516324592599178)) (node (lf 7010591510958326464662) (lf 136905372803303) (lf 14631157850) (lf 7010591510958326464662))) (node (node (lf 9597722763) (lf 1876169) (lf 2023543) (lf 9597722763)) (node (lf 120956615032972) (lf 133605361377491) (lf 139105067180221) (lf 120956615032972)) (node (lf 8781505959783715651726) (lf 16980353237) (lf 3375481) (lf 8781505959783715651726)) (node (lf 1515689) (lf 68727060930667) (lf 133053390143546) (lf 1515689))) (node (node (lf 11745353871) (lf 14027399367) (lf 16577880247) (lf 11745353871)) (node (lf 1417385) (lf 52232775721043) (lf 115457138689183988937637950) (lf 1417385)) (node (lf 63225878470707) (lf 106994141370980030466244642) (lf 10940039198) (lf 63225878470707)) (node (lf 9224227824150620029082) (lf 7449960551) (lf 128657222615126) (lf 9224227824150620029082))) (node (node (lf 14429708439) (lf 8634058123378647646346) (lf 1121531562716496056) (lf 14429708439)) (node (lf 8486322021408760414342) (lf 14564384969) (lf 3547567) (lf 8486322021408760414342)) (node (lf 12685058197) (lf 108203214782563847118569510) (lf 12483584058) (lf 12685058197)) (node (lf 16980091053) (lf 132507192074449) (lf 16644874360) (lf 16980091053)))) (node (node (node (lf 1335435) (lf 12752191664) (lf 68727597867093) (lf 1335435)) (node (lf 12550627475) (lf 1712333) (lf 16846250203) (lf 12550627475)) (node (lf 12684992683) (lf 1126020867820175514) (lf 3408231) (lf 12684992683)) (node (lf 9076653868811560468630) (lf 1925227) (lf 102266795671606) (lf 9076653868811560468630))) (node (node (lf 13624270987) (lf 1026937276964864194) (lf 8121147447) (lf 13624270987)) (node (lf 104464276209814) (lf 8043744303020015894674) (lf 1139548161054572732) (lf 104464276209814)) (node (lf 62125695672337) (lf 2072797) (lf 3473785) (lf 62125695672337)) (node (lf 33539064487963) (lf 132507057873101) (lf 14631329882) (lf 33539064487963))) (node (node (lf 12013756563) (lf 14564335817) (lf 9150697582724241866934) (lf 12013756563)) (node (lf 1876141) (lf 103367511432038939215151126) (lf 2023663) (lf 1876141)) (node (lf 102816619585683) (lf 8929278099347788546210) (lf 13087522846) (lf 102816619585683)) (node (lf 68723570860085) (lf 16175194287) (lf 138552827412566) (lf 68723570860085))) (node (node (lf 100615985488019) (lf 14832771277) (lf 8389615723) (lf 100615985488019)) (node (lf 12416589993) (lf 16711885013) (lf 3359031) (lf 12416589993)) (node (lf 93696104730989123407855654) (lf 135805190037671) (lf 1876003) (lf 93696104730989123407855654)) (node (lf 4228341791) (lf 1085498367919587536) (lf 133056342933606) (lf 4228341791)))) (node (node (node (lf 873787397950750854) (lf 1663171) (lf 139104664576181) (lf 873787397950750854)) (node (lf 102815008776339) (lf 1712273) (lf 2072701) (lf 102815008776339)) (node (lf 15906349229) (lf 68725718605901) (lf 3375473) (lf 15906349229)) (node (lf 12416639157) (lf 138004481728715) (lf 15369420854) (lf 12416639157))) (node (node (lf 918828891648401546) (lf 13490512007) (lf 7986798679) (lf 918828891648401546)) (node (lf 811043) (lf 14832804051) (lf 1056831) (lf 811043)) (node (lf 132503030849705) (lf 14832836817) (lf 3441021) (lf 132503030849705)) (node (lf 105016045559987) (lf 139104396091565) (lf 15705071722) (lf 105016045559987))) (node (node (lf 30238650327059) (lf 1663051) (lf 66528305946681) (lf 30238650327059)) (node (lf 56628540153895) (lf 972895731106496662) (lf 8658067577) (lf 56628540153895)) (node (lf 8929043885775664726162) (lf 893029) (lf 126454441230366) (lf 8929043885775664726162)) (node (lf 1548475) (lf 1958119) (lf 131956025983066) (lf 1548475))) (node (node (lf 118208171532423) (lf 16040730827) (lf 8255332443) (lf 118208171532423)) (node (lf 1400875) (lf 2040025) (lf 3522875) (lf 1400875)) (node (lf 101717107957927) (lf 9076870068535266164902) (lf 16107462768) (lf 101717107957927)) (node (lf 1564847) (lf 1990771) (lf 136355548954736) (lf 1564847)))) (node (node (node (lf 11208417415) (lf 1679555) (lf 9298276040563618513076) (lf 11208417415)) (node (lf 120409073868939) (lf 120410953392339) (lf 114852675792889672658419772) (lf 120409073868939)) (node (lf 131403519221927) (lf 1810651) (lf 3539313) (lf 131403519221927)) (node (lf 16711622839) (lf 8781713157805590528170) (lf 15369453626) (lf 16711622839))) (node (node (lf 11745222795) (lf 14430036103) (lf 16712130775) (lf 11745222795)) (node (lf 1859747) (lf 14564368533) (lf 974943) (lf 1859747)) (node (lf 16174686377) (lf 1769680) (lf 3441023) (lf 16174686377)) (node (lf 103916399583387) (lf 9298240007367613317292) (lf 16913031292) (lf 103916399583387))) (node (node (lf 12282159251) (lf 15772377291) (lf 113643749955258445145505848) (lf 12282159251)) (node (lf 127005875364007) (lf 1777753) (lf 3187075) (lf 127005875364007)) (node (lf 16443154611) (lf 2007269) (lf 136350046027806) (lf 16443154611)) (node (lf 12685107373) (lf 111225898279995991999184976) (lf 15436914790) (lf 12685107373))) (node (node (lf 118759605059720) (lf 16040730767) (lf 8255135803) (lf 118759605059720)) (node (lf 129205167038635) (lf 138003542139091) (lf 3490135) (lf 129205167038635)) (node (lf 135802102669479) (lf 66527500755017) (lf 12215238710) (lf 135802102669479)) (node (lf 12819325087) (lf 135806129692883) (lf 138555109113976) (lf 12819325087))))) (node (node (node (node (lf 1335431) (lf 104466222612656) (lf 9076897096180008894642) (lf 1335431)) (node (lf 10671579275) (lf 130855843971214) (lf 16846315755) (lf 10671579275)) (node (lf 8633859947400709554314) (lf 1126020867820241098) (lf 3539291) (lf 8633859947400709554314)) (node (lf 9076653869361651925158) (lf 8855486620552901755048) (lf 1876142) (lf 9076653869361651925158))) (node (node (lf 10403029131) (lf 1745101) (lf 8121147507) (lf 10403029131)) (node (lf 120958896783508) (lf 120410953375891) (lf 139104664395965) (lf 120958896783508)) (node (lf 8781505959783715618958) (lf 1810645) (lf 3408249) (lf 8781505959783715618958)) (node (lf 16711622825) (lf 68727060930637) (lf 136351925076026) (lf 16711622825))) (node (node (lf 10403111059) (lf 14564270279) (lf 16577781975) (lf 10403111059)) (node (lf 1482921) (lf 52232775721031) (lf 2056439) (lf 1482921)) (node (lf 102816619602099) (lf 133606435250403) (lf 11678236702) (lf 102816619602099)) (node (lf 9224227824150619963546) (lf 16175194347) (lf 131955757547606) (lf 9224227824150619963546))) (node (node (lf 12282159239) (lf 14027432139) (lf 1121530463204868280) (lf 12282159239)) (node (lf 11879653543) (lf 16711885015) (lf 3383707) (lf 11879653543)) (node (lf 16443220149) (lf 108203214782563297027211302) (lf 1597603) (lf 16443220149)) (node (lf 2072765) (lf 132507057856689) (lf 16913309820) (lf 2072765)))) (node (node (node (lf 1597579) (lf 12617973936) (lf 68727597867061) (lf 1597579)) (node (lf 14698111123) (lf 1712329) (lf 16846250171) (lf 14698111123)) (node (lf 15906218155) (lf 1126020317460381850) (lf 3424615) (lf 15906218155)) (node (lf 1515577) (lf 109412288176133265261609034) (lf 13087719478) (lf 1515577))) (node (node (lf 11476885643) (lf 1630279) (lf 7986896999) (lf 11476885643)) (node (lf 104464276209806) (lf 8929188018558074372242) (lf 1139548160517701820) (lf 104464276209806)) (node (lf 11879702701) (lf 6376087639) (lf 3375485) (lf 11879702701)) (node (lf 94905178124558541550665770) (lf 132507057873069) (lf 1876035) (lf 94905178124558541550665770))) (node (node (lf 14161240211) (lf 15638077641) (lf 2039929) (lf 14161240211)) (node (lf 1876149) (lf 103367511432038389123694614) (lf 2023615) (lf 1876149)) (node (lf 133603213631667) (lf 1876069) (lf 117658348077086) (lf 133603213631667)) (node (lf 68723570860077) (lf 16040943847) (lf 15369715802) (lf 68723570860077))) (node (node (lf 118208171532435) (lf 15906513101) (lf 8389615707) (lf 118208171532435)) (node (lf 11879653513) (lf 1777877) (lf 3506487) (lf 11879653513)) (node (lf 93696104730989123407855638) (lf 9076870068535266394310) (lf 1876131) (lf 93696104730989123407855638)) (node (lf 4228309023) (lf 1085498367919587504) (lf 136354877866086) (lf 4228309023)))) (node (node (node (lf 10134610055) (lf 1728707) (lf 139104933028053) (lf 10134610055)) (node (lf 120407194820755) (lf 16174948557) (lf 68727329366077) (lf 120407194820755)) (node (lf 97318524510375) (lf 14832853205) (lf 3408241) (lf 97318524510375)) (node (lf 12416639157) (lf 129207851638955) (lf 133053121708086) (lf 12416639157))) (node (node (lf 10671497359) (lf 127008023060679) (lf 7986667575) (lf 10671497359)) (node (lf 1368227) (lf 16443416787) (lf 1007727) (lf 1368227)) (node (lf 11879702673) (lf 14765719760) (lf 3359103) (lf 11879702673)) (node (lf 103916399648939) (lf 132507057627309) (lf 16107724912) (lf 103916399648939))) (node (node (lf 30238650327047) (lf 14698520779) (lf 113643749955258445950943320) (lf 30238650327047)) (node (lf 100617059377319) (lf 1108004270019068054) (lf 8658067569) (lf 100617059377319)) (node (lf 8929061900174174208146) (lf 1876195) (lf 128653464518686) (lf 8929061900174174208146)) (node (lf 16980091067) (lf 16040911023) (lf 133055537627226) (lf 16980091067))) (node (node (lf 118209782210711) (lf 14027415695) (lf 8255332411) (lf 118209782210711)) (node (lf 58827831861259) (lf 104576584825608357357961242) (lf 3547567) (lf 58827831861259)) (node (lf 101717107957911) (lf 9076870067985174806694) (lf 16241680498) (lf 101717107957911)) (node (lf 1564831) (lf 111830139851395719213367378) (lf 138554572243056) (lf 1564831)))) (node (node (node (lf 13355901063) (lf 1745091) (lf 9150688575524852891828) (lf 13355901063)) (node (lf 8043618172539877081226) (lf 133605092925651) (lf 114852675792889672658288700) (lf 8043618172539877081226)) (node (lf 131403384971431) (lf 139103053766869) (lf 3359091) (lf 131403384971431)) (node (lf 12416639145) (lf 9224444023324234301610) (lf 126456320278586) (lf 12416639145))) (node (node (lf 96217938911367) (lf 15503777927) (lf 16712130743) (lf 96217938911367)) (node (lf 10773348927599370633250) (lf 16443482325) (lf 909407) (lf 10773348927599370633250)) (node (lf 8855234388183685070992) (lf 14765719760) (lf 3473791) (lf 8855234388183685070992)) (node (lf 138001260109979) (lf 1957999) (lf 119861129461846) (lf 138001260109979))) (node (node (lf 14429642899) (lf 14698504331) (lf 1121531563521933528) (lf 14429642899)) (node (lf 127005338427527) (lf 66526426882121) (lf 3350935) (lf 127005338427527)) (node (lf 12685090997) (lf 1892455) (lf 138549069316126) (lf 12685090997)) (node (lf 1548469) (lf 111225898279995991999184944) (lf 15705350250) (lf 1548469))) (node (node (lf 118759605043336) (lf 13624729743) (lf 16980599027) (lf 118759605043336)) (node (lf 102816082649227) (lf 121510733439131) (lf 3391835) (lf 102816082649227)) (node (lf 105015642841239) (lf 66527500754985) (lf 12483674170) (lf 105015642841239)) (node (lf 12819292335) (lf 135805995344051) (lf 12819292335) (lf 12819292335))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd822ffc24d0459 0x14e428546018852 0x181629585288c07 0x1466294852b0a31) (w 0x115a175c2eb0459 0x1312294c37b0852 0x1492273c4e70a6e 0x14e429b46078a72)) (q (w 0xd8430185248c13 0x10a41e1837b0a52 0x182630485248c17 0xc1a276c60709d9) (w 0x3ac1c5460784ba 0x183e29c85148c1b 0x13141f185378a6e 0x184e08081288c23))) (q (q (w 0x166a30ac0610161 0x170a30bc47908f6 0x17aa215c4290856 0x172a2f5c3c1078a) (w 0x10ae21585ef086a 0xe2230cc0770165 0x108a1b4c24906d2 0x93416c461b82c6)) (q (w 0x183c285461d848a 0xeae1d583ec8a17 0x34230fc29307d9 0xa4c19e46218342) (w 0x189603280b08c47 0x52313c045015d 0x119a314c5ab0ad2 0xd742f281a905ea)))) (q (q (q (w 0x4f4106462b86b2 0x154619785508c5b 0x13ca317c1eb0a95 0x52279c50509c6) (w 0x1732282c5ad0ad6 0x522b5c5db065e 0x522d6c57b0b7a 0x13e22ccc5990aca)) (q (w 0x86e275821b09be 0xc9427cc28f0459 0x16f619c833d0652 0x13e2318c23b0505) (w 0x14f426244f98632 0xca4146833a8a7b 0x16f417982ef045a 0xca4192822c8c67))) (q (q (w 0x18860d286208c6b 0xb4a171c2e305d5 0x1612175c2a50886 0x80c3134637808a) (w 0x17042d586328c4f 0xa341164639865e 0x157c19985cc8c77 0x170419785ce8c7b)) (q (w 0x19062b780148c7f 0x26c00a4643845a 0x85c1834645812e 0x112c0c44647842a) (w 0x138e27184ee8c93 0x13be1ad835d0951 0x5227dc52b09f5 0x1ea2b1c58f0ac6))))) (q (q (q (q (w 0x82a03dc19b00c6 0x192e0f2858f825e 0x14c2191c3230459 0xec057464d8a66) (w 0x194609780d08c9f 0x194e2f3857b0b16 0x1674310812f0afd 0x11ac24f45658aca)) (q (w 0x194c099858a8c43 0x17042b480d08b17 0x179c2bd80d08ad3 0x2fc26f84ea8af7) (w 0x13ae22284d289bf 0x2ba329c25f0619 0x16c05646558072 0x2560fe80950caf))) (q (q (w 0x100a328c1330ca1 0xb5a32cc35706ba 0x2ec0c6465b854e 0x404091465d816e) (w 0x84c10b82da8cbf 0x198e09c82068cc3 0x13fa332c48309a5 0x3c406844ff8a66)) (q (w 0x444231846502ce 0x79409d820a8ccf 0x2dc05d81868cd3 0x10fc31586670cd7) (w 0x824106844f05ea 0x160a333c19b03e6 0x90a336c5470666 0xccc2e0466f8426)))) (q (q (q (w 0x56c0c346718aa6 0x19ac328811d0ce7 0x11f42e9411d83e6 0x15fa2d0c6170b42) (w 0x19422bfc54703da 0x7cc33580dd0ce6 0x1ec05080ac8c2f 0x66c0f9820900c6)) (q (w 0x2862a8854e80f7 0x28419983310b7d 0x153e12f83068143 0x154606e83d706e9) (w 0x19462a683330b55 0x19ae109821906ed 0x4c41f8810f0245 0xcc42ec46738526))) (q (q (w 0xdec1b245d98aba 0x157419985ca86cb 0x15842c080148b97 0x198432e80148ac3) (w 0xd0c2ab465d8896 0xd7420046758ab6 0x2dc071467786ae 0xfbc127838881c7)) (q (w 0xf0c2f8467987e2 0x4cc09343c5878a 0x70a2f8c1f301ae 0x19ee0f981d1028e) (w 0x19f61ac835d08c1 0x19fe126825307e5 0x1442270c4e10a35 0x1a06292851b8a72)))))) (q (q (q (q (q (w 0x148a341c23f050d 0x183c28845238a56 0xe461c883df0a23 0x145428fc5390a3d) (w 0x183e292845c8a73 0x149a1ddc35b0775 0x102c2ae46858c9a 0x1a1e29985208abb)) (q (w 0x143629085330a19 0x1722290c55d0abd 0x165a2aec591088a 0x15762ae844b0886) (w 0x626e84db0001 0x145a122c2450cdd 0x7c14344db8c9a 0x145e20583fa89bb))) (q (q (w 0x91614482450509 0x42c084459184be 0x1a26148822c8b2f 0xd2a272c4e509e9) (w 0x2c227ac0bd06ae 0x974144468b8082 0x1114224834a8d1b 0xc7e18f83228d1f)) (q (w 0x492191c2bb083d 0x14cc289469181ce 0x1a4e0cc82068a27 0xee2148c291050d) (w 0xafc25743e987d2 0x85410b830e8d2b 0x15ac04b85ac8d2f 0x13e618b84f88ad7)))) (q (q (q (w 0xcda34cc339067a 0x1142b0469b8526 0x10430a469d8082 0x108c2014615899e) (w 0x8cc170822c8d3f 0xb62350c2db05ae 0xf82351c2e50466 0x14ac28746a5874a)) (q (w 0x14ae1ea86308a1f 0x8b2318c2330459 0xae411646a78632 0x9b430e82d70d53) (w 0x1141ec82848d57 0xfc407883888d5b 0x80c09446af87da 0x1ace178822c8d63))) (q (q (w 0x191426480410511 0xb6235ac309060e 0xad411646b785c6 0x11940b184208d73) (w 0x3cc1c346bb88be 0x191235ec45f08c6 0xc7418486b5003e 0x18ee147863a8c8b)) (q (w 0x18ec35ac31d0675 0xc3a322c6450ade 0x1a7414446bf8116 0x4c10986bf0992) (w 0x22c184469d801e 0x191634e8645062e 0x7dc322808b0159 0xf6402282888c8b))))) (q (q (q (q (w 0xf2c14982828d3b 0x1b0624783988d7f 0x4c109869d0ac1 0x18a2361c009001e) (w 0x38a362c505065e 0x6340c486c781d2 0x1b0e10a86c28d93 0x1b2e106815f0415)) (q (w 0x134406380cb027e 0xf5c1e98348827f 0x1b3e174833c8d9b 0x134403280b104fa) (w 0x117c1ae86ba8da3 0x1b560a7818c8da7 0x1b5e19e826d0671 0x1b6636883d90b05))) (q (q (w 0x1b6419783d90b09 0x2bc02380b08db3 0x195e04b86568db7 0x2fa36ec6d909a2) (w 0xaec254421b8436 0x15bc178869e8dbf 0x5432180bb017a 0xacc157831b0632)) (q (w 0x191419d833d042e 0x9f401d8041027e 0xf641e580370502 0x1b6436884cd0992) (w 0x22c05740378dba 0xde26886d9006e 0x4fe2c1832f0b09 0x100213ec3570691)))) (q (q (q (w 0xc6c2564281857e 0x5260a4818885e3 0x102c262860908b5 0x13fc29d4349884e) (w 0x110c223834a8adf 0x182609e83ee8697 0x11b41e083a5071d 0xbcc177822c8c8b)) (q (w 0xbb617686b28d3f 0x134a14bc2970d11 0x1ace245868983f2 0xb6a368c47f0951) (w 0x1a4409446d98476 0x138c27e469187b2 0x13f60f3820889c7 0x82236ec53b0989))) (q (q (w 0x14cc29d46e183aa 0x126c298c4c50a62 0x14ee297849c8a67 0x134a371c1ef0af9) (w 0x142c1b046e583e2 0x13942a0450b87ba 0x1ba626281b30dcf 0x1bae294851907b9)) (q (w 0x1504278c4f709e1 0xf7227bc4c502de 0x7c16b46ed8516 0x7cc26946ef85a6) (w 0xa1400d82828de3 0x1bd616e83388de7 0x82237bc2930de5 0xbbc19e46f9831e))))))) (q (q (q (q (q (q (w 0x1bf611d82d28df7 0x90a37fc2dd05a5 0x1af2121c2830de6 0xb9c19b470185ce) (w 0x62400e80e28e07 0x14dc2624705830e 0x18061bd86008a6f 0x126a383c199030d)) (q (w 0xdda384c3dd09b6 0x18341bb470b847e 0x6740c5460d86de 0x1b560fc86d48e1b) (w 0x96e12d8319060d 0x108a387c0eb070d 0x1c46200840902ba 0x5ba373c6e70989))) (q (q (w 0xaec19c471380b2 0x1b4619286d08e2b 0x6c2190c3210c0d 0x1b8c2a341b18dce) (w 0x13142b782f68dc7 0xc9c17783388adf 0x13d610c84f48dcf 0x55a13ec0bd04f9)) (q (w 0x85c15641578176 0x107e1ae841e855b 0xd32210c35d0841 0x2ec0aa434d817a) (w 0xac610b82b082ab 0x422082c0b90209 0x2e408341098172 0xabe10b82ae820f)))) (q (q (q (w 0xda2072c0b701c9 0xd7420e436986b2 0x54e05d8152883b 0x108a30dc35d0c35) (w 0x854132442386ba 0xee61ad83b884cb 0xe2a1c3c359070d 0xd6c1de438b86b2)) (q (w 0xe261ac8388877b 0x154238bc1f70161 0xd7419145518892 0x165e05c85968647) (w 0x1b32347c0bd0d1d 0x2f41a546cd817a 0x1b6622386d88697 0x14a236ac4450da9))) (q (q (w 0x2d41a2452989b2 0xd161ad83e8816b 0x1aca178c48305e1 0x136430543e9888a) (w 0x15ae2b5863c8c17 0x185a339c3cb0ce5 0x133408e4617840a 0x1aae33086aa823b)) (q (w 0x142a350c6610d41 0x13a405f450b8786 0x13a62a084c4817f 0x52262c53f0989) (w 0x30c00a40b7816e 0x2f605e80148187 0x5205cc0b90029 0x30400a40bb8176))))) (q (q (q (q (w 0x14fe2a280148183 0x522a0c5710029 0x15d400a45458aee 0x15d62bc80148ae3) (w 0x34200ac5730029 0x340684007800e 0x4600880d0801b 0x2d2068c56701a1)) (q (w 0x190205ac3510422 0x86413e42118b62 0xd361ab834c84fb 0x1a3a1a8c0eb06d1) (w 0xd5c36643698432 0xd2e10c834a8acf 0x34205ec2190179 0x9bc1a240d18b62))) (q (q (w 0x15ce1e586f6868b 0x14fa2bbc48d0c0d 0x16cc2a0453f8a9a 0x15162dc85448a83) (w 0x15d22a6c5b70ae1 0x16d400a45718b76 0x15d62248616802b 0x117a08ec2050239)) (q (w 0xe241f943e587ca 0x15e61dd8113018a 0x1c05d45b38d5e 0x134414245b5801a) (w 0xdf41bf821a89a3 0xdfe017810686fb 0x1b222dcc6c70319 0xf82303c0050096)))) (q (q (q (w 0xf2c26943e18a6e 0x190612b82428c2f 0x12b2347c3270459 0x13c40b746b383ce) (w 0x1bde1d986ae8d9b 0x1022140c2b50501 0x99238cc403056e 0xa1c141802d805a)) (q (w 0xfcc08983ba8e37 0xa4c19d471d87da 0x12b408a83b88e3f 0x292368c6d10e43) (w 0x9604380af004a 0x8b2052c1e30415 0x1b9e2c085870dce 0x134a391c0510559))) (q (q (w 0x136c24e472587aa 0x44003856089b7 0x75c2574561801a 0xf861d283e08e4f) (w 0x82a394c24105b5 0x1bf2395c12b0396 0x10f4380472d888e 0x1cbe08783bc8e03)) (q (w 0x2da398c3990742 0x112426947338032 0x1a0432247358792 0x1a0620583430a52) (w 0x86a39bc1f30e69 0xf8a10dc3a9074e 0x63c229820d0256 0x115c28a852508ba)))))) (q (q (q (q (q (w 0x74c10543a78a4a 0x14dc1ee44538276 0x14561e884d288bb 0x1cc229bc7210951) (w 0x144303472184ba 0x1cc60b3841e8c0f 0x1ce604081410389 0x12ba39dc19b0411)) (q (w 0x1582398c4a90e62 0xae436f45618b0e 0xe9424d46df8e62 0xb4c02582b08e7b) (w 0x1054201473f85b2 0xeae1e383aa882b 0x1cf2394c0790e51 0x9241b8473d8816))) (q (q (w 0x90416c474186ee 0x94c1d54241888e 0x2440e343ab849a 0xc3402782ae8e87) (w 0x1d1e02681888e8b 0xef23a4c2530e39 0x3f61d086c101fa 0x28e10480a300fd)) (q (w 0x88c22382370e7d 0x7e40a78186846f 0x9c439746c1888a 0xb62397c3990742) (w 0x5640ab474b80ea 0x3843a6c18d0316 0xf3c269474f80e6 0xe623a9c43b0ea3)))) (q (q (q (w 0x1e41204755875a 0xf1e1e384d28483 0x17fa3abc1a90419 0xc1a2ffc2b904da) (w 0x23c18547458e8a 0x71c0268154811f 0x59c21047598386 0x88c11386e68eb7)) (q (w 0x99c13487028ebb 0xe1c063842084cf 0x1a2624786888ebf 0x12aa136c26d0459) (w 0x1c8c2014761876a 0x74c10344018802 0x89c3a2472383e2 0x1d123b1c7210e5e))) (q (q (w 0xdba3b2c5770566 0x90a3b3c3d50476 0x15da121c283048e 0x95c3a247698566) (w 0x1db608781048ed7 0x105e11184170d79 0x15da3b7c3b10955 0x7123b8c2bf056e)) (q (w 0x9743b147738092 0x88c119873e8ec7 0xe8401582848e7f 0x1da23bac3d104c2) (w 0x9643aa47698572 0x102c310475587a2 0x1dde0ce82088c43 0xb5a354c2690d51))))) (q (q (q (q (w 0xfb23bcc2a900e2 0xb4143477b84d6 0x1c6a016c23b0a56 0x9ac2bc42878466) (w 0x1df608a820a8af3 0x1aba3bdc77b0e39 0x9a435c45798af2 0x23e14c808e8eff)) (q (w 0x111c16c804b0df9 0x94c30646fd8476 0xecc398478186de 0x89c1dc43b3844e) (w 0x1d7431d833a8f07 0x2b23c2c5810b0e 0xcf23c3c20100da 0x161c3ae863b0d3e))) (q (q (w 0x16063c2832b0b02 0xb4a2c3c48d0ec5 0x91c38d47638466 0x91c1d5871a8f0b) (w 0xc6c19d42478442 0x91e1e582468757 0x1c7a3c4c28d05d9 0xaec210471f8636)) (q (w 0x121c269478b88c2 0x1104269478d87a2 0x86a3c7c487079e 0x11923c8c40f081a) (w 0x12c05b4793887e 0x8f416c404b803a 0x1e5e07f81c68f2b 0xc3a3ccc2e905b1)))) (q (q (q (w 0x9fe15382db04fe 0x86a16dc3a50721 0x1a921c0c3810706 0xcac34743838782) (w 0x4400685628723 0xab22b1c0070b2a 0x39409442b38566 0x9743b2468f8d22)) (q (w 0xae615c86a68d4b 0x1a9e09385970251 0x1d96186804f060d 0x158a3cdc089015d) (w 0xa5419d45638b2a 0x1e7e0d2820c8f3b 0x77c3d0c1a10411 0x1e960ef82088f47))) (q (q (w 0x1e9e0e3804d0385 0x1ea60d081a50ac5 0xff61fe82b7083d 0x1eae241831f0615) (w 0xc223d6c4890811 0xa0c14485ff0052 0x1d7c35e45ff84be 0x14e41ee475f8d76)) (q (w 0x143628683f68a73 0x4c606281310cf1 0x9b23d7c0490175 0x9b6187830d056a) (w 0x1a3c07280c50211 0xc3e347802f0d4e 0x4a23d8c0dd0315 0x1a723d9c0b9016e)))))))) (q (q (q (q (q (q (q (w 0x19223dac213042a 0xf5434145b98b72 0xe843b683988d07 0x1ede11d83768edb) (w 0x6221b3c22f06cd 0x38c06380e902ae 0x120426947b98e9a 0xfde1a183f68f77)) (q (w 0x134a3dec14507f5 0x1d7a3dfc3d1091e 0x80430c47c18466 0x1f0e33e85e48c33) (w 0x1eea1fdc68707f5 0x5140b6468787a2 0xd643b385dc8f8b 0x92416c47c786ae))) (q (q (w 0x1a1422c47c984a6 0x129e253875a8d0b 0x1d6e039806d0c51 0xa423e5c2010166) (w 0x141211ac3cb046a 0x99202dc05b00c2 0x1043414291872a 0x1cc03686c4872b)) (q (w 0x1e2419d46c58142 0x12f41fb47898672 0x92433743f78972 0x2c4043805a8493) (w 0x4fc1018637015e 0x134a02dc32f0142 0xe8209fc43f0402 0xb32197c39b04d6)))) (q (q (q (w 0x1c9a166c059086e 0x1c2a24637890a 0x1a337c5e3001a 0x16d2393c133025e) (w 0x4223e6c133025e 0x154a3e7c123021a 0x1f46008859d012a 0x167400680070b31)) (q (w 0x7bc3e881d50fa7 0x6940cd856303d6 0x1f460f4820b0342 0x186030803f0161) (w 0x292317c62f0a91 0x2dc09140a583d2 0x34400680070172 0x29605287d08fab))) (q (q (w 0x49409180290e65 0x7bc0f6858c8e67 0x1f4600887d28b1b 0x7ac3d4812f0af9) (w 0x2ec0e047a98336 0x18405781190072 0x7a4044809501a2 0x4429f47d7825e)) (q (w 0x1f5c2a98727001a 0x66c097856303de 0x159410281a50342 0x5523ebc0a50f52) (w 0x2240e381c10916 0x42c04a81e90dc6 0x15943eb86e30ac2 0x66c05282050f52))))) (q (q (q (q (w 0x18ba044c1a50342 0x1e9c39940958b1a 0x55600887d4814b 0xac2052c0a5038d) (w 0x163617f8565856a 0x154c003800d0a7d 0x632317c5530022 0x186a371c0db00ce)) (q (w 0x48a399c4030e32 0x9bc1dd47a9879a 0x70a137c3ef07e6 0x3a409147d582be) (w 0x1a5420f40e981da 0x136026818c8d2b 0xed4098c3cd0261 0x5660ac87d48faf))) (q (q (w 0xe2220ec6950839 0x7ac2b146958f92 0x7ac2ce47c98fa6 0x6322b1c0110ac6) (w 0x8b23e9c44b01b6 0x7a437042a18542 0x9c41dc47d58112 0x184e1e986128fb3)) (q (w 0x12b23edc1a70419 0x1f7625587d98fb2 0x82a3efc3110de9 0x37c09347e183ae) (w 0x5c00e81268fc7 0x1f9e21484e68fcb 0xe7c1ce848709e9 0xe7e0ee81c2873b)))) (q (q (q (w 0x118423182530e1d 0x88c38784648fd3 0x10863f484210576 0xf7a232c0930619) (w 0x75c10343df86f6 0xf241f7470f83e2 0xa5c19b4385870a 0x10bc2868360852f)) (q (w 0x135c1d2845c8a1b 0x1fae23884c488bb 0xe2a3f6c25d0509 0x6743c947ef849e) (w 0x4cc0cc820c8f27 0x1b402687868fe3 0x1fce32e8628809b 0x48a3fac25f0611))) (q (q (w 0x1240ab402b8056 0x1eea024c18b030e 0x94401147bb87a6 0x4bc0ef862e84a3) (w 0x7a4104820d0266 0xac09347f78112 0x1240dd81868057 0x49a3fcc4cb098e)) (q (w 0x8223fdc0f101d6 0x92c01147fd8352 0x1f616c807d0042 0x14a41e187e70a49) (w 0xcec170863a8497 0x106e20d822c8fcf 0xda21a6c2190699 0x8642b3436986ae)))))) (q (q (q (q (q (w 0xd2e1ab834a8acf 0xd1202dc2c300b5 0x85c02543458226 0x129e15f84a68097) (w 0x1d9a027c04f0b19 0x7f43cd458d888e 0x1d6e03b875a8ecf 0x184a354c2150d51)) (q (w 0x85c3bf461383f6 0x96e246825a8eff 0x1ca2372c4850dc9 0x112c3bc47298892) (w 0xe0e26b83828ef3 0x18822dac0110b69 0xccc166462189aa 0x1861018060859b))) (q (q (w 0x1b8a3cdc0cd0fad 0xf543db46e383fe 0x1f4e03c87d28f6f 0xc822b1c5630f91) (w 0x9341234321891a 0x93630c87ca848f 0x1c8230cc6770e21 0x11cc39e4711891a)) (q (w 0x105e11584168e43 0x1a3a39ec0050e9d 0x112c2dc468f87b2 0x3f624780fc8b73) (w 0x1fa2136c69704d9 0x136412546978cfa 0xd2626a83488497 0x1902384c4d70e11)))) (q (q (q (w 0xd5410d46418442 0xe061a983808437 0x1e422c3c3d10b0d 0x3c2ff435586aa) (w 0xd4e1a9837c8bff 0x1b421bec3c108b9 0xf64187445d88fe 0xe9e26c83a6861f)) (q (w 0x16d2229c1f108a5 0x7d433145b581a2 0x1b4622387b68cc7 0x1c423a7c1ff0fa5) (w 0x1364390471187a2 0xb61ea802c8e43 0x4c239ec4490e79 0x11ac1a44131819a))) (q (q (w 0x2960fd80a48693 0xee21bec46d06f9 0xffc27a4791821e 0xc0c132436d86da) (w 0x16743e842658062 0x1c64211840287ff 0x7a4044820c8807 0x158c04487a48847)) (q (w 0x7a4211812f0266 0x7ae0d581eb0afa 0x4221b1c34306c5 0x15f6091802b021e) (w 0x55438cc195040d 0x1f2612482828f6f 0x1f2e0cc819502a9 0x38a1ddc2210775))))) (q (q (q (q (w 0xfba071c157000a 0x19e20abc35906b6 0x1f461e680dd01ae 0x1e1a1ddc3bb0711) (w 0x37434b47d3810a 0x1d041c54697887e 0x1d1c3c3438b86e2 0x21c057474180da)) (q (w 0x1f5e24484d28e8f 0xe6c1cc80330209 0x1584077807a820b 0x7a43d282090222) (w 0x6ac2bf81eb0846 0x1cc3d9407b8112 0xf643da80b100da 0x1ec0f581e9008a))) (q (q (w 0x7ac031871680db 0xe603d806d0072 0x18e1ec804309b9 0xe40f687f700f5) (w 0x1b622487b08073 0xef203dc1e10411 0x1eca044c39b065e 0x1c9c00681eb8022)) (q (w 0x7b6097813301a2 0x1c9c00680110a81 0x15c2197c133025e 0x1794003800d0022) (w 0x4bc0ca819d0847 0x98412240ed81da 0x1d6c33044dd8006 0x17322bfc0090c52)))) (q (q (q (w 0x10522e6c5c90816 0x1f542a5441588fe 0x10fc38647278072 0x19ec1bf81c48e1b) (w 0x8221bfc1d10196 0x1fa60e887b1832a 0x1922349c13d0d25 0x11140c347f780d6)) (q (w 0x112c34447ff829e 0x200e24581c29003 0x9f2399c14f0e65 0x1d82402c40301b2) (w 0xe6a1dac3b5083a 0x102c2f3476187a2 0x19ba403c5e50bc6 0x442b885ad0816))) (q (q (w 0x20264038007001a 0x2f2076c0ed0f95 0xd5c003800d0022 0x202e0a385b48f97) (w 0x81a391c12f0e45 0x20360e8867b022e 0x81a407c5210ab5 0xa0a408c1a70266)) (q (w 0x1162121c2430426 0xf64269481386f6 0x85410e80fc902b 0xa9437748178432) (w 0x1f5404a48198886 0x111421f880e812b 0x71c0ee880a901f 0x51c0e041dd8392))))))) (q (q (q (q (q (q (w 0x53c401481b83b2 0x207624284aa9007 0x207240fc48f0735 0x1f6440e4821883a) (w 0x1e0c20f47d9890a 0x1e0e3ec84851042 0x62e00c80170315 0x206a3ecc0db0251)) (q (w 0x11c0c4481b8122 0x5340e181c1098e 0x1e0c08988209047 0x224089839a8f07) (w 0xeee1dd826e8227 0x1882324c0710c91 0x14c626a846b0a62 0x14c23c5c78b0f25))) (q (q (w 0x110c2694531884e 0xce407780a28f27 0x5140b740a3841a 0x5be24384ea81df) (w 0x4400680070029 0x1c05c48258bbe 0x1f2c20148278022 0x83a414c19d0332)) (q (w 0xf9c230482b827a 0x82426584cf0956 0x12140e143e7841e 0x10642b0446183e2) (w 0x4ec415866307ce 0x7cc0c3420f841e 0x6a40f3820e87cf 0xcfe31a833e841f)))) (q (q (q (w 0x2072230c1d708c1 0x55c0aa44ab83ae 0x34c07a81229057 0x2435c86ee905b) (w 0x58c19183388d73 0x58e23f820f0962 0x2a405380270069 0xd61a2833a804f)) (q (w 0x82a053c0390f89 0x12042658163006a 0x2a625283ee806b 0x15020b1c4c9040a) (w 0x17740068011000e 0x4ec0d08560840b 0x128c30483ef0272 0xd62648163006a))) (q (q (w 0x132c26480a9040d 0x443374035806a 0xd409c85808153 0xe426b87ea806b) (w 0x7cc222870682c7 0xfbe0f98718841f 0xf9a0d8c0390361 0x1a405c43e7833a)) (q (w 0xa6c3de405f80be 0xd741ac845e80d3 0x1a7a251c4c708bf 0xba42e0832b0b56) (w 0x85c10f8618894b 0x3ec401421f8432 0xdc26940fb83a6 0xf443f6456183ee))))) (q (q (q (q (w 0x19be0fb80ae8c13 0x137a377c0df0e15 0xf820c8c1930322 0x12a1f0c46d0782) (w 0x974050404b84be 0x78c0d2856889bf 0x1c1e3d1820b041a 0x1902013c161004d)) (q (w 0x1a7c34c4161851a 0x4bc3d185688e17 0x7d410547198266 0x7d438c87068f7b) (w 0x89c18c876a8e0f 0x1c662708162844f 0x1dae20881a308c5 0x1a7a000c0570001))) (q (q (w 0x1a7c19c4057851a 0x1fae31d83368f8b 0x204a3f6c31b0141 0x154000481389b2) (w 0x21402086288003 0x7dc05687170052 0x216383858280ab 0xfca028c05102a5)) (q (w 0x1f943d741538526 0x37403681870056 0x1f443d4406d83fe 0xac08487a88b07) (w 0x56c0af81868213 0x14c43ef824a8e0f 0x1f4622287d68f53 0x122275c47f09d5)))) (q (q (q (w 0xf142f447e581ae 0x11ac2eb43c58bd6 0x17ae07f87428bd3 0x1a423a1c0430fc5) (w 0x11bc2f44691807a 0x45408883848bd3 0x1f8e0218128870b 0x17a42ed84750bf5)) (q (w 0x34400688268bd3 0xd741ad881c904f 0x11d423c85f2903b 0x17ce33b85e288f3) (w 0x61a054c5e30151 0x11cc2eb482f816e 0x27a239c4790ba6 0x1fa23cc003000a))) (q (q (w 0x2ec41740238046 0x65c0a587f6905f 0x10cc0a281b08fef 0x1c008854c9063) (w 0xe943844833801a 0x20de0858826906b 0x11ee1ff847b1049 0x1f7606581e10fb9)) (q (w 0x412418c4771061 0x11c42fd483986b6 0x11ac2d2447188ee 0x1692238c4710b52) (w 0x175a2d2c47508fa 0x16962d2859b08ee 0x4400680070a09 0x17ee2f088328b53)))))) (q (q (q (q (q (w 0x11822d4c5cf0b51 0x20744058833904e 0x3c43ff878a9077 0x3c60cc80c701ce) (w 0x122316c1990c59 0x1f0c2da47078e0e 0x1dde0f987768f17 0xf3e22483cf0d11)) (q (w 0xb5a344c4490e49 0x2f43c042bb8576 0x8ec39680710bfe 0xf1a2ffc7290db2) (w 0x16d441443c7890e 0xb6236cc195088a 0x201410747258f02 0x9f2394c0c7088a))) (q (q (w 0x1b540ce873306d6 0x122c22281f30312 0x10a42f647c3829e 0x10bc2fc45ed884e) (w 0x8ec3e38724885f 0x8dc025852a8bf3 0x1e0430687ef0e5a 0xd7c11d87c70b1a)) (q (w 0xd7c2fc404b8716 0x17b421785ee846f 0x7cc0a3837e885f 0x3643fc873686ff) (w 0x7cc09e8207018e 0x139c30740d98332 0x17be0f2876e8bdb 0x1d422fcc37b0bd9)))) (q (q (q (w 0x10742f7460d8902 0x79624081e50762 0xf5422482a50bfd 0x1e8c0f185fa883b) (w 0x52602e81488bdf 0x12203ec06b00f9 0x108621f867d0842 0x1220adc15b0e09)) (q (w 0x1cea071c70501c6 0xdac20145ff83e6 0x53c3ff83e906fe 0xf3c22481f30916) (w 0xf3e235857a86d7 0x20ba307c4290bb9 0x1b62392c21504be 0x6640ce821f0182))) (q (q (w 0x1e1a10fc211088a 0xec05946d9812e 0x99613482648167 0x200a39bc1f51021) (w 0x10fc1f3473b83f2 0x6ce01c81b287cf 0x1cf20d7c039035d 0x3c2bf473d8402)) (q (w 0xcbe2ee832e8aff 0x1e9236dc1f70db5 0x10cc053475183ee 0x3ee0f880fa814f) (w 0x206a3b7c1f91045 0xf643f1478183f2 0x79606581e48f0f 0x1902370c1f10dc1))))) (q (q (q (q (w 0x8040264641843a 0x7b60fa81ec809b 0x13723a0c2010e81 0x10cc07744dd87a2) (w 0x28e0d280a281df 0xf7a036c3d700d9 0x8740b043df89b2 0x1c4e21b871282c3)) (q (w 0x117233cc1570cf1 0x122c399445d864a 0x7760fc81dc8e67 0x20821dac0cb0769) (w 0x11d403447e3890a 0x1ba601c86e880d3 0x1e0a3fcc1ff1019 0x4c2bf4783890a))) (q (q (w 0x1a361e8868c8aff 0x3ba300c3c30c01 0x112403640ef8072 0xf7e1e183de80db) (w 0x11720f7c1ef0e25 0x111439944138826 0x1a621b806888bb 0xf82389c1950ff1)) (q (w 0x10fc07843e189ae 0x8de223823681e3 0x16d2025c4470095 0x19ec1cd81c306b6) (w 0xec05d467b83e6 0x1fe608788268e67 0x106a2dac5b51065 0x120c18f84ad0766)))) (q (q (q (w 0x65403d431f819e 0x7cc316407b83e6 0x106e1e881048767 0x1a22256c31b0801) (w 0x5e40e1462d8922 0x7442114179898e 0x77c21147ff83a6 0x4405b83e69007)) (q (w 0x3443c58007001a 0x113c0f981d101e2 0x4440ce843f0cfa 0x1fe44058460816f) (w 0x20743f187830762 0x16f431d878481e3 0xec6192831b0c6a 0x20ea3c2c3a507bd))) (q (q (w 0x75c39d820b0216 0x13ba085c07b03e6 0x11fc1ae822b095a 0xf7c28c8528895b) (w 0x35c1e9865e87bf 0x3741eb838a8a33 0x40433d438b8892 0x29232fc3d3091e)) (q (w 0xf4c2478101102e 0x1f8e3c2832e8cf7 0x1a4a402c66b00d9 0xeec33c469383e6) (w 0x1f2c2ba87b08777 0x4cc0f9838b06ae 0x7542ff4575825e 0x17fe0cd820c83ab))))))))) (q (q (q (q (q (q (q (q (w 0x1fe19e825100fd 0x2a41e180390f51 0x162c1ff832f1012 0x4cc23881df0bde) (w 0x7542c08575025e 0x7cc0cd82090396 0x4bc0cd82091006 0x17fc2c081f30266)) (q (w 0x1b2c415425183e6 0x7cc2c08139079a 0x4342c145ef8766 0x4ec1058581022a) (w 0x7cc12885ef019a 0x100c38986c08277 0x122c2c0856708ba 0x159e22283e9029e))) (q (q (w 0xf122c1c3c30bf1 0x5ba2fcc3bf02de 0x1f8c412416f87a6 0x4ac099812f03be) (w 0x200a2ffc20d0412 0x8341048133025e 0x4bc0ef85fa8d83 0x1ea610682090266)) (q (w 0x1f3a2c7c1e30b1d 0x3741eb820b0056 0x8a015c1f30aea 0x1f4415682b30446) (w 0x52408e86e3080e 0x33c0b3814b02ca 0x4dc0998209088a 0x8e0f9819b041a)))) (q (q (q (w 0xffc0b184e10bfd 0x8c2c585fb0846 0x66c1068133025e 0xac21585f904fa) (w 0x7cc2b3858102de 0x1ca438240238276 0x53c245845d079a 0x11141e3827d07d2)) (q (w 0x3ac084411d83e6 0x4261e6826f0776 0x160409c866303c6 0x7cc22283c7023a) (w 0x4e406e8804823b 0x66c08e83c90b02 0x8e09d84450046 0xcbc41287850bf5))) (q (q (w 0x4ee09781330256 0x38a0a4c1f30419 0x56a071c04901ce 0x824073c0e3018e) (w 0x112c0f9815b8292 0x17ec38c813a82c7 0x4cc1e283ff0b16 0x10bc3d1813b825e)) (q (w 0x8c0f9814902c6 0x1e8c211416583aa 0x524099812f02ca 0x75401181f302c6) (w 0x4ec10641638336 0x8c0f985810fee 0x160209dc16303aa 0x7cc10481df065e))))) (q (q (q (q (w 0x7cc09d820d0852 0x1b042c0413b8336 0x4bc2c0416383e6 0x66421181e30416) (w 0x4ec0f98163032a 0x31e06387e48277 0xe412582dd00f9 0x4cc1ff8809040a)) (q (w 0x78c0ef80e3026e 0x7cc104820d0e0e 0x8c22581d508e2 0x1ea4073407d8336) (w 0x112c0f98209041a 0x1f40cd81d50046 0x8c22581f30f1a 0x1b040ad407d8276))) (q (q (w 0x8c225819b03e6 0x4ec3c6807d03aa 0x1f6011844b03e6 0x1b4411b80eb0095) (w 0x87a025c3d50b1a 0x1c420187cb01f6 0x1ca41bf836b00f2 0x53c24583d70f86)) (q (w 0x7cc3c7844b07d2 0x664099806c81c7 0xd1c071802a81cf 0x19ac073838b04a2) (w 0x112c2c080dd07ae 0x17ba015c07d0046 0x1fa203ec02b08a6 0x66406340e383e6)))) (q (q (q (w 0x1df42f740c783e6 0x7cc03e80c70cf2 0xf3409c80230896 0x101a03ec02b0b02) (w 0x1874116829f0576 0x5d4330869507e6 0x4c41db857d02f6 0x47413e81090332)) (q (w 0x7cc03e816f07d2 0x4e40ab80230896 0x1f60158581079a 0x374335819b00d9) (w 0x160409c83cd00fa 0x8e011844b0056 0x38c104819901e1 0x8c0eb81f30416))) (q (q (w 0x41c062810a8057 0x1cec0e2802f0f1a 0x7cc0158445029e 0xae011848503ae) (w 0x12141da807b1075 0x1a4c08581d70d26 0xae01181d70056 0x79432f81330a31)) (q (w 0x1e0a017c1d703e6 0x75c0f9820b01c6 0x8c01584f5005e 0xf343cd87b6805f) (w 0x1b60f986930272 0x47c07c820f1075 0x53c39d827d082a 0xbc222816f07d2)))))) (q (q (q (q (q (w 0x75c40e802b00da 0xcda015c02303e6 0xadc19282d304f2 0xfba017c323083e) (w 0x11dc054406d83c2 0xc6c2bb407d87fe 0x38e099820c818b 0x13f2073c1f30fe1)) (q (w 0xe403e8583031e 0x63c417407d87fe 0x1c00680110b06 0x11140b784ad08f6) (w 0xffc01c80d100fa 0x192c03d80e70f96 0x4ac308401183e6 0x66c2d4820d08fa))) (q (q (w 0xcf419c828b0636 0xf0c1bd801105ba 0xffc21182050072 0x1ec32580e70bf6) (w 0xac01181f30856 0x34c1b140118b02 0x12602488250152 0x1c418d83250561)) (q (w 0xb7416c82d30672 0x63c30085ed045e 0x112c05480490686 0x14f4287837b104a) (w 0x11ec21483ff0072 0x1f61ec84ea8093 0x39c10284230092 0xf14015807b0c96)))) (q (q (q (w 0x1604008844b0f76 0x17ea024c1f30046 0x112c063807b0c96 0x44024807d03e6) (w 0xac01181f30b02 0x16043cd85ee8023 0xe2a008c0230022 0x13ac372834d018e)) (q (w 0x7cc306858107ae 0xae01180110892 0x4e4036866902a9 0xd406c83590b02) (w 0xac1e4873509d6 0x460f980230022 0xae0a681470f99 0x22201ac1510c91))) (q (q (w 0x1c432d40498172 0x914264830c80db 0x13203ec25f0136 0x16e2026c7410d8e) (w 0x2260fc814d00e2 0x2e2063c7b50f65 0x7e40e381c5029a 0x25c3ad865c81b3)) (q (w 0x80405840978402 0x3ae1ec828881cf 0x11140a882ab0f59 0x3ee37b822c81e3) (w 0x884114826b0d5d 0x362083c71b0506 0x1b206cc1f90f2e 0xa4122406d8896))))) (q (q (q (q (w 0x26c04b41098062 0x5c35340978586 0x1f44248848d0e9a 0x7fc26980050006) (w 0x2840df874e8217 0x27e0028003013e 0x27c039803f01cd 0x7fc1eb84d30216)) (q (w 0x90201fc0e1087e 0xa441bb409f85ce 0xe5411f8289051a 0x8041ea86890082) (w 0x38421f80030142 0x7e4316411d813e 0x8043eb873c823f 0xfc21f83d50cda))) (q (q (w 0xfe04f811d023e 0x42e06d83d90215 0x10fc085808b0cd9 0xb5c17f83388117) (w 0x10fc045807905ce 0x1b1402087168117 0x22c08ec0030142 0x39e0738478823f)) (q (w 0xadc26983e50e01 0x13c15881bf0e06 0x39c0fc86d5031a 0x117c010801b0472) (w 0x1e417382d705b2 0x1401f808b023e 0x1cc056401b887e 0x1712010c01b0402)))) (q (q (q (w 0x19b201fc5570666 0x86010843f0216 0xc3414b84830ebd 0x8e411682670632) (w 0x206416c845f053a 0x1e4173809f05ae 0x6c21f80090042 0x284020824c8043)) (q (w 0x8402d801b0006 0x1e417387948037 0x1a2a00dc43f0036 0x19b4010c20100e6) (w 0x1a62039c10b0083 0x1a9c304863b0ed2 0x133402080db0086 0x19c4004800300e6))) (q (q (w 0x1432001c1f30042 0x12e425f82c5058e 0x1eaa04fc3df0117 0x6f40ed83fd0446) (w 0x1fb425784a90e62 0x27a073c4910ce2 0x203c1d2837b0cea 0xccc2ac85550ab6)) (q (w 0xb6a04fc449088a 0x170c2e3834306f6 0x39c31e809f0aba 0x12e425f84b30f22) (w 0x6c2e5800902d2 0x11240b08445007e 0x49c095878701ea 0x7e403984cd01b6))))))) (q (q (q (q (q (q (w 0x8402080430006 0x1c0ed831e813f 0xa4c11a81350b66 0x1e1c09380f9013e) (w 0x58402080db0086 0x1cc26684450892 0x84338801b0012 0xbc2020c00303f2)) (q (w 0x12441d08711037a 0x62a039c3d104ba 0xdd434687ef01e6 0xda427a80e1047e) (w 0x15dc3b882a300e6 0xa3427c863b04da 0xf442b986f3051e 0x7e4248804104ba))) (q (q (w 0x2401086710006 0x8f43cc40038036 0xc00dc44b00f2 0xcc42aa4003823a) (w 0xcc42af40218ba2 0x6c00140418bb6 0x154c19885ce8007 0xd5c06688388037)) (q (w 0x1e60ff881480e7 0x158424484450cda 0x193a04fc489088a 0x2ca070c2110136) (w 0x11142b040b38136 0x31a079c48901cf 0xc1a063c3d9008a 0x5fc0bb8725063a)))) (q (q (q (w 0x111420480f10006 0x153a085c2a50912 0x198435080bb0632 0x3c433b80030216) (w 0xa9424484450812 0xc1c18b86308217 0xc3bc80bd04c6 0x9f412d82e305d6)) (q (w 0x122433b810b0432 0x27e04f8445054a 0xdc084c1090cdd 0x28400186c50076) (w 0xde02d80a100aa 0x15629f83310a09 0x42e2ea83310ab1 0x4762c283310a8d))) (q (q (w 0x47e04f806b006d 0x4c604f82e9006d 0x4c414f86d70459 0x47c33086a30036) (w 0x4c604f8037088a 0x111409882e905ad 0x4c604f8037023e 0xa3431d829f0d41)) (q (w 0xb9c170861a826b 0xaa43bc8035080e 0x4c201ac44502a2 0xec38b40e781ce) (w 0x9f401a87f30277 0x804073847f090e 0x47c02d80030262 0x1a7a04fc09f006e))))) (q (q (q (q (w 0x14fa073c6710ca2 0x155208fc6290666 0x1562098c5c30666 0xfda0a7c5c70666) (w 0x182c29282cb0a3e 0x19d4290808b0a52 0x172c199837b0ab6 0x19c4328870a82a3)) (q (w 0x56e050809f044e 0x1ee20a8c151007d 0xbc3594163902a 0x30c22581f30cca) (w 0x27c001831b0c8e 0x18ec381402f82b6 0x112c01782e7082e 0xc6c277864702b6))) (q (q (w 0x1d9412b86a0805f 0x13bc0178071054e 0xbe0ad844b0636 0x1a8c00982a10d41) (w 0xa34174833682cb 0x1a8c31a816f82ca 0x6c009844b00e2 0xc017805502b6)) (q (w 0xa7416887ea805f 0x1bfa0bfc647060e 0xfdc22b822f0532 0x180c28f86050c02) (w 0x12f4259852f0a6a 0x1fca0c5c37b0686 0xc161806b03e6 0x1a042f241bd82b6)))) (q (q (q (w 0x17842f185df0bce 0x95412b81650bba 0xc6403c86e6837f 0xb9c17281bf0eca) (w 0x6f4038806d05ba 0xbc0ad844b013e 0x6c038816e805f 0x155a0b7c15b0896)) (q (w 0x5ba0dec5d30662 0x15403881650656 0x56c225801b0006 0xc6c1de402f805e) (w 0x2e4087821d0c8e 0xf4412e83a10732 0x96c0628710821f 0x13d4001810f054e))) (q (q (w 0x316017815b013e 0x145440081ff0ed9 0x59412c83d10896 0x31400d805500e2) (w 0x27c27a8003005e 0x58a017c15b0896 0x274014863b09a2 0x153c0bf830d053a)) (q (w 0x3c225800304be 0x1c618d84ef0016 0x276017815b013e 0x316017825f08c9) (w 0x1794087c18b0e41 0x178c2ef85e7100e 0x1ac0ad41638bc2 0x17940c5849a80d7)))))) (q (q (q (q (q (w 0x178c25c84b3100e 0x117a0b7c5e7074a 0x177c0b7817f85ce 0x1a8c11685dd0bc2) (w 0xc4418c831700d6 0x56c225809f018a 0x1ae04e802f001e 0x1c4204ec40b021d)) (q (w 0x13d40388775051a 0xbc0ad806b013e 0x112c03c811c805f 0x1cfa017c02f02b6) (w 0xcc42ad406b85ca 0x40c08e40798bae 0x90c27086ec818b 0x1a0429482550a5a))) (q (q (w 0xe9425f84b305ba 0x172434c810386f6 0x18f42e581510b9a 0x19c4098814f007e) (w 0x1234264809f0ca2 0x1baa087c02f0906 0x177c2f38807074a 0x4761bd84bf0966)) (q (w 0xb4a098c2e9021d 0x8b20a8c2170426 0xbf4169823302c6 0x12341888319062e) (w 0xce426381510906 0xbc0878131013e 0xa74049830882b7 0x131c0a883370c76)))) (q (q (q (w 0x8b2049c25f0bba 0xc6418b82fd0ec6 0x56c2ee85410126 0xc098806d02a2) (w 0x24e087802f098e 0x24c32886710f11 0x128c0a88698821f 0xbc263810f05ce)) (q (w 0x1f2435d410f8126 0x1944338863b05da 0xb4c25187c08263 0xbf4180813105ce) (w 0xc0878319062e 0x120c26484c7013e 0x282017c093005e 0x4c02a409385d2))) (q (q (w 0x1f9c050400f801e 0x4e001800f0036 0x12cc1c7851107b9 0xce202ac4b9097e) (w 0xfda009c02f0026 0x12fc25983a50a72 0xbc36780a0821f 0x56e193863a8263)) (q (w 0x3c00d80130262 0xbc2009c003005e 0x1b7c06581150646 0xee2017c31b0906) (w 0xc6c36f802f0d4a 0x27c34c8483044e 0x120c18d84ef0c8e 0x93413f865c805f))))) (q (q (q (q (w 0x112c03b809700e2 0x80404f80030586 0x194a038c4830026 0x1c401740cb8136) (w 0xcdc13a8744805f 0xbb421f813f082e 0x27c0388227005e 0xc6c27786470026)) (q (w 0x102c081402f8906 0x15c400a85410a8a 0x1b64038c5ad0a9a 0xbc2c38003099a) (w 0x4c065809f09ea 0x32e19c80130ac2 0x182c14582cb021d 0xdec1a183370116))) (q (q (w 0x15042a280710816 0x15343148571002a 0x1b6400940158b5a 0x5401d859080e3) (w 0xc06584c900e2 0x13d401785870026 0x2b200ac31d013e 0x5403b802f812e)) (q (w 0x5600982010006 0xc10886c30f11 0x1f2038c0150026 0x4c00180710076) (w 0x1c600986d9063a 0xb9c059806d0fe5 0xc03882c300ee 0x5600a80130402)))) (q (q (q (w 0xec00184cd0211 0x18e42df406d8026 0x1582038c01500b6 0x124a036c01300da) (w 0x27c038806d0ece 0x4c01d84dd002a 0x1c63e9862880db 0x13203ec05b0006)) (q (w 0x1360018717008a 0x54009806d00f9 0x1974225804c802b 0x5410080770006) (w 0x5403b813b0026 0x5638f80138026 0x137c3a4404d8142 0x188c19d82430572))) (q (q (w 0xf2c32086710ca2 0x4c02680a10526 0xb8417280fa809b 0x15e41ac877a80db) (w 0x1c741ac85b280fb 0xa4c173806c8117 0x9c4045406d8796 0xf2c08382330d5e)) (q (w 0x188c174804c8117 0x94c3bd404d8026 0xf2c121825d00fa 0xa4c09f862300fb) (w 0x5400983cb009a 0x1a6c176807c812f 0x92414182150602 0x25c246871d06b2)))))))) (q (q (q (q (q (q (q (w 0xa4c0018161002a 0x5601b80130796 0x5403b8003005d 0xfb2017c04d0402) (w 0xcfa01bc35906b6 0xa4c1e5803700da 0x22401a849280db 0xa14364803b0176)) (q (w 0xeb4135827d0d5a 0xc17382e30d5e 0xdc01782010c2e 0x1a8c03682930796) (w 0x134161857f00ee 0xbe00980150896 0xa1436486070e65 0x1a6c16b877f0d5a))) (q (q (w 0x15fc3518037005e 0x54161844b00ee 0xa4c1e5804d0402 0xcf2009c0130006) (w 0x1ad402d833b094a 0x18ea017c293002b 0xb9c3968151053a 0x54246834d0096)) (q (w 0xd7c22487c7005e 0xb8c19c40358026 0xc3e38035001e 0xa34009844906be) (w 0x194402b4035802a 0xd419c8671002a 0x4c1ea84490de2 0x54427c8564806b)))) (q (q (q (w 0xd7c3e386fd0e5a 0x5419a80130892 0x194433884f8809b 0x13600a804d0142) (w 0xd202bc2e30b79 0xb9c1754035809a 0x1f1c01a802f083a 0x4c11d835f0892)) (q (w 0xb8c14f872c809b 0x1f1c026800f0c76 0x4c224835f0006 0x13601a8015051a) (w 0x1541bc85510cd9 0x9cc1d280f10682 0x104c08f856b04aa 0x153c1858307007e))) (q (q (w 0x18ec27c82a30642 0x1944338814f0912 0xa3401a804d0142 0xa2c0098003005e) (w 0x8ec35b402f802a 0x1dc2bf828d0f8e 0x4c224835f0586 0x1fd201ac02f002a)) (q (w 0xbbc32182af0136 0xa3414780350006 0x1b0c01780150db2 0x190a01fc339005e) (w 0xc1405786c30076 0xfc18b86d90d12 0xbc10080130006 0xee00a828d051e))))) (q (q (q (q (w 0x8b419c82bd0049 0x8042d5828d051e 0x16c31f802f002a 0xc03880350076) (w 0xbc01a803b00b6 0x18fc2d5822d064e 0xa3c146803b00b6 0xba001c015006a)) (q (w 0x4d2012c00301e6 0x1f1201ac0770f8e 0xd7c14680350c7e 0x16c2bf8003002a) (w 0x4c224802f004a 0xd431f815a8077 0x9402d857f0076 0x112400a802f0006))) (q (q (w 0x1782001c01306be 0x39a009c5dd023a 0xce419d828d05d2 0x15241988592804b) (w 0xcc42a5402f8006 0x2400740358b36 0x17942dd822c8013 0x92007c2e705ca)) (q (w 0xdec41a403b863a 0x179440385dd0bbe 0x12e425f85e10bce 0x5ac1b38282807f) (w 0x147c32283f904aa 0x126c29786030a36 0x12e425e84bf0966 0xb2026c3a50686)))) (q (q (q (w 0xa4c045852b04d2 0xec00d80a1004a 0x12c04e8020805b 0x6f41a6802d0216) (w 0x10403c85d90622 0x24050806b0c6a 0x15601d80250036 0x9a4138852b0d5d)) (q (w 0x1c637d822c80db 0x24050829300da 0xec1e880250036 0x1c4195802480db) (w 0x284035801b0012 0x28c03f40718076 0x13b40774077831e 0x132c01a807708b2))) (q (q (w 0x13d439780fd06f6 0x1cb402982730042 0xad416086ab05a6 0xcd414a863b0d72) (w 0x1b40858071051a 0x104205805507a2 0x12f4259806b0c6a 0xbc00d80a1004a)) (q (w 0xec03c85d90012 0x41c1198634806b 0x6c0128293005a 0x28422384cd0012) (w 0x134342402d8076 0x12f4259840b0e42 0xec01780250622 0xca4143404d86f6)))))) (q (q (q (q (q (w 0x9402680410c6a 0x6f4004801b0142 0x102c41a404d8076 0xa2c14683b10082) (w 0xb4085837b009a 0xc4425c84bf037a 0x1764004801b004a 0x111c01084cd00f2)) (q (w 0xb601d80a1006a 0x6c3aa82e30c45 0x2841a584c70012 0x1aa419e404d8076) (w 0x6c01286350e5e 0xcf202ac03b0012 0x1334263805505ca 0xd4016804d0696))) (q (q (w 0xe6a02ac03b0142 0x9cc1d182d500be 0x1cbc205870904c2 0x18ec2de82b50082) (w 0xdec02a828b066a 0x84016804d0216 0x131c266834b088e 0x12e425f8079006a)) (q (w 0x6c05080250622 0xb601d85d90012 0xd619e803b0125 0x50428e80770d99) (w 0xa0420383dd0996 0xe94010827d06f6 0xafc02980410e5a 0x16f4085829f0582)))) (q (q (q (w 0xa3c31d81350d72 0xa3419a8293052a 0x12cc0de80350516 0x9425e84bf0986) (w 0x1764004802f0036 0xec050802d0886 0x18643bf872e805f 0xe72020c4870502)) (q (w 0xdec28583a3018a 0x8411782730f5e 0xd041a382d3080a 0x42c020829f057e) (w 0x18ec09a86b90b7a 0xa3419a8293051e 0x121c1e880350516 0x17640168443005e))) (q (q (w 0x28401284bd0966 0x8601d80090036 0xad415f872d0d79 0xd4149828f0c76) (w 0x24010843d05ce 0x9401d80a10036 0x205200dc6c30013 0xb52010c0090406)) (q (w 0x96004823d00ea 0xb6004806f02c9 0x212017c0c10091 0x2f4017403580b6) (w 0x2411e874a805f 0x10610186548077 0x1c5a024c2e90671 0x24032879904f6))))) (q (q (q (q (w 0x4c007404d802a 0xa2c16e82e105c6 0xa4c1a6804b051a 0x1340424013802a) (w 0xc3c337404b80b6 0x1360048003008a 0x1b6c34780990171 0xc022804d0cde)) (q (w 0xad4012875d0012 0xce4188803f0c76 0x54149828b0026 0x12c2218447099e) (w 0x13403a87168007 0x12ac3738009008a 0xc02b835d06b6 0xa3c14684470036))) (q (q (w 0xd402584cf002a 0xafc39687008007 0x10f4173845f056a 0x6c22f863b0672) (w 0x54149828f087a 0x1e22009c00305ce 0x16ac00a828f0722 0x4c02d80030c7e)) (q (w 0x127439583828007 0x149c296864d09c2 0x5414584b90966 0x4e1d2800903ee) (w 0x4ac0e584db0705 0x116c0c7820d0412 0x12f425983a50026 0x7dc00a828b0972)))) (q (q (q (w 0x16dc11640138012 0xc7400140258bc2 0x1784146870a806b 0xc00a82930b6e) (w 0x177c4038012807f 0xfc00a828d0d3e 0xce416e80030912 0x1a7a009c01b006a)) (q (w 0x5414680130bca 0x4e00d80350672 0x6c00985e70d3d 0x5414680350672) (w 0xfe14687c48027 0x382025c647002a 0x7dc2b086570c2a 0xc02580090006))) (q (q (w 0x18ea009c013006a 0x13bc32385370e2a 0xa3414980130906 0x4e0018015006a) (w 0x4c17a831d0671 0x13d439740038006 0xad4017872d04c2 0xb8c01683390076)) (q (w 0xa3400183d10c76 0x1cc00d80150526 0x4e00183d10042 0xb54221804f0091) (w 0x1894056827b05b2 0x2400a82e900ca 0xd5c3974021810a 0x1e64024813504e6))))))) (q (q (q (q (q (q (w 0x214032801b0026 0x8426584cf03fa 0xa4c00183d10012 0x13e43e24009802a) (w 0x16c388821906ae 0x5414682930012 0x13bc02540098006 0x2400184810636)) (q (w 0x12419680088007 0xe001805b010a 0x2626c84d50bed 0x4e26a84d70be9) (w 0x56001808305ed 0x1f6a00dc1a30ea1 0x3540b84021827a 0x242fe402d8326))) (q (q (w 0xbe0d280e28013 0x5201ac60f0bc9 0x7d43dd401588fa 0x2600980088077) (w 0x15ba009c1f50b1d 0xc17c40498006 0x13600182ce8097 0xd22027c00305f5)) (q (w 0xc27b40538006 0x15e00184e680ab 0x14f202dc00309d1 0xc36e405f8006) (w 0x1ae00184c480cb 0xdf2036c0030dd1 0xc125406f8006 0x1ce001853280e3)))) (q (q (q (w 0x6c203ac0030a61 0xc1f040778006 0x1f6001883080f3 0x17b203fc0030b05) (w 0xc00840898006 0xe00180228023 0x1e2a011c0170fb1 0x10e43b5408b8296)) (q (w 0x6600c80e48127 0x25e0d381a302a9 0x26e2fd84d70af5 0x2a204ec1a70346) (w 0x83204fc1a50342 0x4bc2c440a18996 0x1622051c1e30416 0x2a2056c20d0266))) (q (q (w 0x82408880ad03be 0x28c04f40a9841a 0x7d42c4409f8152 0xf405d409f813e) (w 0x11c0e4403d8f0e 0xa6c02440a3829a 0x1c0f5404988ea 0x5643ac4007801a)) (q (w 0x2d41188360801b 0x2b61fd80648153 0x3e40e9812f0149 0x135c02b853a814b) (w 0x48a059c46d074a 0x1e1a00cc1250032 0x7c410340b581be 0x3bc22a80688173))))) (q (q (q (q (w 0x141c2788059059a 0xa6c280852309f6 0xbe0fa802e8177 0x1334220834d06e5) (w 0xfac3fd87ee817b 0x1334263875306e6 0x102c03940c1899e 0x7642fd407388d6)) (q (w 0xf4c40f40c581ae 0x3160e980c48197 0x3e40e081750e45 0x622070c0c503fe) (w 0x38440585fb032a 0x131c06b81ff0bc2 0x3142db80db01b2 0x234048854c818b))) (q (q (w 0x24606d80c5011b 0x2e63b781170171 0x48c07481110bf5 0x10fc00840c582be) (w 0x6140bc818c81b3 0x443f0800881c3 0x51c0a687cd03fe 0x7fc38685b70bc2)) (q (w 0x31407040e38122 0x38c0c684cd030a 0x17ea070c09103fe 0x3e4072c197033e) (w 0x244071818501c2 0x2340e0409183fe 0x7fc26480c50046 0x3e4048817702f6)))) (q (q (q (w 0x39407c839f01ca 0x31604881ff02ee 0x4a401180290a99 0x2440ff8187099a) (w 0x36c0464023818a 0x7fc05181c90046 0x1f3409140238122 0x51c0c083d90053)) (q (w 0x28c2f085b70046 0xa011c09103fe 0x1a001c023090a 0x17842db81d10be2) (w 0x1e00180f903fe 0x5c011c05d0a99 0x24407f800700bb 0x3fc02e40078006))) (q (q (w 0x19c2a6405d8122 0x131c0c181c5008e 0x1c04880ff03fe 0xac0c340078006) (w 0x7fc2f08127000e 0xc02e80c50b6e 0x1c06d8022800f 0xf64001809101fe)) (q (w 0x2e40b385fa8007 0x15340c380d70d2e 0x2440ff85b70f5e 0x3140018723087e) (w 0x1cdc0db8120800f 0x61c0a3880b0f9a 0x1c002801d002e 0x7fc2f085b70e46)))))) (q (q (q (q (q (w 0xc21f80c50122 0x1407f8690800b 0x6ec0dc81dd03fe 0x61c00280ff0bc2) (w 0x3140ff8003087e 0x17ac2648028800f 0x3fc00585e10b6e 0x61c0a38005000e)) (q (w 0x3140ff8003087e 0x1c8c3c085fa8007 0x1407f800301ae 0x2dc1064003818a) (w 0x1dca002c19d0eee 0x66c0064007808e 0x17a423481d70412 0x1694239810103f6))) (q (q (w 0x404065400b8b02 0x7c3a387b2801b 0x7a431380b1008e 0x1a7402283d90f6a) (w 0x7434540178e4e 0xe413080238b32 0x742cc402983d2 0xe431380b10062)) (q (w 0x9a00ec04503d2 0x165c12c875103be 0x4bc00e86b10066 0x1142ce83d903da) (w 0x11436d8039026e 0x9e02286da803b 0xae02281e9015d 0x167c1bd801b0b4d)))) (q (q (q (w 0xa2c1f1837906e6 0xe5c270801f00c6 0x12c35885030162 0x9942cd85990052) (w 0xac04083030062 0x168c00e8311004e 0x12d4095813903da 0x11426084bb03d2)) (q (w 0xe42ce825507b2 0x49c01c80228037 0xf6400d81250066 0x1f5436d804503d2) (w 0x16043938045002e 0x1ddc0eb8004802f 0x12d43338010800b 0x760b387768037))) (q (q (w 0x3ac1a282650c6d 0x30c0e2801f00c6 0x49c3ee80ff02ba 0x1c1ec86130252) (w 0x49c0f681d7090a 0x6c04a400787b2 0x52200bc0170156 0x108200dc011033a)) (q (w 0x7cc06e8697003a 0x1dda00ec011033a 0x67400e801f8e0e 0x760f980d90022) (w 0x364008819d003d 0x10640f6401f83e6 0x7400f86970236 0x440ce80d90cfa))))) (q (q (q (q (w 0x10440f6401d87b2 0x22c1f386970236 0x6c099812f003a 0x36433e844f07b2) (w 0x6e2c08011033a 0x762fd84d90845 0x18ca00fc5bb0c65 0x8e00485e10b6e)) (q (w 0x8c26c85e5003d 0x6e333801b0012 0x108c00fc4d50af5 0xcec12386348047) (w 0xa4c01b85bd0756 0x19fc34d40298796 0x185c1c481070602 0x5f406e83af0d7e))) (q (q (w 0x54c33983f106a2 0x6640aa819d0526 0x4e40ab81f3032a 0x160409c820d079a) (w 0x1200dc1f30036 0x1c0c2400583e6 0x108c23087130232 0x7cc38781331016)) (q (w 0x16ec1ec80a50bca 0x24242800309b2 0x16ec05280ed0022 0x13641ec84850bca) (w 0xc00280110012 0xe2c0801b03e6 0x160e8801f0ffd 0x1ec2003c293006d)))) (q (q (q (w 0x160f98023000a 0x1403d80d10051 0x6c00883b308a6 0x1fe2001c6670006) (w 0xb84007400586b6 0x461ea8742801f 0x145a00dc3c306c9 0x10b4016401f884e)) (q (w 0xae214807e8053 0x25a016c4310091 0x109c039403183ea 0xe604e80088067) (w 0x7a00dc4290035 0x1364015401f88d6 0xce26a80328057 0x1e4a022c3c10165))) (q (q (w 0x20742da404787b2 0x7ec023404983ae 0x2c2d085810916 0xf601e8128808f) (w 0x161cc80050741 0x51402784f30365 0x138c026404b8536 0x45c060404d82e6)) (q (w 0x11f42ce404f872e 0x7c43df405d8b9e 0x19e1e185dc80c7 0xe1a039c1e10f41) (w 0x2b203dc24f07d6 0x1fe14d802d0e72 0x22e14d80bb0029 0x1e9c089836d0079)))))))))) (q (q (q (w 0x4040fd81c30cf6 0xb2400d403d891e 0x64c01480d50112 0x10a402d84f106f6) (w 0xfc19d401b89b2 0xfe0e586f88053 0x134c07583970181 0x8fc06f80b50d06)) (q (w 0x10e1e980430022 0x116213840b0089 0x129c233807b0679 0x27a03dc209041a) (w 0x20742ce40898916 0x324066809a811b 0x10ec03d4091819e 0x13614d804c80f7))) (w 0x25626581f10209 0x7204bc7bd0b01 0x4e4099812f00e6 0x762c081f5012e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,117570471175457090184601610),(1,183),(2,75566645434563579969175720),(3,16175186149),(4,138555110064257),(5,16242131067),(6,1062978719843836079),(7,119311441690744),(8,1040435979339817095),(9,1433773),(10,12765561280206010277919),(11,63),(12,589328978945051351940108468392),(13,59485427564962276536450842122613350441),(14,139104865452161),(15,13651153631026661179442),(16,136905372450985),(17,9298276004824792498305),(18,1080980472493310064),(19,11745353875),(20,15302623426),(21,36876702119275416187813944),(22,316947410733069348378386087962),(23,1433769),(24,75264413948112183550664876),(25,37783396492997436956704830),(26,136354878759031),(27,132507124932816),(28,1135039059909247105),(29,139104731619503),(30,5111778835043958810199921398341807),(31,12751183929),(32,96217939001483),(33,9224430509773553000583),(34,37783396492999086156791868),(35,128657491943547),(36,1139513522142937256),(37,2474738725360811892185242351779866),(38,19608445640263312936769160025383157782),(39,41044681308107607732645125938803466382),(40,950361788171845811),(41,37783396492997435614281784),(42,2596450522304369688634067220054038),(43,15237587132714522099774),(45,15938563407515485061182),(46,125908712636539),(47,15495841549746455822398),(48,11745353863),(49,16510705851),(50,15348267597156779409470),(51,126459206049903),(52,111829918476942290041921591),(53,15643415502336132235326),(54,316949526648482626357418082330),(55,37783285803524145908678718),(56,36876702132791713634910270),(58,37783396492997435882717244),(59,316949526648482626907777941530),(60,37783285803524144297918512),(61,616568799662700126204381823144),(62,38689869474234035106930714),(63,187089567006823479144683443339312687829909871136530494),(66,1753174),(68,16845856882),(69,299616249518986732075724759071),(70,139103590383674),(71,1126020867819724883),(72,138554573103233),(73,136905506881717),(74,71939794188743396868604076),(77,9298239976027773534337),(79,1982578),(80,16845832368),(83,11437499272096421175334),(84,59490133076562985719745340040293310537),(86,2596450522304591288283420611297330),(90,1040435979272667271),(94,9113745542284175786150),(95,14315123789751604543522),(99,7010550965365392883846),(104,107214464712872),(171,132507124932784),(191,136905708314839),(200,123617129618052973334986786),(215,11585104750433446281258),(247,11437373169657520209951),(258,1035926881885814886),(269,2535581007851665260734022372622370),(358,12617969311018801094687),(422,16242262243),(425,2454431560583041301546289728946210),(426,2535600817311215543840439949131810),(448,2535600816102142132265419658395682),(450,1121528813870096557),(456,125359158264002),(458,127007552954503),(467,8356823210493776643081895198523472),(482,131957100691567),(487,9297969755651815989363),(512,619044377583702044082964185300),(525,75566571647587284057178284),(624,3481969),(626,3547451),(631,139105000005852),(632,3547447),(637,3449175),(639,3416411),(647,3449191),(649,3416427),(655,3383667),(657,3449203),(689,6863008549519725232191),(692,963869287847886934),(701,1135006073687965820),(704,174),(707,76171255940846431783051478),(710,127558852821207),(761,1126035162142490738),(770,3449209),(783,132507124990184),(784,14020088512500852293692),(785,1974488),(787,11745353882),(789,1876088),(791,810742502202261534),(797,125358554357954),(801,64080595611984007657504902),(806,3416445),(812,1126035163082170546),(835,139104731619518),(869,12752167088),(873,76171514222288910174322900),(880,1532088),(887,9076870067985174618247),(890,1802329),(892,12752224313),(904,9298240006267967594700),(930,75566792940958327749902538),(939,16711663792),(940,619043166665386350070759588010),(944,1126029664987136170),(954,1126029114627195019),(966,135256239595710),(974,1802385),(975,12752126121),(977,1556661),(978,12752191669),(995,135255299907686),(1002,1531967),(1007,761945),(1015,1117024664621293736),(1022,16711663804),(1028,76171477310752275358351477),(1033,113643491687329515422146616),(1046,8781505959783714611239),(1051,1026919682966642856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242484,get4 s2242484 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242484 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x742c081f50ff9 0x7d43cf401d83ce 0x160400e80090272 0x1b2c009802280e7) (w 0x74004813903ea 0x1d5a004c0730b02 0x8e004858103ea 0x24c231807b0671)) (q (w 0x7d410481670012 0xe1400c40738b02 0x83410580210062 0xc09c83cd02ae) (w 0x66004858103ea 0x26c01c81f50f49 0x4cc00c801d025e 0x20da00cc5810046))) (q (q (w 0xe4106813300e6 0x642c081f5021a 0x7d43fe801d0122 0xc200ec0090b02) (w 0x7d4106820b021a 0x4e40ab80190012 0x6600e8581079a 0x2600c82f50011)) (q (w 0x27a00cc445013d 0x110c04f401d8912 0x8e203809e8043 0x27a018c3f50699) (w 0x2422d403988fe 0x1ee004845880e7 0x1282048c00907b9 0x2424f40938012)))) (q (q (q (w 0x26e1fa8492812f 0x113204ec441013d 0xfd436940a387ea 0x1560048054814b) (w 0x16a02bc00900ad 0x2402f405b8012 0x196004806480bf 0x1b2035c00900d5)) (q (w 0xfd43a2406d8012 0x2be200809e8157 0x161a058c78d013d 0xfd440440b387ea) (w 0x1de0048076816f 0xb203ec00900f9 0xfd43ac402d8012 0x2e1fa800a8173))) (q (q (w 0x27a056c0090159 0x2403f409f8cb2 0x94033822c8013 0x961e2800504b2) (w 0x1a1a033c203018d 0x20b40d7407f8042 0xc2053c145014e 0xf5c37740318202)) (q (w 0x102018c0b50062 0x10ec3f740418132 0x4cc09c8101017a 0x2d411f80df0062) (w 0x460fe8011072a 0x44018c02700cd 0xc2008c5810082 0xc62c08061010e))))) (q (q (q (q (w 0x1f401684990159 0x51414d846b0866 0xd5c30f80248083 0xd6c1ac822b044a) (w 0x9606780c90b62 0x119a003c4cd000d 0x1861ae83590352 0x32406787d50ac5)) (q (w 0xcb42774067819a 0x26618d84ee810f 0x1672030c2f500c1 0xb4004801f035a) (w 0x148c18e85cf0536 0x2dc03a805f0396 0x133c21284c7079e 0x3242bd80610bca))) (q (q (w 0x2618880cf019a 0xb7400fc6230bc1 0x8240c780731026 0x1842f284cf084a) (w 0x27410281cb005b 0x109402f86050012 0x1ce06780cd0192 0xcf41458091003d)) (q (w 0x179416e845109c2 0x125c212806b00c2 0x1ae00385e0803f 0x133c104818f0056) (w 0x33410280610bca 0x1cc00f80cf0192 0x33404e857b0396 0x7e00480cf0192)))) (q (q (q (w 0x64410d85090151 0xe941c0801b0752 0xd3c00385e10056 0x27410285af0ada) (w 0x165406780c9019a 0x24c02f850f0032 0xc4404b840d081e 0x179421280650c9a)) (q (w 0x6c1aa402b80c2 0xb7c03585af0ada 0x7c04980970056 0x17c032850f0c9a) (w 0x15ec03085e5084a 0x33404e82050622 0x642ca80cf0192 0x97400240098012))) (q (q (w 0x11bc23685cf0bbe 0x133426383570012 0x33c06680c90af6 0x72c302802c8013) (w 0xf3c05b807500be 0x17042238021040a 0x1842f284250012 0x33c06680c90af6)) (q (w 0x9cc02740098622 0x177c3b0800504ee 0x1c2f083c10b02 0x3241ab80cf0416) (w 0x2401284cf06b6 0x154a003c4c7099a 0x1674321808b004e 0x1dd401e80430b9e)))))) (q (q (q (q (q (w 0xf042c085df0e22 0xd5c00380370bc2 0x16c41158229044a 0xc4403085e5099e) (w 0x111c0428595013a 0x133400480250892 0x1a42e74007898e 0x160400687110b3a)) (q (w 0xd5c1ed80450bbe 0x3242bd835b0452 0x147c03580cf019a 0x1c0e586210a5e) (w 0x2dc188857b0bca 0x18406680cf013a 0x111c04285950192 0x133400480250892))) (q (q (w 0x189c2a94007898e 0x167402580810106 0x342e780f504aa 0x2143888761000a) (w 0x111c2c085df0b2a 0x941e0809d0892 0xd6c1148357096e 0x33c06484cd098e)) (q (w 0x1bd4166400587b6 0x1a42ce80110c5e 0x33406480cf0536 0x5a403082c30146) (w 0x51404780ac8013 0x2d405c86430b3a 0xe941c981cb01ea 0x2cc2ef825f008a)))) (q (q (q (w 0x16c4114822506ae 0x5a41ed857b099e 0x33c1e780650a26 0x95421280cd0192) (w 0x173c11584c70156 0x2dc00385e50012 0xf3c02f852309f6 0x1406680c9019e)) (q (w 0x18416180a3084a 0x1c2004c58102d2 0x170422382050dea 0x33c1e780b70012) (w 0x1842f280cd0192 0xa2c1d34009800e 0xdec26786f50676 0x109402b80610bca))) (q (q (w 0x4638885de801b 0x34237846d0b9e 0xd5c004809d040a 0x334064857b0452) (w 0x141ed8007019e 0x140018594800b 0x131c043801700d6 0x179400780a4800b)) (q (w 0x141ac822b0452 0x26002817e800f 0x81401a84350b82 0xf0c30f85e0801b) (w 0x5e1ad8359077e 0xd6c1ac83cb0c3d 0x2340da807e8033 0x11c23e809f0bce))))) (q (q (q (q (w 0x11a4005805d08de 0x177200dc5cf000a 0xd5c1df801706e2 0x2ba00fc00506b2) (w 0xd5c234800b0036 0x2e002822b06ba 0x3200dc4830131 0x3606680c9019e)) (q (w 0xd5c2f083c10021 0x1442f940118452 0xe400280cf013e 0x15ec23685de8043) (w 0x33c005801b0e22 0x8a406680c906ae 0x72c053400b8032 0x4ac050820b031e))) (q (q (w 0xc7419d828b00f2 0x10cc02d84f109ca 0x134c248801d0b3a 0x177c2c081f507b2) (w 0x8a41ab80110e22 0xc0338595000a 0x125400580190bc2 0x1f1c06a80be8023)) (q (w 0x73407b85c10002 0x5b40f78055039e 0x15b41a7807700da 0x13c42ca80050b5e) (w 0x17841e0800b00b6 0x20c00180670032 0x3a000c0110b9e 0x170409687c706a6)))) (q (q (q (w 0xa2c166806f00f2 0xce419d854305ba 0xc4418983150f3a 0x50c0118299002a) (w 0x8a41ae83570282 0x165400285af0ada 0x442e7805f09f6 0xf04005806509fe)) (q (w 0xc03380190bc2 0x1dc01f8000801f 0x6ac041809b001e 0x134c00885cf092a) (w 0xe341ec800503ea 0x642f083c10016 0x3e0c786e08003 0x19c01987df00a5))) (q (q (w 0x224007862b0006 0x32431780010b3a 0x7d426980cf019a 0xe941e083d9000a) (w 0x1702000c0190bc2 0xd5c00684370b1a 0x36001859506b2 0x600680010b01)) (q (w 0x2dc0e586f900f5 0x32406780b100fa 0x167424a8595019a 0x14942f2800500c6) (w 0xc033800d00ae 0x7d404a400b8016 0x3e1ad80cd06ae 0x1f1c003837b0015))))))) (q (q (q (w 0x165402085c10012 0x642f0800300ce 0x2c4031859d092a 0x1e00283d1001e) (w 0x15a411780590099 0x17743e380d306de 0x5140038017003e 0x1674041800f0162)) (q (w 0x42ef806307a2 0xd641ab80110b9e 0xc0338595000a 0x334064862f001a) (w 0x120420d4001819e 0x141ad83570076 0x32406780cd0092 0x1240018020800b))) (q (q (w 0x1e06480cf019a 0x1f40e5832d0961 0x142ef83c1000e 0x6c2ce85cf0106) (w 0x18bc00085e70092 0x3341ae80c9019e 0x1784001859506b6 0xc431340018032)) (q (w 0x18ec000c0010b02 0x1600083908007 0x12000c0010051 0xa000c00105e6) (w 0x419e8339064e 0x1e8c01780d08003 0x160400981f50002 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h76 h78 h80 h96 h103 h112
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u103 Z2416 103) 112) 127)
  have good : Claims4 f s2242484 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u127 Z1598 127),Z2959,(R (R u1 Z18 1) u2 2)⟩,⟨Z618,(R u103 Z2000 103),(R u127 Z3152 127),Z618⟩,⟨Z1064,Z2310,Z3737,Z1064⟩,⟨Z1381,Z2664,(R Z4021 u23 23),Z1381⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1735 98),Z3016,(R u65 Z130 65)⟩,⟨(R u78 Z703 78),Z2094,Z3201,(R u78 Z703 78)⟩,⟨Z1176,(R u78 Z2362 78),Z3835,Z1176⟩,⟨(R u96 (R u76 Z1432 76) 96),Z2752,Z4060,(R u96 (R u76 Z1432 76) 96)⟩⟩,⟨⟨(R u103 Z344 103),Z1792,(R u127 Z3055 127),(R u103 Z344 103)⟩,⟨(R u82 Z902 82),(R u98 Z2161 98),(R u63 Z3245 63),(R u82 Z902 82)⟩,⟨Z1235,Z2488,Z3886,Z1235⟩,⟨Z1494,(R u63 Z2808 63),Z4117,Z1494⟩⟩,⟨⟨(R u76 Z543 76),(R u103 Z1894 103),(R Z3119 u128 128),(R u76 Z543 76)⟩,⟨Z963,(R u112 Z2250 112),Z3335,Z963⟩,⟨(R u82 Z1328 82),Z2615,(R Z3982 u23 23),(R u82 Z1328 82)⟩,⟨(R u96 Z1539 96),Z2883,Z4146,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2964,(R u65 Z27 65)⟩,⟨(R u78 Z647 78),(R (R u103 Z2010 103) u111 111),(R u127 Z3162 127),(R u78 Z647 78)⟩,⟨Z1074,(R Z2324 u111 111),Z3774,Z1074⟩,⟨Z1390,Z2697,(R Z4031 u23 23),Z1390⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1740 98),(R u63 Z3023 63),(R u65 Z231 65)⟩,⟨(R (R u78 Z723 78) u80 80),Z2106,(R Z3224 u128 128),(R (R u78 Z723 78) u80 80)⟩,⟨Z1181,(R u112 Z2369 112),Z3860,Z1181⟩,⟨(R u96 (R u76 Z1439 76) 96),Z2768,Z4064,(R u96 (R u76 Z1439 76) 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1828 98),(R u127 Z3062 127),(R u65 Z446 65)⟩,⟨(R u82 Z909 82),Z2179,(R u127 Z3254 127),(R u82 Z909 82)⟩,⟨Z1264,Z2537,Z3964,Z1264⟩,⟨Z1499,(R u127 Z2837 127),Z4121,Z1499⟩⟩,⟨⟨(R u76 Z547 76),(R u98 Z1936 98),Z3124,(R u76 Z547 76)⟩,⟨(R u82 Z998 82),(R u112 (R u76 Z2256 76) 112),Z3488,(R u82 Z998 82)⟩,⟨Z1341,Z2630,Z3996,Z1341⟩,⟨Z1553,Z2901,Z4153,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 (R u1 Z1669 1) 34),Z2995,(R u65 Z31 65)⟩,⟨(R u78 Z652 78),(R u103 Z2043 103),(R u127 Z3166 127),(R u78 Z652 78)⟩,⟨(R u82 Z1113 82),Z2329,Z3801,(R u82 Z1113 82)⟩,⟨Z1398,Z2722,Z4039,Z1398⟩⟩,⟨⟨(R u65 Z238 65),Z1754,(R u63 Z3030 63),(R u65 Z238 65)⟩,⟨(R (R Z775 u80 80) u111 111),Z2115,(R Z3229 u128 128),(R (R Z775 u80 80) u111 111)⟩,⟨Z1212,(R u63 Z2398 63),Z3874,Z1212⟩,⟨Z1470,Z2788,Z4090,Z1470⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1838 98),Z3085,(R u65 Z452 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2200,(R u127 Z3261 127),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1277,(R u34 (R u18 Z2551 18) 34),Z3971,Z1277⟩,⟨(R u96 Z1527 96),(R u127 (R u103 Z2846 103) 127),Z4127,(R u96 Z1527 96)⟩⟩,⟨⟨Z554,(R u98 Z1948 98),(R u63 Z3128 63),Z554⟩,⟨(R u82 Z1009 82),(R u112 Z2266 112),Z3579,(R u82 Z1009 82)⟩,⟨Z1366,Z2642,Z4006,Z1366⟩,⟨(R u127 (R u96 Z1583 96) 127),(R Z2909 u128 128),Z4158,(R u127 (R u96 Z1583 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 (R u65 Z1695 65) 98),Z3004,(R u65 Z126 65)⟩,⟨Z658,Z2064,Z3196,Z658⟩,⟨Z1158,(R u112 Z2357 112),Z3828,Z1158⟩,⟨(R u96 Z1425 96),Z2747,Z4052,(R u96 Z1425 96)⟩⟩,⟨⟨Z340,Z1781,(R u127 Z3045 127),Z340⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),(R u63 Z3239 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1217 96),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3881,(R u96 Z1217 96)⟩,⟨Z1479,Z2802,Z4098,Z1479⟩⟩,⟨⟨Z531,(R u103 Z1881 103),Z3093,Z531⟩,⟨Z952,(R Z2221 u111 111),(R u63 Z3269 63),Z952⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),Z3977,(R u82 Z1316 82)⟩,⟨(R u78 Z1532 78),(R u127 (R u103 Z2852 103) 127),Z4131,(R u78 Z1532 78)⟩⟩,⟨⟨Z558,(R u103 Z1990 103),(R u63 Z3138 63),Z558⟩,⟨Z1051,Z2300,Z3641,Z1051⟩,⟨Z1371,Z2647,Z4014,Z1371⟩,⟨(R u127 Z1592 127),Z2934,Z4165,(R u127 Z1592 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z1599 127),Z2960,(R u65 Z24 65)⟩,⟨Z634,(R (R u103 Z2005 103) u111 111),(R u127 Z3153 127),Z634⟩,⟨Z1065,Z2311,Z3738,Z1065⟩,⟨Z1383,Z2665,(R Z4023 u23 23),Z1383⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1736 98),Z3017,(R Z190 u66 66)⟩,⟨(R u78 Z716 78),Z2096,Z3211,(R u78 Z716 78)⟩,⟨Z1177,Z2363,Z3837,Z1177⟩,⟨(R u96 Z1433 96),Z2753,Z4061,(R u96 Z1433 96)⟩⟩,⟨⟨(R u103 Z345 103),Z1796,(R u127 Z3056 127),(R u103 Z345 103)⟩,⟨(R u82 Z903 82),Z2170,(R u63 Z3246 63),(R u82 Z903 82)⟩,⟨Z1236,Z2499,Z3911,Z1236⟩,⟨Z1495,(R u63 Z2811 63),Z4118,Z1495⟩⟩,⟨⟨(R u76 Z544 76),Z1898,(R Z3120 u128 128),(R u76 Z544 76)⟩,⟨Z966,(R u76 Z2253 76),Z3337,Z966⟩,⟨(R u82 Z1329 82),Z2616,Z3984,(R u82 Z1329 82)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z2884,Z4148,(R u96 (R u78 Z1540 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2966,(R u65 Z28 65)⟩,⟨(R u78 Z648 78),Z2011,(R u127 Z3163 127),(R u78 Z648 78)⟩,⟨(R u82 Z1103 82),(R Z2325 u111 111),Z3784,(R u82 Z1103 82)⟩,⟨Z1392,Z2699,(R Z4033 u23 23),Z1392⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1742 98),(R u63 Z3024 63),(R u65 Z232 65)⟩,⟨Z724,Z2109,(R Z3225 u128 128),Z724⟩,⟨Z1182,(R u112 (R u78 Z2370 78) 112),Z3861,Z1182⟩,⟨Z1447,Z2781,Z4082,Z1447⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1829 98),(R u127 Z3063 127),(R u65 Z447 65)⟩,⟨(R u82 Z910 82),Z2181,(R u127 Z3256 127),(R u82 Z910 82)⟩,⟨Z1265,Z2538,Z3965,Z1265⟩,⟨Z1500,(R u127 (R u103 Z2840 103) 127),Z4122,Z1500⟩⟩,⟨⟨(R u76 Z548 76),(R u98 Z1937 98),(R u63 Z3125 63),(R u76 Z548 76)⟩,⟨(R u82 Z1000 82),(R u76 Z2258 76),Z3496,(R u82 Z1000 82)⟩,⟨Z1343,Z2633,Z3998,Z1343⟩,⟨(R u63 Z1566 63),Z2904,Z4154,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 (R u65 Z1689 65) 98),Z2997,(R u65 Z32 65)⟩,⟨(R u78 Z653 78),(R u112 (R u103 Z2045 103) 112),Z3175,(R u78 Z653 78)⟩,⟨(R u82 Z1115 82),Z2335,Z3803,(R u82 Z1115 82)⟩,⟨Z1403,Z2724,Z4040,Z1403⟩⟩,⟨⟨(R u65 Z239 65),(R u103 Z1777 103),(R u63 Z3031 63),(R u65 Z239 65)⟩,⟨(R Z776 u111 111),(R u98 Z2145 98),(R u63 Z3235 63),(R Z776 u111 111)⟩,⟨(R u96 Z1213 96),(R u63 Z2401 63),Z3875,(R u96 Z1213 96)⟩,⟨Z1473,Z2793,Z4092,Z1473⟩⟩,⟨⟨Z512,(R u98 Z1839 98),Z3086,Z512⟩,⟨Z917,(R Z2217 u111 111),(R (R u127 (R Z3263 u111 111) 127) u128 128),Z917⟩,⟨Z1282,(R u34 (R u18 Z2557 18) 34),Z3974,Z1282⟩,⟨(R u96 Z1528 96),(R u127 Z2847 127),Z4128,(R u96 Z1528 96)⟩⟩,⟨⟨Z555,(R u103 Z1985 103),(R u63 Z3135 63),Z555⟩,⟨(R u82 Z1011 82),(R u112 (R u76 Z2267 76) 112),Z3595,(R u82 Z1011 82)⟩,⟨Z1367,Z2643,Z4008,Z1367⟩,⟨(R u127 (R u96 Z1586 96) 127),(R Z2910 u128 128),Z4159,(R u127 (R u96 Z1586 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 (R Z1729 u2 2) 34),Z3010,(R u65 Z127 65)⟩,⟨Z659,Z2076,Z3198,Z659⟩,⟨Z1161,(R u112 Z2358 112),Z3829,Z1161⟩,⟨(R u96 (R u76 Z1426 76) 96),Z2748,Z4055,(R u96 (R u76 Z1426 76) 96)⟩⟩,⟨⟨(R u103 Z341 103),(R u103 Z1789 103),(R u127 Z3049 127),(R u103 Z341 103)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),(R u63 Z3240 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1223 96),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3882,(R u96 Z1223 96)⟩,⟨Z1480,Z2804,Z4100,Z1480⟩⟩,⟨⟨(R u76 Z539 76),Z1886,Z3094,(R u76 Z539 76)⟩,⟨Z960,(R Z2222 u111 111),Z3317,Z960⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),Z3978,(R u82 Z1319 82)⟩,⟨Z1533,Z2859,Z4132,Z1533⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R u103 Z1991 103),(R u63 Z3139 63),(R (R u76 Z612 76) u80 80)⟩,⟨Z1057,Z2302,Z3719,Z1057⟩,⟨Z1375,Z2652,Z4016,Z1375⟩,⟨(R u127 Z1594 127),Z2935,Z4166,(R u127 Z1594 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u96 Z1643 96),Z2961,(R u65 Z25 65)⟩,⟨(R u78 Z645 78),(R (R u103 Z2008 103) u111 111),(R u127 Z3154 127),(R u78 Z645 78)⟩,⟨Z1070,Z2312,Z3739,Z1070⟩,⟨Z1388,Z2678,(R Z4024 u23 23),Z1388⟩⟩,⟨⟨(R u65 Z221 65),(R u98 Z1737 98),Z3018,(R u65 Z221 65)⟩,⟨(R (R u78 Z719 78) u80 80),Z2102,Z3212,(R (R u78 Z719 78) u80 80)⟩,⟨Z1179,(R u112 Z2367 112),Z3858,Z1179⟩,⟨(R u96 (R u76 Z1437 76) 96),Z2755,Z4062,(R u96 (R u76 Z1437 76) 96)⟩⟩,⟨⟨(R u103 Z346 103),(R u98 Z1826 98),(R u127 Z3057 127),(R u103 Z346 103)⟩,⟨(R u82 Z906 82),Z2171,(R u63 Z3247 63),(R u82 Z906 82)⟩,⟨Z1248,Z2513,Z3962,Z1248⟩,⟨Z1496,(R u63 Z2817 63),Z4119,Z1496⟩⟩,⟨⟨(R u76 Z545 76),Z1903,(R Z3122 u128 128),(R u76 Z545 76)⟩,⟨Z967,(R u112 Z2254 112),Z3339,Z967⟩,⟨(R u82 Z1331 82),Z2619,Z3986,(R u82 Z1331 82)⟩,⟨(R u96 Z1541 96),Z2891,Z4150,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2977,(R u65 Z29 65)⟩,⟨(R u78 Z650 78),(R u112 (R u103 Z2039 103) 112),(R u127 Z3164 127),(R u78 Z650 78)⟩,⟨(R u82 Z1107 82),(R Z2326 u111 111),Z3786,(R u82 Z1107 82)⟩,⟨Z1393,Z2700,Z4034,Z1393⟩⟩,⟨⟨(R u65 Z233 65),(R u98 (R Z1745 u66 66) 98),(R u63 Z3025 63),(R u65 Z233 65)⟩,⟨(R (R Z773 u80 80) u111 111),Z2112,(R Z3226 u128 128),(R (R Z773 u80 80) u111 111)⟩,⟨Z1198,(R u112 (R u78 Z2371 78) 112),Z3862,Z1198⟩,⟨Z1453,Z2782,Z4084,Z1453⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1836 98),Z3068,(R u65 Z449 65)⟩,⟨(R u82 Z912 82),Z2193,(R u127 Z3257 127),(R u82 Z912 82)⟩,⟨Z1273,Z2539,Z3968,Z1273⟩,⟨Z1507,(R u127 Z2841 127),Z4123,Z1507⟩⟩,⟨⟨Z550,(R u98 Z1942 98),(R u63 Z3126 63),Z550⟩,⟨(R u82 Z1007 82),(R u112 Z2261 112),Z3572,(R u82 Z1007 82)⟩,⟨Z1363,Z2635,Z4002,Z1363⟩,⟨(R u63 Z1569 63),(R Z2906 u128 128),Z4155,(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R u65 Z1692 65) 98),Z2998,(R (R u65 Z34 65) u66 66)⟩,⟨Z656,(R u112 (R u103 Z2046 103) 112),Z3177,Z656⟩,⟨(R u82 Z1120 82),Z2337,Z3826,(R u82 Z1120 82)⟩,⟨(R u96 Z1421 96),Z2743,Z4043,(R u96 Z1421 96)⟩⟩,⟨⟨(R Z296 u66 66),(R u103 Z1779 103),(R u63 Z3035 63),(R Z296 u66 66)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),(R u63 Z3236 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1215,(R u112 Z2472 112),Z3876,Z1215⟩,⟨Z1474,Z2794,Z4094,Z1474⟩⟩,⟨⟨Z524,Z1852,Z3087,Z524⟩,⟨Z926,(R Z2218 u111 111),(R u63 Z3265 63),Z926⟩,⟨Z1285,(R u34 (R u18 Z2560 18) 34),Z3975,Z1285⟩,⟨(R u96 (R u78 Z1529 78) 96),(R u127 (R u103 Z2849 103) 127),Z4129,(R u96 (R u78 Z1529 78) 96)⟩⟩,⟨⟨Z556,(R u103 Z1987 103),(R u63 Z3136 63),Z556⟩,⟨Z1023,(R u112 (R u76 Z2268 76) 112),Z3596,Z1023⟩,⟨Z1369,Z2645,Z4010,Z1369⟩,⟨(R u127 (R u96 Z1588 96) 127),Z2912,Z4163,(R u127 (R u96 Z1588 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1731 98),Z3013,(R u65 Z128 65)⟩,⟨Z664,Z2091,Z3199,Z664⟩,⟨Z1162,(R u112 (R u78 Z2359 78) 112),Z3832,Z1162⟩,⟨(R u96 Z1427 96),Z2749,Z4058,(R u96 Z1427 96)⟩⟩,⟨⟨(R u103 Z342 103),(R u103 Z1790 103),(R u127 Z3050 127),(R u103 Z342 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2158 98),(R u63 Z3242 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1226 96),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3883,(R u96 Z1226 96)⟩,⟨Z1481,Z2805,Z4102,Z1481⟩⟩,⟨⟨(R u76 Z541 76),(R u103 Z1892 103),Z3096,(R u76 Z541 76)⟩,⟨Z961,Z2223,Z3318,Z961⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),Z3979,(R u82 Z1323 82)⟩,⟨(R u78 Z1534 78),Z2880,Z4142,(R u78 Z1534 78)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R u103 Z1994 103),(R u63 Z3140 63),(R (R u76 Z616 76) u80 80)⟩,⟨Z1058,Z2308,Z3722,Z1058⟩,⟨Z1376,Z2655,(R Z4017 u23 23),Z1376⟩,⟨(R u127 Z1595 127),Z2941,Z4167,(R u127 Z1595 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u96 Z1654 96) u128 128),Z2962,(R u65 Z26 65)⟩,⟨(R u78 Z646 78),(R (R u103 Z2009 103) u111 111),(R u127 Z3161 127),(R u78 Z646 78)⟩,⟨Z1072,(R Z2323 u111 111),Z3741,Z1072⟩,⟨Z1389,Z2696,(R Z4027 u23 23),Z1389⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1739 98),(R u63 Z3019 63),(R u65 Z225 65)⟩,⟨(R (R u78 Z720 78) u80 80),Z2103,Z3222,(R (R u78 Z720 78) u80 80)⟩,⟨Z1180,(R u112 (R u78 Z2368 78) 112),Z3859,Z1180⟩,⟨(R u96 Z1438 96),Z2767,Z4063,(R u96 Z1438 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1827 98),(R u127 Z3061 127),(R u65 Z443 65)⟩,⟨(R u82 Z907 82),Z2175,(R u127 Z3253 127),(R u82 Z907 82)⟩,⟨Z1262,Z2525,(R Z3963 u23 23),Z1262⟩,⟨Z1497,(R u127 Z2834 127),Z4120,Z1497⟩⟩,⟨⟨(R u76 Z546 76),(R u98 Z1932 98),(R Z3123 u128 128),(R u76 Z546 76)⟩,⟨(R u82 Z997 82),(R u112 Z2255 112),Z3341,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),Z2620,Z3992,(R u82 Z1332 82)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z2898,Z4152,(R u96 (R u78 Z1542 78) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2978,(R u65 Z30 65)⟩,⟨(R u78 Z651 78),(R u112 (R u103 Z2042 103) 112),(R u127 Z3165 127),(R u78 Z651 78)⟩,⟨(R u82 Z1109 82),(R Z2328 u111 111),Z3787,(R u82 Z1109 82)⟩,⟨Z1394,Z2721,Z4037,Z1394⟩⟩,⟨⟨(R u65 Z237 65),Z1746,(R u63 Z3029 63),(R u65 Z237 65)⟩,⟨(R (R Z774 u80 80) u111 111),Z2114,(R Z3227 u128 128),(R (R Z774 u80 80) u111 111)⟩,⟨(R u96 Z1210 96),(R u63 Z2394 63),Z3873,(R u96 Z1210 96)⟩,⟨Z1469,Z2783,Z4088,Z1469⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1837 98),Z3071,(R u65 Z450 65)⟩,⟨(R u82 Z914 82),Z2196,(R u127 Z3259 127),(R u82 Z914 82)⟩,⟨Z1274,Z2541,Z3970,Z1274⟩,⟨Z1509,(R u127 Z2843 127),Z4126,Z1509⟩⟩,⟨⟨Z551,(R u98 Z1943 98),(R u63 Z3127 63),Z551⟩,⟨(R u82 Z1008 82),(R u112 (R u76 Z2262 76) 112),Z3578,(R u82 Z1008 82)⟩,⟨Z1364,Z2641,Z4004,Z1364⟩,⟨(R u63 Z1572 63),(R Z2907 u128 128),Z4156,(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 (R u65 Z1694 65) 98),Z3003,(R u65 Z125 65)⟩,⟨Z657,(R u112 Z2051 112),Z3195,Z657⟩,⟨Z1156,(R u112 Z2356 112),Z3827,Z1156⟩,⟨(R u76 Z1423 76),Z2745,Z4047,(R u76 Z1423 76)⟩⟩,⟨⟨(R u103 Z335 103),Z1780,(R u63 Z3037 63),(R u103 Z335 103)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2151 98),(R u63 Z3238 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1216 96),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3880,(R u96 Z1216 96)⟩,⟨Z1478,Z2795,Z4096,Z1478⟩⟩,⟨⟨Z529,(R u103 Z1880 103),Z3092,Z529⟩,⟨Z948,(R Z2219 u111 111),(R u63 Z3266 63),Z948⟩,⟨Z1286,(R u98 (R u82 Z2577 82) 98),Z3976,Z1286⟩,⟨(R u96 Z1530 96),(R u127 Z2850 127),Z4130,(R u96 Z1530 96)⟩⟩,⟨⟨Z557,(R u103 Z1988 103),(R u63 Z3137 63),Z557⟩,⟨Z1043,Z2299,Z3620,Z1043⟩,⟨Z1370,Z2646,Z4012,Z1370⟩,⟨(R u127 (R u96 Z1589 96) 127),Z2933,Z4164,(R u127 (R u96 Z1589 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1732 98),Z3015,(R u65 Z129 65)⟩,⟨Z670,Z2093,Z3200,Z670⟩,⟨Z1168,Z2361,Z3833,Z1168⟩,⟨(R u76 Z1428 76),Z2750,Z4059,(R u76 Z1428 76)⟩⟩,⟨⟨Z343,(R u103 Z1791 103),(R u127 Z3051 127),Z343⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2160 98),(R u63 Z3244 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1231,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3884,Z1231⟩,⟨Z1492,Z2806,Z4114,Z1492⟩⟩,⟨⟨(R u76 Z542 76),(R u103 Z1893 103),(R Z3118 u128 128),(R u76 Z542 76)⟩,⟨Z962,Z2231,Z3328,Z962⟩,⟨(R u82 Z1325 82),Z2594,Z3980,(R u82 Z1325 82)⟩,⟨(R u96 (R u78 Z1538 78) 96),Z2881,Z4144,(R u96 (R u78 Z1538 78) 96)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R u103 Z1997 103),(R u127 Z3151 127),(R (R u76 Z617 76) u80 80)⟩,⟨Z1063,Z2309,Z3735,Z1063⟩,⟨Z1379,Z2656,(R Z4018 u23 23),Z1379⟩,⟨(R u127 Z1597 127),Z2953,(R u127 Z1597 127),(R u127 Z1597 127)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
