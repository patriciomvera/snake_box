import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2570586 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 3449251) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 6912532487) (lf 3441023) (lf 6912532487) (lf 6912532487)) (node (lf 12617908384) (lf 128655343566906) (lf 12617908384) (lf 12617908384)) (lf 68725987057693)) (node (node (lf 5301739535) (lf 3309861) (lf 5301739535) (lf 5301739535)) (node (lf 1360121175547920422) (lf 12482723868) (lf 1360121175547920422) (lf 1360121175547920422)) (node (lf 7047028807) (lf 15704342606) (lf 7047028807) (lf 7047028807)) (lf 860261)) (node (node (lf 30238650327047) (lf 3342661) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825639475) (lf 15704342558) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412365) (lf 835680) (lf 53331750412365) (lf 53331750412365)) (lf 130857723298000)) (node (node (lf 352291) (lf 3539297) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 639030) (lf 1548349) (lf 1548349)) (lf 999917878962077846) (lf 1900760))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 9663905808) (lf 1400875) (lf 1400875)) (node (lf 811075) (lf 14362894422) (lf 811075) (lf 811075)) (lf 6510338127)) (node (node (lf 43432789794823) (lf 3522863) (lf 43432789794823) (lf 43432789794823)) (node (lf 1450033) (lf 786460) (lf 1450033) (lf 1450033)) (node (lf 15638077641) (lf 14362083414) (lf 15638077641) (lf 15638077641)) (lf 13208400238713586335782)) (node (node (lf 50029859676187) (lf 3490127) (lf 50029859676187) (lf 50029859676187)) (node (lf 30239992635415) (lf 12482723875) (lf 30239992635415) (lf 30239992635415)) (node (lf 12470386349580669698066) (lf 15704342629) (lf 12470386349580669698066) (lf 12470386349580669698066)) (lf 16376553682)) (node (node (lf 1466531) (lf 3178857) (lf 1466531) (lf 1466531)) (node (lf 11658900734476825231388) (lf 827446) (lf 11658900734476825231388) (lf 11658900734476825231388)) (lf 1549287205854937160) (lf 1056831))) (node (node (node (lf 1188989886728839174) (lf 3359007) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 7181131819) (lf 9664315408) (lf 7181131819) (lf 7181131819)) (node (lf 1876169) (lf 835651) (lf 1876169) (lf 1876169)) (lf 6376054815)) (node (node (lf 10035389090457605750792) (lf 3522871) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11879653521) (lf 1015836) (lf 11879653521) (lf 11879653521)) (node (lf 58829979607051) (lf 14362312790) (lf 58829979607051) (lf 58829979607051)) (lf 1908937)) (node (node (lf 50031738740763) (lf 3211609) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1335392) (lf 1531963) (lf 1531963)) (node (lf 16443449557) (lf 15704342630) (lf 16443449557) (lf 16443449557)) (lf 16443662549)) (node (node (lf 1482921) (lf 3449251) (lf 1482921) (lf 1482921)) (node (lf 516155) (lf 1982518) (lf 516155) (lf 516155)) (lf 12765570287955625001034) (lf 1949918))) (node (node (node (lf 15944059559947) (lf 3490079) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684992683) (lf 9664512016) (lf 12684992683) (lf 12684992683)) (node (lf 1630279) (lf 14362001486) (lf 1630279) (lf 1630279)) (lf 12987084341976450695248)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (node (lf 32439284441139) (lf 14362001438) (lf 32439284441139) (lf 32439284441139)) (node (lf 15906513101) (lf 1982554) (lf 15906513101) (lf 15906513101)) (lf 15906726061)) (node (node (lf 10551960982613777399822) (lf 3318163) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11584834533905444192282) (lf 1335420) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 103367511432038939215052822) (lf 15704490090) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 7986798647)) (node (node (lf 3691323431) (lf 3416479) (lf 3691323431) (lf 3691323431)) (node (lf 516127) (lf 12482986042) (lf 516127) (lf 516127)) (lf 53332555817037) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 3473791) (lf 1384489) (lf 1384489)) (node (lf 1441952) (lf 16241868858) (lf 1441952) (lf 1441952)) (lf 1826911)) (node (node (lf 2080497675) (lf 3408175) (lf 2080497675) (lf 2080497675)) (node (lf 1360121175547920398) (lf 639004) (lf 1360121175547920398) (lf 1360121175547920398)) (node (lf 4899528713) (lf 1982542) (lf 4899528713) (lf 4899528713)) (lf 1908965)) (node (node (lf 47832447049751) (lf 3211591) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058227) (lf 1982494) (lf 12685058227) (lf 12685058227)) (node (lf 53331750412305) (lf 15704342624) (lf 53331750412305) (lf 53331750412305)) (lf 130857723297968)) (node (node (lf 417827) (lf 3309923) (lf 417827) (lf 417827)) (node (lf 33539064504349) (lf 14362001462) (lf 33539064504349) (lf 33539064504349)) (lf 1777753) (lf 14020102025498824900700))) (node (node (node (lf 873787397950750854) (lf 3293449) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 3959791659) (lf 9663922192) (lf 3959791659) (lf 3959791659)) (node (lf 1630403) (lf 786499) (lf 1630403) (lf 1630403)) (lf 6510338079)) (node (node (lf 5301854223) (lf 3178801) (lf 5301854223) (lf 5301854223)) (node (lf 3288670225) (lf 835612) (lf 3288670225) (lf 3288670225)) (node (lf 15638143177) (lf 14362124374) (lf 15638143177) (lf 15638143177)) (lf 13208400238163494748198)) (node (node (lf 50031738724379) (lf 3277139) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407855654) (lf 1597603) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 963886882651390098) (lf 1982693) (lf 963886882651390098) (lf 963886882651390098)) (lf 16376553650)) (node (node (lf 827433) (lf 3285391) (lf 827433) (lf 827433)) (node (lf 12685107381) (lf 1876022) (lf 12685107381) (lf 12685107381)) (lf 1777879) (lf 974911))) (node (node (node (lf 5033287691) (lf 3408159) (lf 5033287691) (lf 5033287691)) (node (lf 1053936882281627786) (lf 117657408552976) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1745101) (lf 1597542) (lf 1745101) (lf 1745101)) (lf 6375989279)) (node (node (lf 1812127763) (lf 3391803) (lf 1812127763) (lf 1812127763)) (node (lf 1450153) (lf 442398) (lf 1450153) (lf 1450153)) (node (lf 5436448843) (lf 786522) (lf 5436448843) (lf 5436448843)) (lf 1908905)) (node (node (lf 10403070090) (lf 3391835) (lf 10403070090) (lf 10403070090)) (node (lf 32439015923739) (lf 1335398) (lf 32439015923739) (lf 32439015923739)) (node (lf 1761367) (lf 1982566) (lf 1761367) (lf 1761367)) (lf 16443662517)) (node (node (lf 1876141) (lf 3187075) (lf 1876141) (lf 1876141)) (node (lf 4228341791) (lf 1015862) (lf 4228341791) (lf 4228341791)) (lf 12765570287955625000986) (lf 8658067553))) (node (node (node (lf 24740957921293) (lf 3522847) (lf 24740957921293) (lf 24740957921293)) (node (lf 12685025453) (lf 16241524752) (lf 12685025453) (lf 12685025453)) (node (lf 56630687948871) (lf 737358) (lf 56630687948871) (lf 56630687948871)) (lf 12987084341976450662480)) (node (node (lf 14161436819) (lf 3547567) (lf 14161436819) (lf 14161436819)) (node (lf 32439284424723) (lf 737310) (lf 32439284424723) (lf 32439284424723)) (node (lf 12322848423588720623630) (lf 1015898) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 15906480301)) (node (node (lf 10551960982613777367054) (lf 3375457) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103366643826858) (lf 12482723894) (lf 103366643826858) (lf 103366643826858)) (node (lf 122610110882003) (lf 1982588) (lf 122610110882003) (lf 122610110882003)) (lf 7986667575)) (node (node (lf 6912548903) (lf 3359103) (lf 6912548903) (lf 6912548903)) (node (lf 12685025441) (lf 12483035194) (lf 12685025441) (lf 12685025441)) (lf 68725987057755) (lf 3260675)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 2751782921) (lf 3506559) (lf 2751782921) (lf 2751782921)) (node (lf 581699) (lf 12483264570) (lf 581699) (lf 581699)) (lf 6510338139)) (node (node (lf 43432789794827) (lf 3457327) (lf 43432789794827) (lf 43432789794827)) (node (lf 1360121175547887630) (lf 14362001436) (lf 1360121175547887630) (lf 1360121175547887630)) (node (lf 5973352521) (lf 1015886) (lf 5973352521) (lf 5973352521)) (lf 1941733)) (node (node (lf 14429642899) (lf 3359055) (lf 14429642899) (lf 14429642899)) (node (lf 16443154611) (lf 1015838) (lf 16443154611) (lf 16443154611)) (node (lf 114912656949392) (lf 1982560) (lf 114912656949392) (lf 114912656949392)) (lf 130857723101360)) (node (node (lf 811043) (lf 3424615) (lf 811043) (lf 811043)) (node (lf 68723570860085) (lf 737334) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348821) (lf 14020102025498824769596))) (node (node (node (lf 2617319431) (lf 3457291) (lf 2617319431) (lf 2617319431)) (node (lf 7181017131) (lf 9664118800) (lf 7181017131) (lf 7181017131)) (node (lf 1728707) (lf 1597536) (lf 1728707) (lf 1728707)) (lf 6376087631)) (node (node (lf 1187857) (lf 3244337) (lf 1187857) (lf 1187857)) (node (lf 1369121227708629008) (lf 15704342556) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 58829979639883) (lf 14362132566) (lf 58829979639883) (lf 58829979639883)) (lf 57731273269289)) (node (node (lf 50029859659795) (lf 3424599) (lf 50029859659795) (lf 50029859659795)) (node (lf 93696104730989123407757334) (lf 14362001443) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385299) (lf 1015909) (lf 5973385299) (lf 5973385299)) (lf 16309174450)) (node (node (lf 10773348927599370633250) (lf 3482023) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 12685107373) (lf 835638) (lf 12685107373) (lf 12685107373)) (lf 1777877) (lf 1720445434319323198))) (node (node (node (lf 80396297311661228071944203) (lf 3440927) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3020251149) (lf 9664413712) (lf 3020251149) (lf 3020251149)) (node (lf 1876173) (lf 1982659) (lf 1876173) (lf 1876173)) (lf 1827030)) (node (node (lf 5570224147) (lf 3522875) (lf 5570224147) (lf 5570224147)) (node (lf 1450129) (lf 12482723870) (lf 1450129) (lf 1450129)) (node (lf 7315529805) (lf 835674) (lf 7315529805) (lf 7315529805)) (lf 1071986469458493610)) (node (node (lf 17044242358287) (lf 3490139) (lf 17044242358287) (lf 17044242358287)) (node (lf 11584834534455804051482) (lf 1982627) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 48934106488855) (lf 1015910) (lf 48934106488855) (lf 48934106488855)) (lf 1103514964915290292)) (node (node (lf 1876149) (lf 3219847) (lf 1876149) (lf 1876149)) (node (lf 516151) (lf 12482887738) (lf 516151) (lf 516151)) (lf 12765570287955624935450) (lf 3162371))) (node (node (node (lf 2080514063) (lf 3178789) (lf 2080514063) (lf 2080514063)) (node (lf 15906250925) (lf 9664692240) (lf 15906250925) (lf 15906250925)) (node (lf 98530627489893313900199942) (lf 786510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13060772240729089523746)) (node (node (lf 1237015) (lf 3178821) (lf 1237015) (lf 1237015)) (node (lf 133603213615283) (lf 786462) (lf 133603213615283) (lf 133603213615283)) (node (lf 12322848423588720590862) (lf 827488) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1067481769849749676)) (node (node (lf 1319057) (lf 3490145) (lf 1319057) (lf 1319057)) (node (lf 103366643826842) (lf 548918) (lf 103366643826842) (lf 103366643826842)) (lf 999917878962176150) (lf 1999080)) (node (node (lf 3691307015) (lf 3383707) (lf 3691307015) (lf 3691307015)) (node (lf 1540272) (lf 12483076154) (lf 1540272) (lf 1540272)) (lf 53332555816989) (lf 3293443)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 3539327) (lf 3825606697) (lf 3825606697)) (node (lf 680003) (lf 14362001475) (lf 680003) (lf 680003)) (lf 6510338135)) (node (node (lf 2080497671) (lf 3506479) (lf 2080497671) (lf 2080497671)) (node (lf 1360121175145234446) (lf 737308) (lf 1360121175145234446) (lf 1360121175145234446)) (node (lf 14564335817) (lf 14362034262) (lf 14564335817) (lf 14564335817)) (lf 2007269)) (node (node (lf 32437673631771) (lf 3457359) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443220149) (lf 1335350) (lf 16443220149) (lf 16443220149)) (node (lf 1728595) (lf 1015904) (lf 1728595) (lf 1728595)) (lf 130857454665904)) (node (node (lf 1400995) (lf 3457383) (lf 1400995) (lf 1400995)) (node (lf 68723570860061) (lf 786486) (lf 68723570860061) (lf 68723570860061)) (lf 53332287348809) (lf 1056887))) (node (node (node (lf 1543626759) (lf 3457297) (lf 1543626759) (lf 1543626759)) (node (lf 3959775243) (lf 102264245534736) (lf 3959775243) (lf 3959775243)) (node (lf 11953940565911115726914) (lf 1876163) (lf 11953940565911115726914) (lf 11953940565911115726914)) (lf 6376087583)) (node (node (lf 10035389090457605750796) (lf 3424567) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1450157) (lf 1982492) (lf 1450157) (lf 1450157)) (node (lf 58829174300683) (lf 128657222615126) (lf 58829174300683) (lf 58829174300683)) (lf 1621353596925313064)) (node (node (lf 50029859659787) (lf 3490135) (lf 50029859659787) (lf 50029859659787)) (node (lf 93696104730988573316399126) (lf 786467) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564368595) (lf 1876092) (lf 14564368595) (lf 14564368595)) (lf 2007157)) (node (node (lf 1417385) (lf 3252619) (lf 1417385) (lf 1417385)) (node (lf 103916332548268) (lf 15704342582) (lf 103916332548268) (lf 103916332548268)) (lf 1777865) (lf 1958111))) (node (node (node (lf 11476885643) (lf 3473695) (lf 11476885643) (lf 11476885643)) (node (lf 4094042157) (lf 9664462864) (lf 4094042157) (lf 4094042157)) (node (lf 1026937276964864194) (lf 1597564) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 12987084341976450695256)) (node (node (lf 5570453523) (lf 3178813) (lf 5570453523) (lf 5570453523)) (node (lf 1466419) (lf 639006) (lf 1466419) (lf 1466419)) (node (lf 14027432139) (lf 15704342618) (lf 14027432139) (lf 14027432139)) (lf 15906726093)) (node (node (lf 10551960982613777399830) (lf 3539291) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11584834534455803985946) (lf 1015843) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 103367511432038939215151174) (lf 16242262122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986798679)) (node (node (lf 1026919682631073954) (lf 3391869) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 4228309023) (lf 117660227125306) (lf 4228309023) (lf 4228309023)) (lf 12765570287405265141786) (lf 3187075))) (node (node (node (lf 43432789811215) (lf 3227941) (lf 43432789811215) (lf 43432789811215)) (node (lf 15906349229) (lf 245788) (lf 15906349229) (lf 15906349229)) (node (lf 109964519030918) (lf 835662) (lf 109964519030918) (lf 109964519030918)) (lf 827491)) (node (node (lf 30238650327059) (lf 3195205) (lf 30238650327059) (lf 30238650327059)) (node (lf 1482805) (lf 835614) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 1876064) (lf 1712209) (lf 1712209)) (lf 1958123)) (node (node (lf 319523) (lf 3514795) (lf 319523) (lf 319523)) (node (lf 102816283967642) (lf 1597494) (lf 102816283967642) (lf 102816283967642)) (lf 972895731106496662) (lf 1999064)) (node (node (lf 6912663591) (lf 3408255) (lf 6912663591) (lf 6912663591)) (node (lf 1540256) (lf 12483084346) (lf 1540256) (lf 1540256)) (lf 68725718605853) (lf 3326211)))))
set_option maxRecDepth 65536 in
private def p2570586 : Prog := (q (q (q (q (q (q (q (q (w 0x96c108c27d0421 0x82413d81ec86bb 0x96c13e827a8413 0x66c1afc1ed04f7) (w 0x99e10182668337 0x7b21b0c2070435 0x81c1434285850a 0x85a10dc21b03da)) (q (w 0x1621b1c22504da 0x244051436580a2 0xda60b581e086cf 0x922123c26d048d) (w 0xdae113824984be 0x662100c201045d 0x9e4119422f86ba 0x2a1b6c21306bb))) (q (q (w 0x7b2168c2d1061a 0x80c11242818502 0x936138824c8407 0xb1e16f82c70015) (w 0x7b4112826d0505 0x8a216fc0a5044b 0x9e413b4229840e 0x866102821886df)) (q (w 0x6621b8c16b03bd 0x1da102c20504ba 0x36a12ec34f05b2 0x91216cc0dd002e) (w 0x9e4129424584fa 0x4f4123821684fb 0xaa40248332869f 0x2941b1805a86e7)))) (q (q (q (w 0x11c155437581f2 0x16a1bbc2ff057e 0x69c0ee421b8436 0x4ac0e343798346) (w 0x5fc1994127824e 0x6d2095c2a9068e 0x6f204cc099013e 0x9cc0fa41b5834a)) (q (w 0x1b4000821d037b 0x9ce04880a6843b 0x7d60fb81f50001 0x7de11982790445) (w 0xada103c2070469 0xaf20c4c1890316 0x6260c4831d0326 0x8f2111c27104c9))) (q (q (w 0x6f60878001037a 0x8ce05c80bb0439 0x65a11ac2790425 0x9f413f423d86be) (w 0x5ec0f6817104cb 0x70a0b8c18503e6 0x8d412942718166 0x4b40248174846b)) (q (w 0x31406380da84a7 0xdee0bd817486bf 0x7b2058c0b10205 0x60411e437d84fe) (w 0xe060bd823c86ff 0x7b413b827904fd 0x90408741e383c6 0x93e12f824e8483))))) (q (q (q (q (w 0x36413bc207050d 0x8ec118427983da 0x8ee02180568463 0x7b213fc05102e9) (w 0x97c12a4383831e 0x35413b81ec84ab 0xe0c13d819884bf 0x9940b9427782f6)) (q (w 0x7c02c426583da 0x7c1a7805884f7 0x436086814a869f 0x24a0a5c1a703a9) (w 0x42c08f409380ce 0x47e0d081ae8217 0x472083c1070291 0x1940ce411d820a))) (q (q (w 0x5260c2837a80cb 0xe020cec0f70475 0x64c1a74185830a 0x62e0c582768343) (w 0x20d7c1fd0001 0x7e400041d583fe 0x60fd800083f3 0x1b200ac20d0029)) (q (w 0x88403641fb843e 0x43e11f810e80db 0x7b20fec28703d9 0x9b410741ed8506) (w 0x56136801483ff 0x43a0fcc27503f1 0x9bc0fd410f84ea 0x6135800083f7)))) (q (q (q (w 0x6ba105c2590415 0x8e40ea41af84b2 0x19e033800a83ab 0x2a034c0690015) (w 0xb54005420d85a6 0x1600280768017 0x1da003c00700ed 0xb2c03b40098012)) (q (w 0x67c084806480ef 0x1de187807680cb 0x2a0cfc3130419 0x6440ce400b862a) (w 0x6160f98184833b 0x1a20c5c1f30315 0x6d2034c007000a 0x2760e081c7013a))) (q (q (w 0x4320e0c17f04a5 0x86402b403b8076 0xf40b04057850a 0x2bc0768100821b) (w 0x5760a3815c8203 0x586024817f02e5 0x4a60e281290385 0x40a01ec03d02b9)) (q (w 0x814142415d816a 0x8160b181de82ff 0x45a106c1b1022d 0x7c20b6c16f02da) (w 0xec0e5416f837e 0x3b407e403b8392 0x83e0db811683e3 0x35a10fc04300b5)))))) (q (q (q (q (q (w 0x5440a54221840e 0x12c0b9414b83ba 0x2400382c68473 0x72211dc00505d6) (w 0x36a0a7c151029e 0xbac11d423f817a 0x2f40e981ca8477 0x1240c7805884b3)) (q (w 0x9ae09b81448093 0x1ee040807b0439 0x7c2040c2290141 0x1fc1a040a1815e) (w 0x49e093820e84db 0x6600c801b0439 0x6e010802b0515 0x6c15b801d0521))) (q (q (w 0x3e407a82b28037 0x876015821a841f 0xea136c26d05cd 0x7240a7816f02b6) (w 0x14005403b83be 0x6d2005c34b000e 0x4e60e181c70272 0x53e0bd817d0561)) (q (w 0xcea09dc12d0275 0x53e0a782a70302 0x4aa0adc0eb01fd 0x82c036412b829e) (w 0xd7c00b80dc80db 0x5d200bc0c5018e 0x5ec15d414f825a 0x7261b580a4836b)))) (q (q (q (w 0x4e40ee8151024d 0x6cc09c412783c2 0x2cc057823a8273 0x77601582e082a3) (w 0x1a2105c18f04fd 0x63412940698012 0x5860c7816084a7 0x702137c19304f5)) (q (w 0x63c1b241c1831a 0x6460c8821e831f 0x1ea037c06f0271 0x1dc034405f80be) (w 0x1ee079818e80d3 0x4f2079c0f70321 0x61c08d81430042 0xc940a1829c81ef))) (q (q (w 0xa240a182a28273 0x68c0d281c2830f 0xc9408d8354831f 0x2400280668323) (w 0x1ec02382a680cf 0x7641a941a580b2 0x2400282d0843f 0x14414f4275800e)) (q (w 0xd8c03d404b8096 0x9d213bc0f10146 0x140cf4275867e 0x2a002c0070012) (w 0x2040fe400b8012 0x67e078825e8103 0x3c401980bb019d 0x97e01583748067))))) (q (q (q (q (w 0x9ee0c4802b00b5 0x9fe17d80470551 0x7940cb81cf0409 0x79608d813c832f) (w 0x7f2083c14d020d 0x50c0bf42058442 0xa0e02081f48443 0x47a129c23504a5)) (q (w 0x47e0d481ab0242 0x8c405d8033033d 0xc9a019c0f103fa 0x39c152412180a2) (w 0x81c09080d7033f 0xcc407881f303fa 0x764196428785ee 0xa1e17182870513))) (q (q (w 0x62407880d300b1 0x98c032811e81a7 0x21c0fa81af04d2 0x34c06780cb0082) (w 0x2441668307014a 0x8a41428219011e 0xa0411181fd0462 0x62403f803301e2)) (q (w 0x472043c32903e6 0x1940d481ab035a 0x35413182430466 0xac09081af03f2) (w 0x1fc0198087004e 0xb341958307065a 0x244045808f05c6 0xa0411181fd040e)))) (q (q (q (w 0x3c419481f30312 0xca41438331033e 0xb8c14482f70312 0xfc14140278572) (w 0x1f403c82328067 0x5a201fc08b011e 0x832032c10f04a2 0x1e60e281c70376)) (q (w 0x35a043c02b00f5 0x22e048836703ee 0x652047c1270385 0xdbc0cb40cb82a6) (w 0x34e108825b0426 0x23e05981b3011d 0x86c12481550279 0xbb2087c2850336))) (q (q (w 0xaca08ec1db03ae 0x1c033411f83ba 0x1c029406780ee 0x1fc16f40078012) (w 0xb64049400983b2 0xd2c005407781b6 0xc7c0ec818a8017 0xc6c19282b705c2)) (q (w 0x36e0da82c48127 0x11401c810b02bd 0x122001c0530006 0x37a01cc17d04a6) (w 0x122003c067000e 0x7240f2404586c2 0x2f403b405380fe 0x9f4099817480cf))))))) (q (q (q (q (q (q (w 0x2f60bc837d02fe 0x712003c069000d 0xb6a06fc12904d6 0x6cc0f0410b80a2) (w 0x14e02983548243 0xb8a093c1d9057d 0x47608e832d03b2 0x4a61ac817b066d)) (q (w 0xce2099c21f05e1 0xdf413e82c30382 0xc8c1ab835b055e 0x7cc1ad41558266) (w 0x5540b4c34502bf 0x5d6023805882ab 0x5d2022c04504ad 0xc8416082ad0056))) (q (q (w 0xac0d241758602 0x62e17c831b0576 0x65e0be822f0091 0x2cc057806900ed) (w 0x19e057806700d3 0x1de0e980c30395 0x544002801b0011 0x2bc05980a900ee)) (q (w 0xde408180ff016a 0x1dc07740c382aa 0x67e08e819a82a3 0x67c09c837f030d) (w 0xdc40ef811d02c6 0x8ec0048004833f 0x2a40cf81d30166 0x17400d815101fa)))) (q (q (q (w 0x4ec0ba400586f2 0x96c1b082450316 0x24c095819904c2 0x3f404f81c5027e) (w 0x5540f78005015e 0x16061805d0036 0x2cc057807704b9 0xcea03bc10301fe)) (q (w 0xac4162801b0072 0xc941ac807700ba 0x160aa800503e6 0x4540d181450139) (w 0x3ac03340398222 0x2cc003806780ea 0x1d608083790206 0x19e075806701f9))) (q (q (w 0x63c03781f1000d 0xe4034406f83de 0x174033806f01f6 0x140aa81ef00ea) (w 0x22c02382bc800b 0x8407f82a901c2 0x40c05480b5052e 0x4bc00a402185f6)) (q (w 0x2ac03e80190466 0x29c04b80e30176 0x80c06b80d90146 0x164109821706ba) (w 0xa5c15e801b008e 0xb3c19e805d0552 0x84048831d0616 0xb9c1a1831d05f6))))) (q (q (q (q (w 0x2cc0814015800a 0x140ad810104ea 0x1140e04015802a 0xaf400d83470666) (w 0xd0c00a805d0552 0x572002c005063a 0x11c137401580ba 0x1200cc2a9057a)) (q (w 0x14c1794005841e 0x6d4110402183e6 0x86a01cc2c50516 0x43a022c28d0086) (w 0x47401c80450286 0xdc4013403982a6 0x3bc0638039008b 0x26c10780150036))) (q (q (w 0x9a01cc0ff0206 0x7cc09c83710042 0x3bc06380a90072 0x26c10780150036) (w 0xc7a010c0ff0206 0xb8419281f30012 0x40c01080278152 0x8610780150036)) (q (w 0x35c06a803f0149 0x84c10b835d0406 0xaf4154804704de 0xc7417382fb052e) (w 0x8419e82cf0616 0x38410780150036 0x8608180a901fe 0x26201cc0490515)))) (q (q (q (w 0x1260f781b901be 0x3bc06383710329 0x14e02e80fb0092 0x61c0a180390315) (w 0x6c142817f0432 0x19e09382b28073 0x61c09c80e701a5 0x694108825b0332)) (q (w 0xbe40a1819680d3 0x19c034828f0542 0x3f4013812b0072 0x8402e801b00a6) (w 0x112013c005041e 0x12407780c70322 0x2fc036403981fa 0x3404281230022))) (q (q (w 0x28c052825d012a 0x2cc057802f0062 0x7fc10180390152 0x11c02c81a1042e) (w 0xa7409c82b1058a 0xc1416b834d064a 0x6c002802703e6 0x36107802100ba)) (q (w 0x2a407e804902a1 0x35401f8345014a 0xcf41a380e701ae 0xbec173830b059e) (w 0x85c1ae82030552 0xaf400c80470426 0xc7417d82a9052e 0x8402e801b001a)))))) (q (q (q (q (q (w 0xc22002c20f000a 0x7bc047812102d6 0x3f406580eb000e 0x360f7818f03e2) (w 0x5c0d8800301b9 0xda40b580eb018a 0xde40ca800706e2 0x1400680b3015e)) (q (w 0xc1404883588007 0x3602e80b0800b 0x35a001c1830005 0x3c406c401181e2) (w 0x660c9825e802f 0x9e2004c0f50011 0x1cc03c402181e2 0xbe0c9821c804f))) (q (q (w 0x53a018c0f10409 0x3e40174039831a 0x3b4075800a805f 0xfe08c810c8017) (w 0xe61608039056d 0x1fc0ec8225014d 0x8bc13740458312 0xbba024c1890286)) (q (w 0xb9a029c35103b2 0xc92033c34103b2 0x992034c31d03e6 0x62402d406d8312) (w 0x1be0c4815680b7 0x5ca02cc18900b1 0x6240cc40738312 0x1de0c4815880eb)))) (q (q (q (w 0x4f203cc18902ed 0x62410d407d8312 0x22e0c4823c810b 0x7f2047c1890411) (w 0x62414240938312 0x26e0c481ec812b 0x15a010c1890041 0x6240cd40578312)) (q (w 0x27e0c48238813b 0x78a051c18902fd 0x62404040a58312 0x260c480088103) (w 0xc2055c1890179 0x52c09040318312 0x9a038c0710366 0x7c02d4027815e))) (q (q (w 0xfe01f807c8163 0x1d60a0817900e9 0x162010c0910041 0x5ec193407d803a) (w 0x2d60f983288167 0xc640a180b30145 0x541498329016a 0xb8c07a8331023a)) (q (w 0x53400981bc8167 0x2ac04f820b006a 0x86402c800f04aa 0x4940238057012a) (w 0x902007c0a30116 0xb12009c16502ce 0x51c037409f83e6 0x3e413d406f8236))))) (q (q (q (q (w 0x3e078800e8157 0x122022c0f50089 0xa6415581f30302 0x1261aa8377057e) (w 0x1ce039823500b1 0xadc18d805105e9 0x27e04f82bc816b 0x162007c17d001d)) (q (w 0x76417f40bb8432 0x24401840bd85b6 0x2fe08582e48063 0xd62061c0eb047d) (w 0x5402440c583e6 0x3440ec831f03d6 0xbc2024c1d90682 0x3400540c781ea))) (q (q (w 0x2a006c05d01fe 0x24178400b80e2 0x57c161801d06a6 0xd1400580fd0152) (w 0xc0a004c00d0536 0x86419c8009010e 0x4cc0b48323012a 0x1e2004c2c3018e)) (q (w 0x9540268057006a 0xfc058400b812a 0x3141a1400d803e 0xbec0f98004803f) (w 0x972002c01f0122 0xd5201ac27503e6 0xcf201fc34103e6 0x2ca026c34d03e6)))) (q (q (q (w 0xda40b181cd00de 0x33c0d98121016e 0xd04136803500d2 0x2240f481e70186) (w 0x24050824d0402 0x3dc1b480b280bb 0xd5401a80690366 0x7cc05080090186)) (q (w 0x85c123808900ba 0x7a400e805b042a 0x1fc01f401d800a 0x1be0f9829680bb) (w 0x1a2038c2590011 0x7ec11680ad0032 0x30403880350106 0x28402e80cd019e))) (q (q (w 0x23403081e903ce 0x1400e804d003e 0x1bc14e40198402 0x8540558068803b) (w 0x7cc17940198032 0x1c401a401f85ce 0x1361b480a10366 0x7c00c80430166)) (q (w 0x1a2002c09f000a 0xc1200cc09f0056 0xaa202ec2fb03e6 0x172030c2b103e6) (w 0x1840598047009a 0x5400e80f300fa 0x6405382270432 0x7c04f803f00fe)))))))) (q (q (q (q (q (w 0xe2002c00503d2 0xc5a00ac2bb0096 0x2200cc30d03e6 0x640d8811703a2) (w 0x640b681e1034e 0x74c004401d834e 0x26407e401f806a 0x6fc0578027026e)) (q (w 0x6cc13840278226 0x740db8027003e 0x6600c8005037e 0x2400c803b0009) (w 0x26001816e800b 0x1401580bb0129 0x7600280848033 0x23a00fc0050115))) (q (q (w 0x140494027800a 0xd600280948057 0x15a01cc0050135 0x1404e403b800a) (w 0x11e00280a2807f 0x202025c0050149 0x14017404d800a 0x1160028044805f)) (q (w 0x1d202bc00500d9 0x14007405d800a 0x860028020801f 0x2a018c0050061) (w 0x5ec0234005800a 0x11e02480bc8017 0x1a030c1b306d1 0x99c01c400786f2)))) (q (q (q (w 0x424082807f0356 0xb74107831103b2 0x9402780588073 0x13e107805a804b) (w 0x7202cc20f00b1 0x83c00f401d841e 0x16e1078170803f 0x9a034c20f0309)) (q (w 0x83c0154027841e 0xd610780348057 0x752000c0390001 0x83c01d406d8072) (w 0xfe107803e8077 0x12a02fc03900bd 0xe4019404b841e 0x136107804c8067))) (q (q (w 0x19202bc20f00ad 0xe400940658072 0x3e01c800e8027 0x1f201cc20f00e5) (w 0x83c002406f841e 0x661078018800b 0x2a006c20f0019 0x83c139400b841e)) (q (w 0x96107802480e7 0x1940a681610559 0x12c092813504aa 0xd24034800b006a) (w 0xcdc09480530582 0xdc40e7815306b2 0xec01e80568017 0xbc190403d8006))))) (q (q (q (q (w 0x2c197804300a6 0x32005c2c105de 0xfc1b0824902c6 0x50c001802b006a) (w 0x36020804e8007 0x5ec03481630079 0x36014800c8057 0xc14034810700b5)) (q (w 0x4c03b402982a6 0xa4059811b0086 0x34000806d0496 0x93c002805d004a) (w 0xd4096825b0432 0xbd416d8301004e 0xbf416482ff017a 0x1641b680108003))) (q (q (w 0x2e0058342800b 0x2cc14a80030169 0xe00d801d0086 0x3602a80450669) (w 0xe02380510005 0xc00c806f0521 0xe02380350432 0xd410c80ab0169)) (q (w 0x11c0488051001a 0x3c01580e8801b 0x25c056806b0636 0xcc026822b046e) (w 0x2e406480b30046 0xec0ce805900c6 0x3401080190062 0xd410c8003005a)))) (q (q (q (w 0x2fc001c091008e 0xdc098805e801b 0x80c00b814900e6 0x25c072835d04fa) (w 0xe40028213042e 0x5ec08f807b04ee 0xba400682e505e6 0x2c048800305da)) (q (w 0x1613f80038012 0xc03380190639 0x417c4003800a 0x6004800305f6) (w 0x36c00a4003857a 0xad4024803504aa 0xacc00480030002 0xe03880018002))) (q (w 0x2002c0a10001 0xdcc00c4001800e 0x58c00f82bd063a 0x40308121023a) (w 0x1812b000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2570586 : (runProg 5 (evenMask 217) (s2570586,get4 s2570586 0) p2570586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h23 h55 h57 h61 h76 h78 h79 h91 h95 h96 h103 h109 h112 h113 h115 h120 h123 h124 h125 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u92 := (R u124 (R u96 (R u76 Z1439 76) 96) 124)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u56 := (R u120 Z2859 120)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u120 Z3295 120) 124) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570586 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3333,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u23 Z936 23),Z3883,(R u23 Z936 23),(R u23 Z936 23)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z4060,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,Z2345⟩,⟨⟨(R u23 Z310 23),Z3495,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R (R u23 Z1151 23) u55 55),(R Z3945 u78 78),(R (R u23 Z1151 23) u55 55),(R (R u23 Z1151 23) u55 55)⟩,⟨(R u34 Z1802 34),(R Z4109 u103 103),(R u34 Z1802 34),(R u34 Z1802 34)⟩,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z529,Z3641,Z529,Z529⟩,⟨(R u18 Z1290 18),(R Z3976 u79 79),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2013,(R (R Z4135 u112 112) u115 115),Z2013,Z2013⟩,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z3764,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1500,(R (R Z4038 u91 91) u103 103),Z1500,Z1500⟩,(R Z2221 u123 123),(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z3896 u78 78),Z1023,Z1023⟩,⟨(R u34 (R u1 Z1669 1) 34),Z4082,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,(R u63 Z2390 63)⟩,⟨⟨Z318,Z3543,Z318,Z318⟩,⟨Z1182,(R (R Z3952 u78 78) u112 112),Z1182,Z1182⟩,⟨(R u98 Z1837 98),(R Z4115 u112 112),(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R Z2616 u55 55)⟩,⟨⟨Z622,Z3686,Z622,Z622⟩,⟨Z1355,Z3985,Z1355,Z1355⟩,⟨(R Z2088 u57 57),Z4143,(R Z2088 u57 57),(R Z2088 u57 57)⟩,(R (R (R Z2959 u113 113) u123 123) u125 125)⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z3793,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1526 u32 32),(R Z4042 u91 91),(R Z1526 u32 32),(R Z1526 u32 32)⟩,(R (R Z2247 u12 12) u60 60),(R u63 Z3236 63)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u12 12),Z3460,(R (R Z165 u2 2) u12 12),(R (R Z165 u2 2) u12 12)⟩,⟨(R u23 Z1038 23),(R Z3906 u103 103),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u98 Z1737 98),(R Z4091 u115 115),(R u98 Z1737 98),(R u98 Z1737 98)⟩,(R u63 Z2401 63)⟩,⟨⟨(R Z378 u16 16),Z3579,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1225 96),(R (R Z3960 u78 78) u126 126),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1872,(R Z4123 u126 126),Z1872,Z1872⟩,(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨Z634,Z3726,Z634,Z634⟩,⟨Z1447,(R Z4000 u112 112),Z1447,Z1447⟩,⟨(R u98 Z2157 98),(R Z4153 u115 115),(R u98 Z2157 98),(R u98 Z2157 98)⟩,(R u124 Z2994 124)⟩,⟨⟨(R u82 Z907 82),Z3861,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u63 (R u23 Z1568 23) 63),(R (R Z4047 u57 57) u91 91),(R u63 (R u23 Z1568 23) 63),(R u63 (R u23 Z1568 23) 63)⟩,(R Z2297 u61 61),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨⟨Z249,Z3465,Z249,Z249⟩,⟨(R u82 Z1107 82),(R Z3912 u115 115),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1746,(R Z4103 u103 103),Z1746,Z1746⟩,(R Z2459 u16 16)⟩,⟨⟨(R u65 Z450 65),Z3613,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1236,(R Z3970 u79 79),Z1236,Z1236⟩,⟨(R u98 Z1943 98),(R (R Z4130 u57 57) u109 109),(R u98 Z1943 98),(R u98 Z1943 98)⟩,(R u120 Z2783 120)⟩,⟨⟨(R Z748 u16 16),Z3756,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1473 u61 61),(R Z4016 u126 126),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2195,(R Z4161 u126 126),Z2195,Z2195⟩,(R u63 Z3036 63)⟩,⟨⟨(R u23 Z922 23),Z3875,(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R u63 (R u23 Z1573 23) 63),(R Z4055 u109 109),(R u63 (R u23 Z1573 23) 63),(R u63 (R u23 Z1573 23) 63)⟩,Z2331,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3335,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z3884,Z970,Z970⟩,⟨(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R Z4062 u57 57),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128)⟩,Z2382⟩,⟨⟨(R u23 Z314 23),Z3538,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨(R (R u23 Z1153 23) u55 55),(R (R Z3949 u78 78) u103 103),(R (R u23 Z1153 23) u55 55),(R (R u23 Z1153 23) u55 55)⟩,⟨(R u34 Z1803 34),(R (R Z4111 u57 57) u103 103),(R u34 Z1803 34),(R u34 Z1803 34)⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨Z531,Z3644,Z531,Z531⟩,⟨(R u82 Z1319 82),(R (R Z3978 u57 57) u79 79),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z2020,(R Z4136 u112 112),Z2020,Z2020⟩,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z3773,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1506,(R Z4039 u91 91),Z1506,Z1506⟩,Z2223,(R Z3198 u61 61)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3357,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u23 Z1025 23),(R Z3897 u79 79),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z4085 u112 112),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u63 Z2392 63)⟩,⟨⟨(R u23 Z320 23),Z3545,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1188 23),(R (R Z3955 u78 78) u115 115),(R u23 Z1188 23),(R u23 Z1188 23)⟩,⟨(R u98 Z1839 98),Z4116,(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R Z2620 u55 55)⟩,⟨⟨Z628,Z3703,Z628,Z628⟩,⟨Z1363,Z3992,Z1363,Z1363⟩,⟨(R Z2112 u109 109),(R Z4148 u57 57),(R Z2112 u109 109),(R Z2112 u109 109)⟩,(R (R (R Z2960 u113 113) u123 123) u125 125)⟩,⟨⟨(R u18 Z893 18),Z3823,(R u18 Z893 18),(R u18 Z893 18)⟩,⟨(R u96 Z1527 96),(R Z4043 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,(R u124 (R u76 Z2259 76) 124),(R u63 Z3243 63)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3462,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1072 u87 87),Z3907,(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u98 Z1739 98),(R Z4092 u115 115),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u63 Z2402 63)⟩,⟨⟨(R u1 Z417 1),Z3591,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z3964 u79 79) u91 91),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R u34 Z1906 34),(R (R Z4124 u109 109) u112 112),(R u34 Z1906 34),(R u34 Z1906 34)⟩,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨(R (R (R Z666 u78 78) u79 79) u109 109),Z3735,(R (R (R Z666 u78 78) u79 79) u109 109),(R (R (R Z666 u78 78) u79 79) u109 109)⟩,⟨Z1464,(R Z4006 u115 115),Z1464,Z1464⟩,⟨Z2170,(R (R Z4155 u57 57) u115 115),Z2170,Z2170⟩,(R u124 Z2995 124)⟩,⟨⟨(R u82 Z912 82),Z3866,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R u63 Z1569 63),(R (R Z4049 u91 91) u126 126),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R Z2299 u61 61),(R u63 Z3267 63)⟩⟩,⟨⟨⟨Z261,Z3467,Z261,Z261⟩,⟨(R u82 Z1113 82),(R Z3915 u57 57),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1763,(R (R Z4104 u103 103) u109 109),Z1763,Z1763⟩,(R Z2460 u16 16)⟩,⟨⟨(R u65 Z452 65),Z3620,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1247,(R (R Z3971 u79 79) u109 109),Z1247,Z1247⟩,⟨(R Z1982 u55 55),(R (R Z4132 u109 109) u126 126),(R Z1982 u55 55),(R Z1982 u55 55)⟩,(R u120 Z2795 120)⟩,⟨⟨(R Z749 u16 16),Z3758,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4034 u91 91),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2197,(R (R Z4166 u57 57) u126 126),Z2197,Z2197⟩,(R u63 Z3037 63)⟩,⟨⟨(R u23 Z924 23),Z3880,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u96 Z1646 96),(R Z4056 u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2332,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3337,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u18 Z973 18),Z3885,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R u34 (R u1 Z1663 1) 34),(R Z4064 u126 126),(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,(R u63 Z2385 63)⟩,⟨⟨Z315,Z3540,Z315,Z315⟩,⟨(R (R u23 Z1154 23) u55 55),(R Z3950 u78 78),(R (R u23 Z1154 23) u55 55),(R (R u23 Z1154 23) u55 55)⟩,⟨(R u34 Z1810 34),(R (R Z4113 u103 103) u126 126),(R u34 Z1810 34),(R u34 Z1810 34)⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u76 Z542 76),Z3680,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u82 Z1323 82),(R (R Z3980 u79 79) u126 126),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z2059 u103 103) u112 112),(R (R Z4138 u57 57) u112 112),(R (R Z2059 u103 103) u112 112),(R (R Z2059 u103 103) u112 112)⟩,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z3787,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1507,(R (R Z4040 u91 91) u109 109),Z1507,Z1507⟩,Z2224,(R Z3200 u61 61)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3366,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1027 23),(R Z3901 u91 91),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z4086 u112 112),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u63 Z2396 63)⟩,⟨⟨Z353,Z3547,Z353,Z353⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z3956 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z1866,(R Z4118 u115 115),Z1866,Z1866⟩,Z2657⟩,⟨⟨Z631,Z3719,Z631,Z631⟩,⟨Z1366,Z3995,Z1366,Z1366⟩,⟨(R u34 Z2119 34),(R Z4151 u126 126),(R u34 Z2119 34),(R u34 Z2119 34)⟩,(R (R (R Z2964 u113 113) u123 123) u125 125)⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z3830,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1528 96),(R (R Z4044 u91 91) u115 115),(R u96 Z1528 96),(R u96 Z1528 96)⟩,(R u124 (R u76 Z2265 76) 124),(R u63 (R (R Z3247 u55 55) u61 61) 63)⟩⟩,⟨⟨⟨Z218,Z3463,Z218,Z218⟩,⟨(R u18 Z1082 18),(R Z3908 u109 109),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u98 Z1740 98),(R Z4098 u57 57),(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R (R (R Z2430 u79 79) u103 103) u109 109) u112 112)⟩,⟨⟨(R u1 Z421 1),Z3596,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z3965 u79 79),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u34 Z1917 34),(R (R Z4127 u109 109) u115 115),(R u34 Z1917 34),(R u34 Z1917 34)⟩,(R Z2750 u125 125)⟩,⟨⟨Z735,Z3739,Z735,Z735⟩,⟨(R Z1470 u61 61),(R Z4012 u57 57),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2179,(R (R Z4157 u115 115) u126 126),Z2179,Z2179⟩,(R Z3016 u126 126)⟩,⟨⟨(R u82 Z914 82),Z3868,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u63 (R u23 Z1571 23) 63),(R Z4053 u103 103),(R u63 (R u23 Z1571 23) 63),(R u63 (R u23 Z1571 23) 63)⟩,(R Z2300 u61 61),Z3317⟩⟩,⟨⟨⟨(R u23 Z308 23),Z3488,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u82 Z1115 82),(R Z3917 u126 126),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1768,(R (R Z4105 u103 103) u112 112),Z1768,Z1768⟩,(R Z2513 u57 57)⟩,⟨⟨Z512,Z3632,Z512,Z512⟩,⟨Z1268,(R (R Z3972 u79 79) u112 112),Z1268,Z1268⟩,⟨(R Z1983 u55 55),(R Z4133 u112 112),(R Z1983 u55 55),(R Z1983 u55 55)⟩,(R Z2804 u126 126)⟩,⟨⟨(R u96 (R u76 Z820 76) 96),Z3762,(R u96 (R u76 Z820 76) 96),(R u96 (R u76 Z820 76) 96)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z4036 u91 91),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,(R Z2219 u123 123),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u23 Z934 23),Z3881,(R u23 Z934 23),(R u23 Z934 23)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z4057,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128)⟩,Z2333,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3339,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u18 Z981 18),Z3886,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z4081,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,(R u63 Z2388 63)⟩,⟨⟨(R u23 Z317 23),Z3542,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R (R u23 Z1155 23) u55 55),(R (R Z3951 u78 78) u109 109),(R (R u23 Z1155 23) u55 55),(R (R u23 Z1155 23) u55 55)⟩,⟨(R u98 Z1836 98),(R Z4114 u109 109),(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨Z621,Z3684,Z621,Z621⟩,⟨(R u82 Z1332 82),(R Z3984 u91 91),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2064,(R (R Z4140 u112 112) u126 126),Z2064,Z2064⟩,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z3789,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1510,(R (R Z4041 u91 91) u112 112),Z1510,Z1510⟩,Z2228,(R u63 Z3233 63)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3395,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u23 Z1037 23),Z3902,(R u23 Z1037 23),(R u23 Z1037 23)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z4090,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,(R u63 Z2398 63)⟩,⟨⟨(R Z377 u16 16),Z3575,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z3958 u57 57) u78 78),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z1868,Z4119,Z1868,Z1868⟩,(R (R Z2673 u56 56) u60 60)⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨Z1367,(R Z3999 u112 112),Z1367,Z1367⟩,⟨(R u98 Z2145 98),(R Z4152 u126 126),(R u98 Z2145 98),(R u98 Z2145 98)⟩,Z2965⟩,⟨⟨(R u82 Z906 82),Z3854,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R (R Z1551 u78 78) u126 126),(R Z4045 u91 91),(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,(R u124 (R u76 Z2269 76) 124),(R u127 Z3260 127)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3464,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u18 Z1087 18),(R Z3909 u112 112),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u98 (R Z1745 u66 66) 98),(R Z4102 u126 126),(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,(R Z2458 u16 16)⟩,⟨⟨(R u1 Z426 1),Z3598,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1235,(R (R Z3969 u79 79) u103 103),Z1235,Z1235⟩,⟨(R u98 Z1932 98),(R Z4128 u109 109),(R u98 Z1932 98),(R u98 Z1932 98)⟩,(R u120 Z2782 120)⟩,⟨⟨(R Z747 u16 16),Z3741,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1471 u61 61),(R Z4015 u126 126),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2191,(R Z4159 u57 57),Z2191,Z2191⟩,(R u63 Z3035 63)⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z3874,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u63 Z1572 63),Z4054,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R Z2302 u61 61),Z3318⟩⟩,⟨⟨⟨Z309,Z3491,Z309,Z309⟩,⟨(R u82 Z1120 82),(R (R Z3940 u78 78) u79 79),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1795 u103 103) u115 115),(R (R Z4108 u103 103) u115 115),(R (R Z1795 u103 103) u115 115),(R (R Z1795 u103 103) u115 115)⟩,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z524,Z3633,Z524,Z524⟩,⟨Z1288,(R (R Z3975 u79 79) u115 115),Z1288,Z1288⟩,⟨Z2011,(R Z4134 u112 112),Z2011,Z2011⟩,(R u127 (R u120 Z2834 120) 127)⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z3763,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z4037 u91 91),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,(R Z2220 u123 123),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u23 Z935 23),Z3882,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R Z4059 u115 115),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128)⟩,Z2339,Z3327⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2570586 ok2570586)
