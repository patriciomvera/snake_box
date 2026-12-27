import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2571126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 8929061900174174208146) (lf 860261) (lf 3187075)) (node (lf 3422740499) (lf 68723570860077) (lf 62129454063665) (lf 1876131)) (node (lf 1466531) (lf 128657491845258) (lf 14020088513050675216444) (lf 14362001486)) (node (lf 8633913991695816810658) (lf 1761367) (lf 3342667) (lf 8633913991695816810658))) (node (node (lf 10134560903) (lf 16443220149) (lf 127008761233574) (lf 95667175669776)) (node (lf 47832446984199) (lf 680003) (lf 133605831098546) (lf 119858445107246)) (node (lf 56628003282983) (lf 100949364644900102929465414) (lf 3326211) (lf 128657222615126)) (node (lf 26941189349391) (lf 66526963769417) (lf 3440987) (lf 26941189349391))) (node (node (lf 2885902347) (lf 100617260679318) (lf 109412288176132714901618730) (lf 1335324)) (node (lf 118209782145159) (lf 98530627489893313900199942) (lf 7986798647) (lf 12214640694)) (node (lf 6715398561535624495238) (lf 63227623530515) (lf 3244331) (lf 15704342624)) (node (lf 62125695688749) (lf 68725987057755) (lf 3457383) (lf 62125695688749))) (node (node (lf 9731956875) (lf 94905178124558541550665754) (lf 130307430383788) (lf 1015836)) (node (lf 33537319477275) (lf 13490512009) (lf 8389615723) (lf 128655343566906)) (node (lf 1400875) (lf 1089988771796639890) (lf 3391803) (lf 15435956326)) (node (lf 32439284424723) (lf 12986944728738600517712) (lf 3482023) (lf 32439284424723)))) (node (node (node (lf 1204363) (lf 3557187605) (lf 1908965) (lf 3416479)) (node (lf 5570453523) (lf 12685107381) (lf 13577312605488242360368) (lf 917539)) (node (lf 1384611) (lf 7315497035) (lf 1007711) (lf 1876046)) (node (lf 3288703019) (lf 103367511432038389123694614) (lf 3457359) (lf 3288703019))) (node (node (lf 11208351879) (lf 34638441930803) (lf 66527500754985) (lf 117657408552976)) (node (lf 1237127) (lf 11953940565911115726914) (lf 68727597867061) (lf 126455514972206)) (node (lf 56628003266567) (lf 1712209) (lf 3514795) (lf 14362312790)) (node (lf 91277957943850287122137102) (lf 1794139) (lf 3375457) (lf 91277957943850287122137102))) (node (node (lf 11476787339) (lf 1405154423445291048) (lf 129758144512170) (lf 548892)) (node (lf 118759605059720) (lf 127007083520135) (lf 66528440393785) (lf 12214730806)) (node (lf 3288670247) (lf 63228026183699) (lf 3440943) (lf 1015904)) (node (lf 62125695639569) (lf 68725987057741) (lf 3359083) (lf 62125695639569))) (node (node (lf 11745239183) (lf 103916399648939) (lf 7584210991) (lf 12215148598)) (node (lf 10335993998) (lf 15638012041) (lf 8255332443) (lf 12483264570)) (node (lf 90068884478223274941366282) (lf 7852433491) (lf 3350935) (lf 15704391786)) (node (lf 92487031319405306755432466) (lf 12986944727638820388896) (lf 3391859) (lf 92487031319405306755432466)))) (node (node (node (lf 1105927) (lf 7852171285) (lf 108203214782563847118798918) (lf 3383707)) (node (lf 12013723795) (lf 4228341807) (lf 111830139851395719213367378) (lf 1335416)) (node (lf 1482921) (lf 15906480331) (lf 974911) (lf 16241279054)) (node (lf 12684992683) (lf 118761685827734) (lf 3342675) (lf 12684992683))) (node (node (lf 13356032135) (lf 93696104730989123407855654) (lf 128108407095464) (lf 15369109520)) (node (lf 14429642887) (lf 1745101) (lf 8121147507) (lf 11677925422)) (node (lf 127005338443943) (lf 53331750412305) (lf 3522845) (lf 128657491050586)) (node (lf 97318524477583) (lf 104576584825608357357895706) (lf 3490145) (lf 97318524477583))) (node (node (lf 13624500363) (lf 12416639145) (lf 68727060930667) (lf 786460)) (node (lf 12550627475) (lf 1646665) (lf 66528306077753) (lf 12482797626)) (node (lf 11879653543) (lf 133605092925651) (lf 3162419) (lf 1876080)) (node (lf 11879702673) (lf 6510338135) (lf 3178861) (lf 11879702673))) (node (node (lf 26940249612303) (lf 103366643826858) (lf 7449927759) (lf 1335374)) (node (lf 10335993998) (lf 50033081278475) (lf 8255135803) (lf 786499)) (node (lf 129204361732267) (lf 14832804051) (lf 3227973) (lf 16241279088)) (node (lf 133603213615283) (lf 106994141352965631956762658) (lf 3309941) (lf 133603213615283)))) (node (node (node (lf 4764917767) (lf 16443154611) (lf 127008828350631) (lf 3506559)) (node (lf 14161436819) (lf 1515697) (lf 133605898215603) (lf 102266258800686)) (node (lf 1876149) (lf 44535523139655) (lf 14093861976347205419070) (lf 14362083414)) (node (lf 15906349229) (lf 53332287348809) (lf 3473751) (lf 15906349229))) (node (node (lf 1138699) (lf 100617327796375) (lf 58830516477995) (lf 133050571571216)) (node (lf 118209782145171) (lf 56630151028807) (lf 7986896999) (lf 12214452278)) (node (lf 100617059360903) (lf 62128917192721) (lf 3309861) (lf 14630748250)) (node (lf 96768768688270) (lf 120960977617050) (lf 3309923) (lf 96768768688270))) (node (node (lf 43431850270727) (lf 34638710399027) (lf 110016382146554406048989228) (lf 15704342556)) (node (lf 14698373275) (lf 7047094345) (lf 13872496543863466033208) (lf 12483035194)) (node (lf 11879653513) (lf 120410953375891) (lf 3424567) (lf 1876088)) (node (lf 32439284441139) (lf 6376054863) (lf 3375473) (lf 32439284441139))) (node (node (lf 936845489248256136) (lf 1548349) (lf 62129856913489) (lf 14631067738)) (node (lf 417827) (lf 129206375243915) (lf 68727329366109) (lf 917571)) (node (lf 129205167055019) (lf 16443449557) (lf 3227975) (lf 16241361010)) (node (lf 133602945163411) (lf 1089997568963535010) (lf 3424633) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 1482805) (lf 893029) (lf 3219847)) (node (lf 5570224147) (lf 68723570860061) (lf 13577312605488510992464) (lf 15435874339)) (node (lf 1859747) (lf 1679437) (lf 14020088513050138345532) (lf 14630469710)) (node (lf 8633859947400709554314) (lf 103367511432038939215151174) (lf 3359055) (lf 8633859947400709554314))) (node (node (lf 11208302727) (lf 16443154581) (lf 1908841) (lf 100065222246416)) (node (lf 1237139) (lf 811075) (lf 2007157) (lf 11677728814)) (node (lf 56628540153895) (lf 100949364644900102929465358) (lf 3350935) (lf 14362214486)) (node (lf 26941189316623) (lf 14564384981) (lf 3473755) (lf 26941189316623))) (node (node (lf 5033385995) (lf 1515577) (lf 130307900334283) (lf 11677319196)) (node (lf 14564139145) (lf 98531217821732469624815622) (lf 7986667575) (lf 15369420854)) (node (lf 8486285992611741450374) (lf 63228026216531) (lf 3326251) (lf 917600)) (node (lf 62125695688745) (lf 53332555816989) (lf 3506535) (lf 62125695688745))) (node (node (lf 96216999387275) (lf 94905178124558541550600218) (lf 7584211051) (lf 11677319203)) (node (lf 51131384569883) (lf 15638077641) (lf 8389615707) (lf 12483166266)) (node (lf 32438747504683) (lf 1089990970819895442) (lf 3440955) (lf 133056342933606)) (node (lf 63225878470707) (lf 12986944728738600517664) (lf 3506545) (lf 63225878470707)))) (node (node (node (lf 1335435) (lf 4094107701) (lf 1941733) (lf 3473789)) (node (lf 10403094675) (lf 12685107373) (lf 13577312604388730732592) (lf 1335408)) (node (lf 1417379) (lf 6241787981) (lf 1007679) (lf 15435874382)) (node (lf 4094042157) (lf 118211661586583) (lf 3490127) (lf 4094042157))) (node (node (lf 13355835527) (lf 34638441930775) (lf 66528037642313) (lf 119856431841296)) (node (lf 1499287) (lf 1679561) (lf 112434676543674628493180980) (lf 128654538260526)) (node (lf 88858040197222780681601030) (lf 53331750412365) (lf 3547567) (lf 14630518874)) (node (lf 91277957943849737030778894) (lf 51133398278219) (lf 3408225) (lf 91277957943849737030778894))) (node (node (lf 13624270987) (lf 12416639157) (lf 129758144315562) (lf 639004)) (node (lf 1269787) (lf 127008023044231) (lf 66528440295513) (lf 133053121708086)) (node (lf 3825606697) (lf 102157552558725185994768402) (lf 3457327) (lf 15436914790)) (node (lf 11879702701) (lf 68725987057693) (lf 3391851) (lf 11879702701))) (node (node (lf 11745222795) (lf 103916399648923) (lf 7449960551) (lf 12482723875)) (node (lf 1261718) (lf 1663051) (lf 8255332411) (lf 639043)) (node (lf 90068884532266470469812234) (lf 7852499029) (lf 3547567) (lf 133056611369066)) (node (lf 102816619602099) (lf 1859683) (lf 3424627) (lf 102816619602099)))) (node (node (node (lf 1543626759) (lf 12416622771) (lf 108203214782563847118798886) (lf 3408255)) (node (lf 14161207443) (lf 4228309039) (lf 111830139851395719213367346) (lf 1015843)) (node (lf 1876137) (lf 15906513101) (lf 909407) (lf 983118)) (node (lf 15906218155) (lf 118211594469526) (lf 3359063) (lf 15906218155))) (node (node (lf 7305658333200028598407) (lf 93696104730989123407855638) (lf 1925227) (lf 126453501706256)) (node (lf 14429905047) (lf 1876181) (lf 8121147495) (lf 11677958190)) (node (lf 100616656707719) (lf 62127843434513) (lf 3178789) (lf 14630649946)) (node (lf 96218744414351) (lf 104576584825607806998102042) (lf 3514795) (lf 96218744414351))) (node (node (lf 112711552868493) (lf 1515701) (lf 68726792478765) (lf 827420)) (node (lf 14698111123) (lf 5436416071) (lf 66527500640313) (lf 12482887738)) (node (lf 12416524455) (lf 118211795902611) (lf 3326259) (lf 16241279077)) (node (lf 11879686289) (lf 6510338127) (lf 3244397) (lf 11879686289))) (node (node (lf 44533509398537) (lf 103366643826842) (lf 7449927727) (lf 14362001443)) (node (lf 53328528777233) (lf 99740291179273090748661770) (lf 68727732084845) (lf 1876035)) (node (lf 102815948431499) (lf 16443416787) (lf 3293509) (lf 983152)) (node (lf 133602810945683) (lf 106994141370980030466244642) (lf 3252619) (lf 133602810945683)))) (node (node (node (lf 4765048839) (lf 12685090997) (lf 127558852821190) (lf 3539327)) (node (lf 116560313360530) (lf 12617973936) (lf 134156727894226) (lf 11677491246)) (node (lf 1026919682631073954) (lf 61028331806795) (lf 3162371) (lf 14362124374)) (node (lf 15906218125) (lf 66526963769431) (lf 3490135) (lf 15906218125))) (node (node (lf 1812062219) (lf 101167352135846) (lf 109412288176133265261609034) (lf 9664659472)) (node (lf 12282159239) (lf 56630687948871) (lf 7986896983) (lf 117659958689846)) (node (lf 127005875364007) (lf 1728595) (lf 3326245) (lf 827488)) (node (lf 96768768655502) (lf 120960977551514) (lf 3342691) (lf 96768768655502))) (node (node (lf 43433863553039) (lf 34638710399003) (lf 110016824868412175078228012) (lf 917532)) (node (lf 120409073868947) (lf 14027399367) (lf 13872496543862660726840) (lf 12483076154)) (node (lf 15637815465) (lf 133605092909203) (lf 3522871) (lf 1015909)) (node (lf 63225610018867) (lf 53332555800657) (lf 3408241) (lf 63225610018867))) (node (node (lf 936845489248239752) (lf 33539064504349) (lf 62129722695761) (lf 786467)) (node (lf 811043) (lf 129207314768011) (lf 68727329366077) (lf 16241279043)) (node (lf 129204361715851) (lf 14564368533) (lf 3342663) (lf 1015928)) (node (lf 133603213598867) (lf 1089999767986790562) (lf 3449251) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 3825639475) (lf 958565) (lf 3375485)) (node (lf 3422773267) (lf 68723570810909) (lf 13577312605488510992432) (lf 15436374118)) (node (lf 434221) (lf 5436448843) (lf 1007735) (lf 786510)) (node (lf 8633913990596238000266) (lf 103367511432038939215151126) (lf 3408207) (lf 8633913990596238000266))) (node (node (lf 13355786375) (lf 9002857885867424759956) (lf 66528037642343) (lf 102264245534736)) (node (lf 12282159251) (lf 630857) (lf 68727597867123) (lf 11677769774)) (node (lf 30239724199943) (lf 100949364644900102929432590) (lf 3449251) (lf 133055269191766)) (node (lf 91277957943850287122169894) (lf 14564384969) (lf 3490139) (lf 91277957943850287122169894))) (node (node (lf 5033517067) (lf 66524279136309) (lf 129207851638955) (lf 12214255644)) (node (lf 101165137297544) (lf 127008023060679) (lf 66528440393833) (lf 126456051843126)) (node (lf 8486322021408760414342) (lf 50033618214931) (lf 3359023) (lf 16241279072)) (node (lf 62125695688721) (lf 68725718605853) (lf 3178857) (lf 62125695688721))) (node (node (lf 9731956871) (lf 94905178115550791936065562) (lf 7584211047) (lf 11678277678)) (node (lf 85837127663781805736280084) (lf 15638143177) (lf 8389615675) (lf 133053390143546)) (node (lf 32438747488267) (lf 5973385299) (lf 3506491) (lf 15436021862)) (node (lf 92484965266054652776169490) (lf 12986944728738600452128) (lf 3539313) (lf 92484965266054652776169490)))) (node (node (node (lf 1335443) (lf 7852204085) (lf 2007269) (lf 3506557)) (node (lf 12013707411) (lf 103916332548268) (lf 1990771) (lf 16241279011)) (node (lf 1482915) (lf 7315628109) (lf 974959) (lf 15704342606)) (node (lf 7315267629) (lf 118761685926086) (lf 3162451) (lf 7315267629))) (node (node (lf 11208417415) (lf 30239992635415) (lf 66528037642281) (lf 9664462864)) (node (lf 1761431) (lf 1745097) (lf 134706416615636) (lf 11677859886)) (node (lf 88859811120682653817520134) (lf 53331750412361) (lf 3383707) (lf 15369715802)) (node (lf 97318524510375) (lf 104576584825608357357961290) (lf 3440993) (lf 97318524510375))) (node (node (lf 11476885643) (lf 12416639145) (lf 129207784521898) (lf 14362001436)) (node (lf 32437539397643) (lf 117661167575174) (lf 66528440295481) (lf 12214796342)) (node (lf 7046832169) (lf 102158438002440724053245970) (lf 3506479) (lf 15705350250)) (node (lf 11879702697) (lf 14832795852) (lf 3457387) (lf 11879702697))) (node (node (lf 11745222791) (lf 103916399583387) (lf 7449960527) (lf 12483584058)) (node (lf 1261710) (lf 50033081294923) (lf 8255266907) (lf 14362001475)) (node (lf 102816082665643) (lf 7852433429) (lf 3178821) (lf 15704457322)) (node (lf 133602945179827) (lf 63229100089443) (lf 3473779) (lf 133602945179827)))) (node (node (node (lf 2617368583) (lf 12685058227) (lf 108203214782563847118569510) (lf 3441023)) (node (lf 12013756563) (lf 1548473) (lf 111830139851395719213236274) (lf 1335420)) (node (lf 1482925) (lf 15906611405) (lf 909375) (lf 1015886)) (node (lf 12685025453) (lf 1777753) (lf 3408215) (lf 12685025453))) (node (node (lf 11342520455) (lf 93696104730989123407757334) (lf 59930565173291) (lf 128652524994576)) (node (lf 12282159251) (lf 125358554317000) (lf 8121147479) (lf 102266795671606)) (node (lf 127005875314855) (lf 62128917192781) (lf 3195173) (lf 133055537627226)) (node (lf 792729753094504590) (lf 120410684874907) (lf 3539297) (lf 792729753094504590))) (node (node (lf 1171471) (lf 1515689) (lf 68727060930637) (lf 1875996)) (node (lf 12550627467) (lf 7047028807) (lf 13872496543863466164312) (lf 117660227125306)) (node (lf 11342766217) (lf 133605361361107) (lf 3359031) (lf 16242221170)) (node (lf 797232803100295312) (lf 6376087639) (lf 3309933) (lf 797232803100295312))) (node (node (lf 97316511015049) (lf 103366643761306) (lf 7449731119) (lf 14362632278)) (node (lf 319523) (lf 99740291233316286277107722) (lf 68727732084829) (lf 15435874371)) (node (lf 129205167038635) (lf 14295916693) (lf 3342661) (lf 1015920)) (node (lf 102816619585683) (lf 133606435250403) (lf 3375481) (lf 102816619585683)))) (node (node (node (lf 79187223900077411688054791) (lf 16443187381) (lf 127558852821158) (lf 9663905808)) (node (lf 1237015) (lf 581699) (lf 134156727894194) (lf 11677581358)) (node (lf 1368103) (lf 61028331806791) (lf 3187075) (lf 15369683030)) (node (lf 1433647) (lf 66526426882121) (lf 3359067) (lf 1433647))) (node (node (lf 2885804043) (lf 101167352135830) (lf 109412288176133265261609002) (lf 9664692240)) (node (lf 14429642887) (lf 56630151012359) (lf 7986896951) (lf 119858981978166)) (node (lf 127005338427527) (lf 50033618231379) (lf 3211559) (lf 1876064)) (node (lf 96218677297294) (lf 120410617757850) (lf 3359079) (lf 96218677297294))) (node (node (lf 43433863536651) (lf 33539064487963) (lf 110016824881924623227781164) (lf 16241279004)) (node (lf 120409073868939) (lf 14564270279) (lf 13872496542763149099064) (lf 15369453626)) (node (lf 15637881001) (lf 133605361344659) (lf 3211577) (lf 1876092)) (node (lf 63225878454323) (lf 53332555800609) (lf 3441009) (lf 63225878454323))) (node (node (lf 1204243) (lf 68723570860085) (lf 62129722695729) (lf 1335392)) (node (lf 1368227) (lf 119860459298954) (lf 14020088513050675347548) (lf 983107)) (node (lf 129205167022219) (lf 16443482325) (lf 3162443) (lf 129205167022219)) (node (lf 6863008549520194945170) (lf 1876069) (lf 3473785) (lf 6863008549520194945170))))) (node (node (node (node (lf 1335431) (lf 4094074931) (lf 1876195) (lf 3391869)) (node (lf 5570256915) (lf 68723570745373) (lf 13577312605488510795824) (lf 15704809578)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 1007727) (lf 827470)) (node (lf 1417261) (lf 103367511432038939215052822) (lf 3440975) (lf 1417261))) (node (node (lf 10134610055) (lf 1499191) (lf 62129454243913) (lf 9664315408)) (node (lf 14429642899) (lf 696393) (lf 68727597867093) (lf 15369355310)) (node (lf 56628540203047) (lf 100949364644899552838074382) (lf 3482023) (lf 14362280022)) (node (lf 91277957943850287122169870) (lf 119311374647496) (lf 3318163) (lf 91277957943850287122169870))) (node (node (lf 10403045515) (lf 66524279136297) (lf 129758144512202) (lf 12482723868)) (node (lf 118759605059732) (lf 118210990497927) (lf 66528440393817) (lf 128655075131446)) (node (lf 1384489) (lf 63227757748243) (lf 3408175) (lf 983136)) (node (lf 62125695672337) (lf 68725987057749) (lf 3342697) (lf 62125695672337))) (node (node (lf 96216999387271) (lf 94905178124557991190806554) (lf 7584211023) (lf 12214255651)) (node (lf 10403111055) (lf 14564270217) (lf 8255332459) (lf 12483231802)) (node (lf 58827831894059) (lf 6241820755) (lf 3522875) (lf 15436054630)) (node (lf 92487031301390908245950482) (lf 12986944728738332016672) (lf 3359091) (lf 92487031301390908245950482)))) (node (node (node (lf 89070240874630) (lf 7852236853) (lf 1892455) (lf 3359103)) (node (lf 10403111059) (lf 4228341815) (lf 64329148424243) (lf 16241680498)) (node (lf 1417385) (lf 14832738507) (lf 974943) (lf 917582)) (node (lf 11879686315) (lf 118761685926038) (lf 3293523) (lf 11879686315))) (node (node (lf 13355901063) (lf 34638307581975) (lf 108807751456828358694338600) (lf 9664503824)) (node (lf 12282159239) (lf 1876169) (lf 134705476960436) (lf 133052584837166)) (node (lf 96218610196615) (lf 62128917192783) (lf 3522823) (lf 126458467762266)) (node (lf 97318524510351) (lf 104576584825608357357961242) (lf 3473761) (lf 97318524510351))) (node (node (lf 13624369291) (lf 1515703) (lf 1941613) (lf 14630469660)) (node (lf 50031738724379) (lf 126457260597382) (lf 66528306077785) (lf 12214829110)) (node (lf 7046897705) (lf 102158438020455122562727954) (lf 3522863) (lf 917605)) (node (lf 97318524493969) (lf 6510338139) (lf 3506539) (lf 97318524493969))) (node (node (lf 783705509597364358) (lf 102816351084699) (lf 7449960495) (lf 639011)) (node (lf 1228942) (lf 58829979639883) (lf 8255266875) (lf 14630469699)) (node (lf 96218878664843) (lf 14564368595) (lf 3195205) (lf 15704490090)) (node (lf 102816485367955) (lf 106993846205060452603936802) (lf 3506547) (lf 102816485367955)))) (node (node (node (lf 4764852231) (lf 12148170901) (lf 108203214782563297027211302) (lf 3473791)) (node (lf 14161240211) (lf 1548465) (lf 111830139851395168316571698) (lf 100067235512366)) (node (lf 1876141) (lf 15906480269) (lf 778303) (lf 119861129461846)) (node (lf 15906250925) (lf 53332287348821) (lf 3424599) (lf 15906250925))) (node (node (lf 900812294115631238) (lf 93696104730988573316399126) (lf 59930564976683) (lf 9664593936)) (node (lf 14429642899) (lf 1630279) (lf 8121147447) (lf 12214362166)) (node (lf 127004935774343) (lf 62128917192777) (lf 3227941) (lf 14630715482)) (node (lf 96768768688294) (lf 120960977617098) (lf 3162467) (lf 96768768688294))) (node (node (lf 43431850270731) (lf 1531963) (lf 68727060930605) (lf 15435874332)) (node (lf 14698111115) (lf 5973352521) (lf 13872496543863466164280) (lf 119859250413626)) (node (lf 15637749927) (lf 133605361377491) (lf 3408183) (lf 983141)) (node (lf 1466419) (lf 6376087631) (lf 3342701) (lf 1466419))) (node (node (lf 936845489248256140) (lf 102816283967642) (lf 62129856946281) (lf 14630469667)) (node (lf 352291) (lf 129207314784459) (lf 68727732019293) (lf 15704342595)) (node (lf 102816082649227) (lf 14832836821) (lf 3211591) (lf 16241328242)) (node (lf 133603213631667) (lf 1053968771944571042) (lf 3408249) (lf 133603213631667)))) (node (node (node (lf 9597689991) (lf 12685058197) (lf 127558852591782) (lf 10939924496)) (node (lf 47832446984211) (lf 614467) (lf 134156727763122) (lf 117659421818926)) (node (lf 30239724216359) (lf 61028197556295) (lf 3293443) (lf 126458199326806)) (node (lf 26941189349415) (lf 66526963769429) (lf 3391835) (lf 26941189349415))) (node (node (lf 5033287691) (lf 101167352037526) (lf 109412288176133265261412394) (lf 286748)) (node (lf 14429905047) (lf 56630687883271) (lf 7986798679) (lf 12214599734)) (node (lf 127005875298439) (lf 63228026200147) (lf 3326247) (lf 15435874400)) (node (lf 1450033) (lf 1810525) (lf 3424615) (lf 1450033))) (node (node (lf 43433863536647) (lf 94905178124558541550665770) (lf 130307900154029) (lf 983068)) (node (lf 981886983751221386) (lf 15638012103) (lf 8389615731) (lf 126456320278586)) (node (lf 15637749897) (lf 981902380739747986) (lf 3359035) (lf 128658296356966)) (node (lf 63225475784723) (lf 53332555735073) (lf 3457393) (lf 63225475784723))) (node (node (lf 1812127763) (lf 33539064438813) (lf 62129722499121) (lf 1876003)) (node (lf 1400995) (lf 128656552321162) (lf 14020088513050675347516) (lf 1015875)) (node (lf 6862972516324592599178) (lf 16443416725) (lf 3293515) (lf 6862972516324592599178)) (node (lf 8929043885775664726162) (lf 827491) (lf 3506553) (lf 8929043885775664726162))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1df631681c50d45 0xcbc23383d30641 0x1194233870a8eff 0xa7415184108f03) (w 0x3d407d84128f07 0x1e1e25984108f0b 0x1e263b084690d51 0x1e2423284730d59)) (q (w 0x1e2e30885bc8f13 0x1d1a3c6c5fb0a91 0x17e23c7c73f084a 0x17ec2ee47918bf6) (w 0xfd420d47938bf2 0xe961d282b48f2b 0x1aa22a2c6110a89 0x17ec2d64797884a))) (q (q (w 0x13522fcc5f90f33 0x14623cdc4250966 0x17d2296c52d0c1e 0x18442d4479d8c22) (w 0x1e86308860e8f3f 0xf9c3d1c5190b52 0x10443c585f48f4b 0x12cc23284250f36)) (q (w 0x157e308855e8f4f 0x105c3d4c5270b81 0x1e863d085f48f57 0x8c426b879d0aa9) (w 0x1ebe0ab84308f5b 0x183c3d8c6110bb1 0x128420c82408f67 0x14a42ff441983f2)))) (q (q (q (w 0x15c42f985d28f6b 0x6f222dc2a908b6 0x49c0d247b782f2 0x1eee0fb823c8f73) (w 0x196a3dec5450bb1 0x14623dfc7330786 0x23c07647c18c32 0x2c41c847c381de)) (q (w 0x13b427786d68f8b 0x12cc25a871e8f8f 0x1d9425f87268f93 0x34c1dc47c98f92) (w 0x1ac425a869e8f97 0x12d426186cc8f9b 0x1c9c25b86ba8f9f 0x12dc36247d18f9e))) (q (q (w 0x13043b247d38966 0x69a3e9c7d30d9a 0x7ec00747d582ce 0x18042a847d78202) (w 0x41c0f385330aa3 0x87610e84ae83cf 0x1f66254827d09fd 0x1f6e0e1842d0909)) (q (w 0x120c3eec7b10b79 0x11ac2288425082a 0x12c22547df8966 0x4ec20e47e18372) (w 0x1f96129811a8fc7 0x1f9e30386090b55 0x3aa3f4c0ad01dd 0x1fb634f87eb815a))))) (q (q (q (q (w 0x3ac05580ad0d75 0x1fc633a800e8fdf 0x19a43f9c06b001d 0x1fcc35947f58d2e) (w 0x16cc2d847f38d2a 0x16262f085888fef 0x15342c5c5b30b15 0x1fee29285588ff3)) (q (w 0x16a43fec6110b39 0x1b5c27186e88fff 0x159629485649003 0x1692401c6090ac1) (w 0x19e400745658aca 0x20163fe86048cf3 0x3a403c695001d 0x19b4007467d8cfa))) (q (q (w 0xaa429185748cdb 0x185428c48098a76 0x1f9612a87e48c2b 0x152a1d2c3a30749) (w 0xf44380480b8a4e 0xf6438c480d8e0a 0x2b4406c80d07a6 0x3a408c0eb101f)) (q (w 0x35c00746818d02 0x18442aa481381a6 0x1ed63da84d88aab 0x164a40ac5fb0b2d) (w 0x19a400748178c22 0x206e2f086169033 0x6a42a5c5190a96 0x153e295854e903b)))) (q (q (q (w 0x161a3dac7b50b35 0xe6c366481f902a 0x16a2410c6bf0d76 0x18243034823902e) (w 0x14a42d883e4904b 0x1acc0e5811a8a53 0x1402413c75d0d2a 0x734359482989be)) (q (w 0x19d408d4827904e 0x15b415446758e3a 0x1d7434a811a9057 0x41c291853a8d2b) (w 0x14ee03580ec8a47 0x344416c0a301d5 0x101c206849c905f 0x9cc02682709063))) (q (q (w 0x6a42a285a89067 0x19a4417800e906b 0x1ac34e46698d6a 0x3f40808240906f) (w 0x35406886789073 0x1ac078483b81b2 0x1d1a41fc0d5107b 0x3a420c6bf096e)) (q (w 0x200c2ab4843812a 0x11222abc23704c2 0x34c075484587ea 0x21263088582908f) (w 0x2136192884b8b52 0x18242cf484f87ca 0x1282428c5950b3f 0x16fc20a485387ea)))))) (q (q (q (q (q (w 0x1e342ac45258a4a 0x1b8427887308ab3 0x4ec20f478d8f8e 0x1d8c1a1872e8f8f) (w 0x215e212841490ab 0x3a42cc665001d 0x19c400748399072 0x216e1f687408ce3)) (q (w 0x126a10bc2170135 0xe3a42ec407081a 0x50a1a9c3a306a6 0x16cc30c414381fa) (w 0xa240f5827090bf 0x2940fa823c90c3 0x149e29385de814b 0x218e3b4846f0d59))) (q (q (w 0x218c23484630d55 0x1a7c1cd86b090c7 0x1d241e2872a90cb 0x18442e448678ca2) (w 0xa0c0b382628b93 0x17ae2fd85ea90d3 0xbfa2f3c6110bcd 0x21ae1dc83bd061e)) (q (w 0x21b635e81270e5d 0x136a437c5c90c09 0x15640d548718bea 0x1c141eb872a8ab3) (w 0x21d6300851a90e7 0x21de08380010a66 0x21e63a083d30e19 0x26a2f4c6090bd1)))) (q (q (q (w 0xb9c01b487b86f6 0xb9e05b80ea806f 0x1c4c43ec4a50e29 0x147428d800090ff) (w 0x147641285da8a37 0x151a440c4a50929 0xf322b0c5610c12 0xf4c388488386e2)) (q (w 0xf4c35c48858e8a 0xf4c3a448878d7e 0x3641dc48898e2a 0xf3c1e987029117) (w 0x78c133487390e6 0x159a446c5170a12 0x113c281452b8a56 0x223e04e80ea8acf))) (q (q (w 0xfe2448c127082d 0x18121fcc103080e 0x13c22648938abe 0x12c2264895809a) (w 0x17e426d48978092 0x71424443e987d2 0x160a44cc5130672 0x78c24b47b18f62)) (q (w 0x204e40983bc9137 0x14ca44ec09301d5 0x1636083858d0c02 0x173244fc0db0771) (w 0x6540dc45cd8bc2 0x5440dc41958322 0x228e0b3843e9143 0x3c22e5c6090b95))))) (q (q (q (q (w 0xf4c33848a5815a 0x1ef40d348a78cfa 0x22a606580ea8f7b 0xfa619c842507d1) (w 0x140a2bec6010af9 0x205c2ec48ab88a2 0x22be04987ca915b 0x121a458c3570779)) (q (w 0x17ec2df48b388a2 0x6e402680ec8b7f 0x22de1bb82b4916b 0x16523cec79d0b05) (w 0x5ec0de48b98c12 0x22f62e6843e9177 0x90411e81530285 0x54e05a80eb012a))) (q (q (w 0xaa400088750ad9 0x7640f0887690eb 0x426084800e90ef 0x90245fc06101d9) (w 0x158444648c183ee 0x202640481068ac3 0x230e34e83d90d3d 0x1a8a1fbc40707ed)) (q (w 0x178a462c69d07a6 0xd5c1c748c78b66 0x1f161d287c49193 0xd541dc837d0935) (w 0xe4c16e838e9197 0x233e0e881b8919b 0xc3e1de830f0771 0x1362468c1f70941)))) (q (q (q (w 0x12943d0c5190f42 0x1e8c1f148d38962 0x23562cf86128f47 0xf0446bc519075a) (w 0xbc443a48d9879e 0x36413948db85da 0xef4222827691bb 0x212c1f048df81b2)) (q (w 0x2386233832f0646 0x138423184510875 0xd1419e887491c7 0x8641108270867b) (w 0x138c1e083b090eb 0xebc3ff83e291cb 0x14842b4858091cf 0x16c2179c00105e6))) (q (q (w 0x7dc24e4581918e 0x109c19b8482918f 0x23ae1e1864291d3 0x1e662cb879907c5) (w 0xf9a476c32f0905 0xcc431048ef865a 0x16e41f9841091e3 0x146442f859a91e7)) (q (w 0x23d6309851890bf 0x8fa47bc3cb0f45 0x1e8a099c13304a2 0x182430942518782) (w 0x13f4309c5190c0e 0x1acc27183c111f3 0x15d415448fb8946 0x136412180c68aeb))))))) (q (q (q (q (q (q (w 0x13f430386090bee 0xde41bf86b30782 0x22e41c3437f8946 0xdfc27e809d0c0e) (w 0x23ec359850b0782 0x8bc1c3437f8946 0x18442e18593082e 0x8be2d885a90b66)) (q (w 0x22e620d80310839 0xfd4230810f0862 0x206c2e048fb8562 0x1e2421287870a32) (w 0x138c12845c18d5a 0x206e1d1838c84a3 0x183e307879f07c1 0xcbc24187dd0821))) (q (q (w 0x166a47ec471084a 0x23f4356459b8b66 0xfac22784bf0576 0xaec238837f0936) (w 0xdfe22783d7097e 0xdfa47fc17d0fad 0x2406358869f10ca 0x99c481c52b0c35)) (q (w 0x240435149058a32 0x1a8434e82cf1036 0x204e33288130d52 0x1a7240dc2cf0719) (w 0x1aa435186b106fe 0x1a8a480c6a106ff 0x1a7c480890790ca 0xbec42183b89203)))) (q (q (q (w 0xde41be881b1202 0x110c332849b0942 0x1e4c24148139026 0x1e24212879b0f27) (w 0x156a421c6a90d5a 0xbc1c7455b8ad6 0x24261d18901871a 0x204c484837f0d3d)) (q (w 0x2424432437f8d42 0xdfe1bf86a31026 0x18242fb879b0d59 0x128c1e084fd0c0e) (w 0x17de35984e30d62 0x1ab434e82bb11f9 0x242622784bf0d46 0x1ac2485c28304c1))) (q (q (w 0x1a7c1f586a91212 0xddc1be89010936 0xdde1bf8813076e 0x2194356832f1085) (w 0x1a8c22784a30d62 0x126c34e83791202 0xdde40983770886 0x120c1bfc58107c1)) (q (w 0x204e197869c8887 0x120a421c0a901d5 0x2426197877f0f62 0xde4486c0ad071d) (w 0x243e1bb83f50936 0x43c21882cd0835 0xac4487846107ea 0xdde1bb86a711f6))))) (q (q (q (q (w 0x188240dc9011035 0x15403881bf00ee 0x128410c84ae80e3 0x243e35388fb8936) (w 0x110c15b83950719 0x1ac2488c42511fa 0x8fa489c2bb11fa 0x12cc4884915805e)) (q (w 0xcbc1e786a90d62 0x12fc48949118d3a 0x1ab434e89110d3e 0xfac1e087890d52) (w 0xddc359844f121e 0x50e0168142921f 0x50a488c23b047a 0x50e11d823d0222))) (q (q (w 0x1a82487c90f0d45 0xc54188890f076e 0x243e3538377056a 0xf04432832f0885) (w 0x245e1fa88fa9227 0xdde3538377121e 0x1fb23ffc7ff07c9 0x17842d183af0196)) (q (w 0x244c24183810bbe 0xcec227869d065e 0x1ac421283cf06ee 0x1acc1e084e30d52) (w 0x168e35686a30f12 0xaec24188ad0705 0x2194212869d065e 0x1c419245df8d62)))) (q (q (q (w 0x17642c383e7090e 0x165c30885fb0b52 0xcbc1e883830b26 0x165e06c869880e3) (w 0xf4435687890bbd 0x1a841ab869f097e 0xcec22786a30b46 0x14622d1c6a906ee)) (q (w 0x18042b645df8f66 0x1e1a2b6c2a90b6e 0x20541c245e1884a 0x15c415445fb8b5a) (w 0x1ece40983e08ae3 0x1eca3f6c3cb0c85 0x13f430386090b56 0xf0427183cf0946))) (q (q (w 0x96c28c46078d66 0x13f41d78699098a 0x18342ce88ff0a06 0x16cc30882cb0c32) (w 0x108c2d885a90836 0x119c197844307c2 0x127404c835f0d3a 0xea4358833b0c0e)) (q (w 0x138c1fa844d079e 0x31a12dc6b30782 0x444218841b0716 0x167610e84af0446) (w 0x131c241851d09f9 0xb2c0a044c78996 0x46c20d841d03da 0x23fc0fe451d8862)))))) (q (q (q (q (q (w 0x107416581350c0f 0x182608883f50836 0xe2c165823f0c0d 0x1f9430481570842) (w 0x167424e851d0222 0x96c1ca886506b6 0xad4188845f089a 0xddc22786a70cca)) (q (w 0x96e35685a307ea 0x147620e80310599 0x181e211859d8836 0x1a74233832f0886) (w 0x21941e786ad089e 0xfd41bb825b06a2 0x108212dc8eb0b46 0x1c2304c41b0f5e))) (q (q (w 0xc4c18b869d08ce 0x1a7c3e68865056a 0x96c350835706aa 0x1ab41bb833b089e) (w 0x168c1fa8609056e 0x3ba038c6a30d4e 0x169c479425b813a 0x419e851f084e)) (q (w 0xe1c17883450026 0x164c3bf83250706 0x16cc30885c30b06 0x12fc1f085b10b52) (w 0xc4e19782bb07a2 0xc5e1c3882307c1 0xae41a2c5730551 0xfac29c87870b4e)))) (q (q (q (w 0x12a40a5849b020e 0x136c24484a3094e 0x17fc2e185e30f36 0xf8422b85b10b66) (w 0xcbc21284b30886 0x1a8417b83b686ef 0xe541bb83bf0782 0x1a8c34e88c51036)) (q (w 0x1aa435286630d36 0x1ab435382b50606 0x1a72213c6b10f12 0x1a6c43283c106ee) (w 0x1ac418186a50cc6 0x1a8c34f83d50d52 0x1a9c3568789056a 0x21941bb4573884e))) (q (q (w 0xefc351869d1186 0x15cc35082f7076e 0x1a94331869b084e 0x1a9c15a83030d52) (w 0x1acc35887890d5a 0x116e0c6845a884f 0xf822b9c5f909a9 0x29c1c7459389f2)) (q (w 0x183c28c45a3872a 0xc8c42583e48b63 0x183642683e68bf3 0xef22d2c5b30b49) (w 0x240c28c45b381ba 0xf0422a83128c1f 0x12cc2e0431388e2 0x1e743cd45c18d52))))) (q (q (q (q (w 0x115422146198efe 0x219418988fc8f0f 0x12cc35286630d36 0x1e7634f82bb0d62) (w 0x1ab23d7c28f0d31 0x1aa424686a30f3a 0x126c1f584330d3a 0x14417e479d8d66)) (q (w 0x1ab23f2c449088e 0x198c34d869d0626 0x21942fb84330d4a 0x12343ce86b30d46) (w 0x982189c69f0d52 0xcbc3c345f78c1e 0x206a1bbc42506ee 0x183e15886a7074a))) (q (q (w 0x1e9a189c313084e 0xaec1bb88fd09f2 0x198c34d869d0966 0x126c1f586a90d4a) (w 0x1ac434f86a310ca 0xdde35987890d5a 0x1a8c43286190d59 0xedc175869d0576)) (q (w 0x109c1bb84a306fa 0xc4c35086a90d62 0x2314213860f0d3e 0xdde3cf85bc8627) (w 0xdf628c88d5075d 0x1dfa213c2bb0641 0x6440bf45bd8576 0x108c26a426984d2)))) (q (q (q (w 0x1ac43e6859d10ca 0x2404048800e8c1f 0x18442fa860f071e 0x199434e877f0b06) (w 0x182415b86ad05d6 0x1a8c1bc80510d4e 0x2114250849b0946 0xc4c03883f5088e)) (q (w 0x168c47583e08c33 0x17d430782cb001e 0x1dfc2c186110b52 0x1a9c3328609056e) (w 0x128c34e86ad065e 0xbdc35088c50936 0x1a9c3518619056a 0xfd4223805105d6))) (q (q (w 0xc4e0388313108a 0x160e075804701dd 0xfda10bc08d042d 0x40410043f78206) (w 0x50607e81408403 0xfea256c40d0959 0x4040ff43fb8206 0x5fe07f817e83ff)) (q (w 0x6120c0c0ff0301 0x3fc0c1418581fe 0x51607e81448307 0x8720fec10103f9) (w 0x1034257421d881a 0x10c62048430895f 0x9a2230c40b08c1 0x3dc0b442698202)))))))) (q (q (q (q (q (q (q (w 0x12ae20284aa82d3 0xb0a2d1c4e50fb1 0xa7c17a42c3853a 0x5ae07b816a85eb) (w 0x7a2217c401085d 0x3e40f241e981f2 0x4ae07a812a83cb 0x116222ec40308b9)) (q (w 0xa841a744598806 0xd2e150834a869f 0x4b21a6c2a10699 0xa74160412d81ea) (w 0xfc607d83f08583 0xfca1f7c0fb07dd 0x29c1a943f381f6 0x183e03588ba86a7))) (q (q (w 0x2392057c0af0265 0x3e40f34133879e 0x1846272886883cf 0xbca30cc4e311b1) (w 0xa3c2ab42f3853e 0x199614f88da8aaf 0xcf2128c3cf04a1 0xf4418b433d8542)) (q (w 0x1e1e1e788e6862f 0x131a117c517045d 0x12cc1f444c78a1a 0x147e28f800087d3) (w 0x72000c5210001 0x14cc083401d8a5e 0x14be29a81068a43 0x41a299c537020d)))) (q (q (q (w 0x15bc15441078a72 0x14d630d85188553 0x14c228cc6170a31 0x15ac00e45318ad6) (w 0x14de30085b6803b 0xaa2297c6030a5d 0x17cc2bc42a98c06 0x14ce2f985328a73)) (q (w 0x15fa2b5c5f30ae1 0x169c2c7456f8b4e 0x147e2d3851e8ae3 0x14fa1a2c5a70689) (w 0x15a42a1453f8ad2 0x154e2b485528a87 0x3a000c5690001 0x43400740fd81fa))) (q (q (w 0x40e081800e821b 0x3a07fc0ff001d 0x42c00741018202 0x15a6342800e8217) (w 0x3a2bcc68f001d 0x1904007457f8d16 0x169e348800e8b1f 0x3a2dbc687001d)) (q (w 0x1c08d400f8c3e 0x2e005811a800f 0xfc2006c00d0235 0xa8c1f7411b8546) (w 0xfc615183f287df 0xfba08dc3ff0235 0xffc1f843ef87fe 0xfce20383fa87e3))))) (q (q (q (q (w 0x18421fdc4690fb5 0xf4c47043ff8522 0x180623389088be7 0x120a117c4c3045d) (w 0xb2c1af460389f2 0x109a308c0990202 0x1612213c46b05de 0x33c48546178b3e)) (q (w 0x2c00381008c37 0xb5e16b88088c3f 0x60a320c04d0305 0x1a1613b82730322) (w 0x121a343c009012e 0xdcc250468b8bbe 0x2641af468f893a 0x1e2602481828d23))) (q (q (w 0x2c006800710b1 0x1e7e19d849e8f3b 0x1a2a3d3c00501bd 0x2094280468b88a2) (w 0x16415e83248fb3 0xd2433247db88e2 0x206e30b83ac8693 0x212e1d788510709)) (q (w 0xeba428c6050a01 0x21a6280861b091e 0x1182456c44f088d 0x230e22688bb8326) (w 0x120a462c02901f9 0xd142ea47978f2e 0x194077445988b2 0x23c02788588bab)))) (q (q (q (w 0xe3c48083b70772 0x2366058885891ab 0x236e22b84551011 0x120a470c5df0905) (w 0x33c43448e588a2 0xac1c94869878a 0xb0c153834c91cf 0x21c000857b0b22)) (q (w 0xeb41d880170076 0x1a9c3ce403b8efe 0x11b417788d68f3b 0x23ce00b82c291af) (w 0xcbc23383230efe 0x240e08e841c91fb 0xcbc2d849098846 0xcec48645b188ce))) (q (q (w 0xeb2487c8d71217 0xfd419d844705d6 0x21c00049138626 0x21e02080170af6) (w 0x23f43bf83ad0762 0x10ac177843f0be6 0x113c03884430d56 0xcbc23386630d36)) (q (w 0x175e29185d691fb 0x1abc25884a511f1 0x135a48cc44f00e2 0x246e21684890296) (w 0x124c26b842507dd 0x246c08382070416 0x115c22a83450b72 0xe841cf84fd1052)))))) (q (q (q (q (q (w 0x17ac3c888250a4e 0x185447a85190b62 0xcbc23384b1094a 0x2141228232923b) (w 0x4ac332810700fe 0x104c22b82bd0292 0xfc424184890b82 0x1aa429e85b9084a)) (q (w 0x244c1d782a9068a 0x149c1d0839f05da 0x18642ad85bf0b3e 0x185447a85190b62) (w 0x119c48c832f0a6a 0x247435783130676 0x198c1e084e30d5a 0x1fe35586a50d36))) (q (q (w 0x2474042c45109f9 0x23d441283c1094a 0x1ac435984b108ce 0x1ab4352869b0cc6) (w 0xfd4162841a9233 0x120c21184250d52 0x146448785270d56 0xe4248fc32f08ce)) (q (w 0x91426b4921815a 0x52409581070952 0x109415e84130912 0x198c35286a90b82) (w 0x149c30a87910b7e 0xaf635684670a32 0xaf22e0c2ab0fc9 0xd141f583f50a7a)))) (q (q (q (w 0x115c22a87e50552 0x1fc155891f089e 0x1a6c352890f0d56 0x1fe356832f0752) (w 0x184422382f90fc9 0xe3c11e83f506a2 0x2cc12786ab0722 0x1aa434b844f08a2)) (q (w 0x1fc25984b7098e 0xea4356832f0d66 0x21941cf83a1072a 0x1fe35889190d5e) (w 0x21c19188f30641 0x17cc1d683b10efe 0x1e5435582ef087e 0x110c16882c50846))) (q (q (w 0x198c34d844f11fa 0x21e354832f08ce 0xea41fa85c11225 0xbbc01d85f2857b) (w 0x172404382bd0d56 0x16a435488490ffa 0xf8425987cd096a 0x198c34d832f0b62)) (q (w 0x1fc48c86af0d62 0x1fe25384fc8077 0x111a01dc03b0d59 0x834255408787ea) (w 0xea15ec4d509b6 0x1fb4359403b91d6 0xfc009800085f3 0x1644009c3250642))))) (q (q (q (q (w 0xe0c1c38083069e 0xad41aa83128107 0x62c27f434f8d4e 0x13e426a4355890e) (w 0xc8401f82f4887f 0xc3422d42f5864a 0xc3621284830912 0x171a22dc35711a9)) (q (w 0x16c435644ab8a46 0x14f617c87cd098f 0xf8a263c2f9098d 0xc4a2c8c5010fce) (w 0x17063538917055a 0x114424184c509f9 0x149c41285c10d56 0xcbc1f085af0b56))) (q (q (w 0x1aa428682f90d5a 0x12c435783570966 0x1a8429e86b1098e 0xf32263c6b30076) (w 0xf3618982ab055a 0x1aca29ec3571219 0x1a6c3528433123a 0x1ab417c86b10cc6)) (q (w 0x129404245c78d5e 0x171c35586b3010b 0x23d441286b10d5e 0x14f435682f908ce) (w 0xec3508865072a 0x2cc464453d898e 0x12dc25886970d5e 0x131c1ca88650a7a)))) (q (q (q (w 0xee358803b0d42 0x1aca059c2fb0775 0x131e01d86af09be 0x1c40c982ab08c1) (w 0x1c61fa8087089a 0x1084014802d01e1 0xed41a788590592 0xd7403882f705f6)) (q (w 0x1c626383f50b82 0xd3e21082df0839 0x1aca29ec5fb07c5 0xec03886ab09c2) (w 0x1a6427286b280e3 0x1e6a2e3c03b1116 0x1e44041838306d2 0x16a42d68849102e))) (q (q (w 0x17ee15d832f07c2 0x1acc27083cd0d55 0xefc2fd86ac879b 0x1c435485c70bf7) (w 0x21941d484c7091a 0xec28385050d3e 0x171e34d86630d62 0x1ab2308c221095d)) (q (w 0x16241dd82eb0b7a 0x139434c80d90b32 0x171c19d83830d66 0x1aa415d803b0a0a) (w 0x17ec432869f00e2 0x131c24680710d52 0x1ac4331869b0752 0x1a7c01d85050a0e))))))) (q (q (q (q (q (q (w 0x138c359407190ca 0xec03885c78d42 0x17ee165839080e3 0x9d4353c21503fd) (w 0x23623f2c2770f9b 0xc4c16e8393011e 0x13c2cb84ef0d56 0xd5c22d83b9076e)) (q (w 0xc4e038803b098e 0xc4c26383570799 0x1272038c0710076 0x1c42e3431383e2) (w 0x25411e403b8076 0xf3612187a080e3 0x1a1a22dc2bb0705 0x115424144c78132))) (q (q (w 0x171e17f83ba8b2f 0x1a8a343c1f70475 0xc5445d403b8076 0x5a218ac447089a) (w 0x17ea299c5330a82 0x15f4415488b817a 0x14a43e0457d85ea 0x22ee3d884868a53)) (q (w 0xa0c1f287e70a05 0xc40a047e78796 0x802464c41d0836 0x806120823f0426) (w 0x17ea46ac2f70569 0xe5c1f048d98182 0x2540ff48eb878e 0x1242479c27104ea)))) (q (q (q (w 0x106a47ec6150bd6 0xbac456490f8846 0xd2619f8348915b 0x116e25c834308b5) (w 0x12ec274847110be 0x244e0ba827090bf 0x110a48cc35d0941 0x46a48ec32f08a2)) (q (w 0xcbc17a491f8ada 0x248e19788e485eb 0x12722b6c56d07e1 0x2442348c49b0d22) (w 0x14dc290492583ee 0xa0c434492787e2 0x24a60c9817e90d3 0x24ae19c80f307c9))) (q (q (w 0x129426a847709f9 0x14b441287910962 0xf842d485ab0b5a 0x20a2496c4df0962) (w 0xb8c304492f894a 0xaa615485769263 0x48e21481230825 0x10a63e085a50761)) (q (w 0x15de1ae80db0779 0xe9e15582b1074d 0x17c2499c1fb04ed 0x16041f345f1868a) (w 0xe6c1f345818906 0xd8e1b78362926b 0x24de20d82e50c11 0x17ba2b9c57307cd))))) (q (q (q (q (w 0xd0c1c245ef8b36 0x24ee1a183829273 0x98a49ec0b501d5 0xec34e45658aca) (w 0x24fe2c585ce8077 0x12224a0c52b04c5 0x3cc2c8437f86fe 0x8a40f249438796)) (q (w 0xfbc24884930682 0x148c29085bb0aa2 0x129c46d41e591b6 0x10ac0f244918952) (w 0xa1c1428283085a 0x13f426c84d50f36 0x142c2528829010a 0x20942d485e70a22))) (q (q (w 0x7962d687910b56 0x1822143c3750135 0x24c07e437587ea 0x119c35c4551805a) (w 0x109420f86c49053 0x16bc29384890846 0xf44366882107ce 0x12824a2c6bb0d7e)) (q (w 0x112c36348df91be 0x1af24a3c44f08a2 0xcec1d583bf0772 0x1fdc191838507c2) (w 0x17642f18849102e 0x1b240e28947090e 0xcc436787cf1042 0x1af21d5c3d90702)))) (q (q (q (w 0x139427186b501b2 0x252e0e286c89293 0x19124a2c9450d91 0x1afc4a2894d81e6) (w 0x11d435f83311296 0xac35c86970c46 0xe0403680650052 0x128c24f86ca928b)) (q (w 0x25462bb86bc929f 0x2412b89450cd1 0x188c44783aa8cd3 0x1840258049008e) (w 0x19a41d5c7f51032 0x19a635f894500aa 0x1e1c4a18343129d 0x1af41e5828301e6))) (q (q (w 0x34c04a80970c8a 0x188c41683d10196 0xa4434b87f500d2 0x251428586690d6a) (w 0x1afc1c088210d9e 0xbac4a886b48cd3 0x17cc27284e30d96 0x19141e585b1125a)) (q (w 0x1f3c36686cf00aa 0xcbc1e883811042 0xeac33486bf0d92 0x1ae435f894500aa) (w 0x1b221d5c6c91052 0x21341f045f39052 0x1b241e582b7065e 0x3ac04b86450726)))))) (q (q (q (q (q (w 0x17cc02a86b9110e 0x19a61d586bb016e 0x1b3a3e7c20b020d 0x25c07546698cd2) (w 0x21361ca838f1043 0xeac35d80b70cd2 0x11c3f746698d7e 0x223e33483ab1032)) (q (w 0x178c3fb894d07cd 0x252c19884250912 0xe441ca86c90d9a 0x188c01586bb004e) (w 0x221c44786b900ca 0x24b61d585f30d7e 0x44412a809b0189 0x1b1420f82e50862))) (q (q (w 0xe4c1c8836f125a 0x9c014801f0056 0xeac35d8669111e 0xf0c15b884e8cd3) (w 0x25c32286bd0726 0xf4c2f9805501a6 0x2dc4a686b90662 0x1a431183ab0d76)) (q (w 0x19a434b806d0fea 0xe5415b860c909f 0x18361e9838f0726 0x1ad4447c17904ed) (w 0xebc17780cf0d8e 0x16a442487fd0646 0x19141e983c307ca 0xd6436586bd09d2)))) (q (q (q (w 0x183419d835b0132 0x154198894d109e 0x1a431186b90be6 0x1a5c03687f5016e) (w 0x1afc1d586bb0cd2 0x17ce01680fe8757 0x1a5c0dc81bb009a 0x1a5a334c1bf1296)) (q (w 0x213e35a8291119e 0x181429680ad0fa1 0xa0c4a38502925b 0x1a5c234892d0d9e) (w 0xf0c1d588cf0d92 0x13c4322804f110e 0x213c35a80d70d7a 0x213e1d580d5009a))) (q (q (w 0x1afa467c3f50899 0x7440dd484f909e 0x250e17786b8925b 0x188c42780a91031) (w 0xa0c281484f811e 0xeac42780ee928b 0x251e1e58644909f 0x2536215842d11b5)) (q (w 0x2534244866901dd 0x14041b682111052 0x191414187e701ca 0x1adc06980d90d6a) (w 0x32c1d586c10cce 0x16d429889490d9a 0x16ac41285af0a4e 0xce4367894707ca))))) (q (q (q (q (w 0x79a108c84f0d92 0x14040448209091e 0x396141826501ca 0x1ad40bc89430d8d) (w 0x1a5c0dc816101ca 0x6fc4a581c70392 0x14ac29883ab0d82 0xec42d588250b6a)) (q (w 0x32c10886bd075e 0xce41f285a90ffa 0x25244a3884f0d92 0x118c45940e58d9e) (w 0x1b2c19f894c838f 0x1b142808087050a 0x113c21584250922 0x199c35b84870912))) (q (q (w 0x10b40e386c70d82 0x1b3407288290912 0x16ac41285af0a4e 0x1af41d783b105d6) (w 0x16a43fe80cb0422 0x213c364833907ca 0x19143678949128e 0x1afa072c6bf110e)) (q (w 0x213c072864501e6 0x79e0be827681cb 0x3b2104c4e11155 0xef2072c3ab01ca) (w 0x85413b421181b2 0x2c40c421584ea 0x1e1a132c6c3001a 0x1c13242858786)))) (q (q (q (w 0xcfe1f5890e84cb 0xdb61bc836f0935 0x6ea1b7c0670375 0xfd41b6437980d2) (w 0x144c1e083e08757 0xeec04b83b6891f 0x35406888188a63 0x112418882fc8b6b)) (q (w 0x17c415e42fd889a 0x9963618264857b 0x1e6a2f8c1fb04e5 0x110c2d684f30f22) (w 0x1094284850707c2 0x21c1fa88c28a0f 0x19a626784fc8ccf 0x9c2360c131036d))) (q (q (w 0x1ae23c3c275012a 0x12ec49c47e7865e 0x213e06783fe9053 0x104a455c1e30925) (w 0x15441c847dd8fba 0x9c080438d871a 0x153c0d348b38122 0x71c0b387bc9187)) (q (w 0x211e05b88468f7b 0x1b440688a710e6 0x34c078490f80d6 0x2f40774939816e) (w 0x24e406b88a71287 0x22944878873101a 0xe42452c80d121e 0x244080490f86c6))))))))) (q (q (q (q (q (q (q (q (w 0x6160878184928f 0x128424d821903f9 0x114e22984fe9293 0x3b405e80d7114d) (w 0x2034439893901de 0x252e16e82ce9273 0x12824a7c393071e 0x864250495186ae)) (q (w 0x128210cc3570936 0x8661ab821903fa 0xbfa4a9c1770fc9 0x36418787d711be) (w 0x35c06988a691bf 0x4ec11f48a790e6 0x3fc07e81bc92ab 0x2f405b867892af))) (q (q (w 0x10840ab814092b3 0x904443495b8836 0x257e0eb81e312bb 0x22944b0c77d0e85) (w 0x24e440888a700ca 0x22340eb895c92c7 0x69c2a3880304ce 0x144c28b816712c6)) (q (w 0x15445286a30a12 0xa406c86d90196 0xac1c98357110a 0x24e440880e7114e) (w 0x69a133c80d10e6 0x144e28985170ac2 0x111a2b0c2831111 0xfac444c44d1252)))) (q (q (q (w 0x9842b185eb092e 0x80444381e30ac2 0xd5c44282670e82 0xac1c9833b076a) (w 0x39c36c86510052 0x36406b80d3114e 0x203449c88110196 0x2294284850f0a2e)) (q (w 0x2264387426790e6 0x107c2f684230a4e 0x11341f583f9092e 0x143c0b0816710f2) (w 0xf4c452869d0a12 0x7143874509910a 0x80407285090a26 0xed41ab888512be))) (q (q (w 0xac31383930676 0x229c36980650052 0x32c06c80d301ce 0xf44380805510e6) (w 0x99c1e988a50d3a 0xf4438080ad01d6 0x203c077826707a6 0x99e0e286248403)) (q (w 0xb02284c1e30929 0x1252154c29d0552 0x153c0d242c18bd2 0x143e0f18230892b) (w 0xb7e17282df0721 0x97a289c05b0351 0xac4a544fb89f6 0x11822b0c393071e))))) (q (q (q (q (w 0xac21045638332 0xb141c845ed8052 0x203e1998704901b 0x2d43f848118672) (w 0xbc21040bb8176 0xd841b883ba90e7 0xdc41b048798b66 0x221e093873e910b)) (q (w 0x124a446c11d0349 0xc44226489987da 0xccc24448a58892 0x16061978580914f) (w 0x1602443c8870d7d 0xcbc191458188ce 0x11242b182749253 0x14942c34563914a))) (q (q (w 0x113c45d877e8a4b 0xcbc226844905d6 0xf0c3ff83b09177 0x15e23ffc5170a16) (w 0x24e63aa800b000e 0x252e0e681cb000d 0x1b7400580070cd9 0x257e06c827692bb)) (q (w 0x1fd44b1c28f0cd9 0x3ac07680a900d6 0x1b407747f5833a 0x20624b3c0a912cb) (w 0xa3c35e496392c6 0x34c41649698dae 0x1ebe14987ae92d7 0x142c1d886170645)))) (q (q (q (w 0x6da30bc5170a2a 0x2c00380ff01fa 0x6dc02388c492db 0x344ae48c58372) (w 0x3fc080827092df 0x17043cb497181aa 0x112c19d81ff089e 0x149c0ba83af04e2)) (q (w 0x16a42d786ab0ffa 0x185c1f282eb05de 0xcbc31083c501e6 0x15403286a10c86) (w 0x3bc06580d90d3a 0x1acc35186ad01d6 0x259c054879d0d62 0x20bc28b85150a16))) (q (q (w 0x1e5e4b880ea8b83 0x1a040dc816d12d9 0x3fa073c0d501ce 0x39c13a897182ee) (w 0x5cc06a827481cf 0x1e5c073879d10b2 0x2312073c82f0b82 0x25743fa896302de)) (q (w 0x199c372416f92ce 0xfa40f2845f0dbe 0x1b841cd81710896 0xf9417582ef0daa) (w 0xcbc07986170c1a 0x1b4c31283c10c8e 0x1a44b480cb012e 0x1f0c4b580eb00aa)))))) (q (q (q (q (q (w 0x1ba40b7800d0146 0x19ac37386e30f5e 0x1b4436e86d90db6 0x394149828f01ce) (w 0x2312073c5170a2a 0x344b6416f8f0e 0x5be0b7827487d3 0x95414c829501cd)) (q (w 0x39e121824f04a6 0xbbc0e387b10645 0x117e28b85150666 0x87624e868f0439) (w 0x170617783310ffd 0x185e035806d0219 0x145419882ef0bf1 0xd3c16645f98a2e))) (q (q (w 0x1e761fa841c8f2f 0x9d210dc21b04e1 0x86a0cac16d032a 0xce4387421b8426) (w 0xf0c33047f58662 0x34433e47ff8782 0xf924b6c6d901aa 0x1ff42d485d511e2)) (q (w 0x23c628b850b075e 0x258a142c50b0509 0x9924b9c06d00d6 0x1b724aec95d051e) (w 0x9960068265051e 0x25d629185bb0235 0x253a4bbc2ef0641 0x344173494f86b6)))) (q (q (q (w 0x1a4035800e85cf 0x19441c497980da 0xc9a4bdc0bf00c2 0x145c28a850b1036) (w 0x1a8414986bc9037 0x216414988188d43 0x1a8c14986be9033 0x193c1e5873890b3)) (q (w 0x129431c497d8ffe 0x12413a497f8c7a 0x212a4c0c0d501da 0x212e28b85110a16) (w 0x260e36482930d59 0x261635d82930d3d 0x261e07688b304e5 0x1f923ccc7991051))) (q (q (w 0x28c4c4c8190092 0x262e07580ed004e 0x2404988df0aed 0x237e07580ed004e) (w 0x219428b85110a79 0xefc19d86a301e6 0x1841dd85b30c42 0x262c46f88190096)) (q (w 0x3b4013809d0c86 0x261a432c38101d6 0x12c45848df9302 0xb9c40c8989130f) (w 0x262607580ed004e 0x2614432829301c9 0x28c07448659312 0x3ac05188189313))))) (q (q (q (q (w 0x112c41285669317 0x17e41f286ab0b56 0x188434e881101e6 0x1843f987ff0c86) (w 0xa4c02a80490096 0x394076898310b2 0x1a8428b850b04f2 0x210c4c5800910ca)) (q (w 0x188a2b3c0eb11be 0x1a722fcc6210526 0x312310c6b90526 0x2a401a80c910f6) (w 0x1abc111849e8d3b 0xcec0f2809b042e 0x23c41f2839506f6 0x3cc19c80c9018a))) (q (q (w 0x3bc2fc801f0c42 0x1acc35880a90baa 0x1a9434d86630c86 0x260c42c82930ffe) (w 0x36440c86a101ca 0x159c06580d501a2 0x259c0f2c51701ce 0xbc4176833c842f)) (q (w 0x255c06a80ec8447 0x3444c442f183ca 0x40413b42f185e2 0xfa219ec06b035e) (w 0xa6c14582890212 0xcf60358681067a 0xbf407985c10b6d 0x40c14d826d0cfa)))) (q (q (q (w 0x1fca136c0cb0ce2 0x15fc17e85b708be 0x20ec13681bf035e 0x40c338833d01b2) (w 0x39c0ce89790b1e 0x20bc0f2806b00aa 0xbf20d7c21705e2 0x5e422641e582f2)) (q (w 0x9b6251879e842f 0xbc6004889d10d5 0x6ea17ec97d10cd 0x14b219ec027005a) (w 0xc2c16b437b8966 0x120c0c5814b0416 0xb5e24284ff09fa 0x117e2248051088d))) (q (q (w 0xf922b3c4690911 0x109424245c1865e 0xe0c40f83208bf3 0x1a062f584968c43) (w 0x10f2350c4e70a59 0xec23cfc8f50b96 0x114447047f385de 0x57417284308fff)) (q (w 0x20660b3843c9023 0xb9617282dd0f29 0x146242cc7f90351 0x19c4a3486589ca) (w 0x19e0dd823f0476 0x139c1f687ab0a31 0xa4406784288f57 0x219e07380c68853))))))) (q (q (q (q (q (q (w 0x1dba171c2e30861 0x1764241487b85de 0x238602481b6913b 0x11c4bd802900dd) (w 0x3bc11f89070116 0x1a5c055886701d6 0x3f234bc0e7072a 0x219c077808d00d6)) (q (w 0x2ac11f823d0272 0x1a5c073839501ca 0x1f82046c291051e 0x23840dd469782f6) (w 0x56c0ab81ba8fc3 0x238606880f090cf 0x17d2478c17910e9 0xdee3cd846506f6))) (q (q (w 0x1f523f3c7e70d91 0x2fc05d47d588de 0x2fe23388ec8177 0x20a230fc00d0c3d) (w 0x2a42ea482987aa 0x996132895c91db 0x109a474c46511d1 0x138c30d442787ae)) (q (w 0x23ae1e888ea8c37 0x48a22dc3d708b5 0x12ec49d4123896e 0x24a62338928920f) (w 0x229a2c0c3d30b01 0x13bc40c48a788ce 0x23ee42e88fa9033 0x212117c515045d)))) (q (q (q (w 0xf5c42f408589ce 0x1a76088869c90bf 0x235a178c0d305e1 0xf4c48e48d789da) (w 0x236e20188da923b 0x124249dc4011299 0x118c3ff44918806 0x1eae23587aa8fff)) (q (w 0x10a2310c3d90c41 0x11bc3de442989e2 0x21a627488688f7b 0x241a186c4650619) (w 0xf4c49443d587aa 0x17061e985c0920f 0x248a40cc46f1031 0x244a9492388da))) (q (q (w 0x1a76002869c9253 0x16c2469c4df11a5 0xf5c46b45b187a6 0x2476236891c91af) (w 0x1eaa3ffc4e10ffd 0x12ec35047ab8972 0xcc402d83248d43 0x25ba4a6c3d10576)) (q (w 0x12bc24e49538dba 0x9c473495d8d1e 0xf5425287b491cf 0x104621284108f6b) (w 0x3ba4b7c28f01c9 0xd0c1424979805a 0x25ee1df83b8850b 0x14763ca83f50a39))))) (q (q (q (q (w 0x1e9a4c1c3ed0825 0x6c09547a78006 0x1c54198863c8037 0x1874198864a8257) (w 0x93412583e89313 0x263615d84149317 0x1d9a4c7c2bb0c41 0x8224c8c7150576)) (q (w 0x23124c9c5ab104a 0xd3c2184995809a 0xadc3e34997883a 0x22cc11d47c78846) (w 0x39c3f081bb047e 0x157412448b392de 0x10943bd42498a5e 0x1c449e452f8ece))) (q (q (w 0x1ac45a4071816a 0x2d403880fc816b 0x25bc45980e70272 0x22ce24c83f88abb) (w 0x1ab404685170f65 0x190a3d9c2910aba 0x10ac24885030506 0x1e4426d84d9085a)) (q (w 0x1ecc2d585ad104a 0x1ab404685110a16 0x1fb4358869b0cc6 0x1acc148855d0d46) (w 0x1a8a3d9c2910aba 0x83412448b59026 0x115c24484d50296 0xa3c28a85110886)))) (q (q (q (w 0x149c35886a50cc6 0xf842d687910b5e 0x1acc3f686ad116a 0xa443d986a30a2e) (w 0xa6a106c08d0aba 0x1344280824984f2 0xf842d58825041a 0x1acc35187ed116a)) (q (w 0x1ab435887b30486 0xa4428b850b0aba 0x63c0bf420d811a 0x1abc422808700a2) (w 0x148429b83ef0926 0x140435582590416 0x144428581c708ae 0xa44352866304ae))) (q (q (w 0x1454243844f081e 0x1aca0c7c20d037e 0x179c412818f0522 0x16bc293842d09a2) (w 0x145c1f085ab0b52 0x1244359418f811a 0x16b43c8851109b2 0xf842d78527090e)) (q (w 0x6fc28a808d0a2e 0xa4434d8663041a 0x63e216842b031e 0x1ac212cc4ab085d) (w 0x22d417c8291031e 0x1ab414886a30522 0x22d4244418f8522 0xa4410681bf0a2a)))))) (q (q (q (q (q (w 0xbe41f0418f831e 0x22d40c785e30fee 0xa4404685170d5a 0xdfa0c7c2910d46) (w 0x6fc04685170a2a 0x1acc35187ed041a 0x63c35486b1084a 0x1ab440982910d5a)) (q (w 0x18b2046c2910d46 0xa0c497418f901e 0x11244528460851f 0x1d8c21287768523) (w 0xdfe006895685f3 0x72c0e6894b0016 0x2c00685a68957 0x1082285c759000e))) (q (q (w 0x35c07645218f2e 0x3ba2d5c06b0abb 0x25bc14c823f0362 0x25bc055808d041a) (w 0x1c942528728811b 0xa2c14483e8841b 0x218432082728b5b 0x8722d7c289022a)) (q (w 0x4d41fb464183ee 0x198e0fb868712ba 0x1d643aa84a50eb9 0x2c00681028d4b) (w 0x187a354c407000e 0x12943b841eb83d6 0xf1439b46ab8eea 0x109426b46ad8cbe)))) (q (q (q (w 0x1ace1ab89008d63 0x24aa3aec9930b81 0xbec2d947638a2e 0x1ece0fb82708f2f) (w 0x7ac488813f0475 0xe4c16e88b683d7 0x9c11f42dd871e 0x65c22447ed8052)) (q (w 0xcec4bd41978522 0x137c309892e901f 0xebc13685008c27 0x1f0429685a50c0a) (w 0x12c4309426d89c6 0x204e0e686c08c27 0x20a45ac0db1189 0x14b442840838576))) (q (q (w 0x1244280485189c6 0x176430283a1017e 0x204a45bc52d0b62 0xe7426a491182f2) (w 0x8ca1cec8db1276 0x144458423383c6 0x12c1de404d809a 0x2c00385b69163)) (q (w 0x3fa495c74d001a 0x257249ec00d000e 0x19c2126c24d0d52 0x1c24006800b000e) (w 0x1c2c09386b892df 0xec046869892f7 0x1c14177872a8d33 0x23414986b49327))))) (q (q (q (q (w 0x266e02d87109333 0x2c00680070cf9 0x163c079800e933b 0x143e046850e933f) (w 0x3a4bbc46d12ed 0x1cf44ce400f8016 0x340038568933b 0x24e24d0c74b0016)) (q (w 0x1fe41914939801a 0x125429a47f9834e 0x1b340938764892b 0xc3c16e83b89347) (w 0x23443242dd86ae 0x2696121829a90cb 0xe3a2fbc08d0bed 0x22cc13b49a7928e))) (q (q (w 0x16cc06e817d089a 0x9340ba87b28b67 0x692125c2950496 0x364421424d82c2) (w 0x9c414b88c49087 0x8da459c179111e 0x115c27f41e183c2 0x12742dd84a30a46)) (q (w 0x5a24d4c3eb07e2 0x23412f82610082 0x14261a1850882d3 0x26ae23a846f0e19) (w 0x1b4a4d6c4511031 0xc924d7c08d035e 0x1a2a4d8c2bb08e2 0x15941d849b38666)))) (q (q (q (w 0x1dc314456589e2 0x16bc331892480ef 0x261436a864103ee 0x2572492c19d011a) (w 0x1c820a1c21d0286 0xfac0b08439089a 0xcbc380443985d6 0x1c624dbc723136b)) (q (w 0x159c4dcc701065e 0x11cc0d285450bb2 0x1aec093819d130a 0x1eb24ddc727084a) (w 0x1ca44ae84a903ae 0x7042918203048a 0x1c6c21289bb0386 0x49c0ce89850ce6))) (q (q (w 0x1eb639386bb0982 0x3bc03081531071 0x50a0a9c0ab11da 0x139439286d503ee) (w 0xc4a0a1c72909be 0x139439286d511e2 0x12a4493431389be 0x140c0c688f1894a)) (q (w 0xa43f849278a02 0x6dc0dc82fb1377 0x25740bc81fb089a 0xc4c39287170daa) (w 0x1ca426f84e309ca 0x26f61e383448627 0xc4c36a8179032d 0x237c075431389ca)))))))) (q (q (q (q (q (q (q (w 0x8fc4dd80ee91bf 0x260605280ab1302 0x5d43f880af03d5 0x29438e844908be) (w 0x7ae4db8488815f 0x149c38c8727084a 0x80420787c90a32 0x165a4ddc72308ca)) (q (w 0x12942b64597866a 0x136c26b839f0742 0x26fe1e5864c8adb 0x23d44128673124e) (w 0x149c2cb856d0296 0x80430a87910a32 0x109438c872908ca 0x103c3e487270e46))) (q (q (w 0x27064dd86ed0e36 0xdec1cf83a10689 0x82c0c5810711e2 0x165c2b6814b1382) (w 0x185429387911376 0x19cc38d86ed0a32 0x1094232840f0f92 0x1c6410087270e46)) (q (w 0xc4c39449bb8e52 0xf442489068627 0x1c04241816b0bb2 0x1124148844f030e) (w 0x50c3d681610872 0x26dc2a183130d3e 0x139439283f10b76 0x1c6439489bb09be)))) (q (q (q (w 0x1194390840f07d6 0x1eb63938723084a 0xa440cb819902dd 0x1c624ddc1790892) (w 0x231c10649c183d6 0x9ac4c049c38946 0x90c055823d01d6 0x109420787c909ae)) (q (w 0x54c31449c58e4e 0x17f429389c1038a 0x1a7c4c289c3138a 0x1094232840f1376) (w 0x1eb404686d50e4e 0x54e1f587210e46 0x5243d6c2310d75 0x75c14d8107049e))) (q (q (w 0x82424e82790316 0xf6c25184a9068a 0x1bb426d84d7073e 0xcdc39386730e36) (w 0x1c6410087ff066a 0x26d43ff43db837e 0x1f2439482010e32 0x1c9c2128153081e)) (q (w 0x24660fd891889b7 0x6ba26dc4db0e45 0x21d24c2c4d71386 0x1eec4ae855102ee) (w 0x231c0fb88d10d0e 0x23436a8243035e 0x1b544c28726938f 0x2fc3804985811a))))) (q (q (q (q (w 0x26142fe85271393 0x114434f8425138e 0x1c6439489250e46 0x10cc1f6872509b6) (w 0xfac3e4872702a6 0xf40b54153881e 0xf241e38574807b 0x61c0b0829082d7)) (q (w 0x5a60b4825f09b7 0x6a2492c2fb0899 0x8ea01ec1a5007a 0x5f443a421d843a) (w 0x1eec343895d0aa2 0x190446381f711a2 0x21d61d088ee8c83 0x19d2477c3c91379))) (q (q (w 0x113c22f498583da 0x58408a8290937b 0x75c04c825f03fa 0x1c924e3c49d0936) (w 0x1c9c3e884b10c82 0x1fc40fc821c9397 0x10843f081bb0056 0x54c38f83eb0276)) (q (w 0xdac252891e843b 0x13fc24282d90616 0x118c22881c70412 0x12a44ba42d989c2) (w 0x1f840c2491f894a 0x4b20c2c997036e 0x560d281a7002a 0x832096c9090349)))) (q (q (q (w 0x265c26b81cd043a 0xfac3f1813b0846 0x242639381530e3e 0x25d62b683350915) (w 0x273620e8867132d 0x14b44e7c4670e01 0x1ca427287230402 0x25d422a856c93a3)) (q (w 0x19a633483e092eb 0x11e423b89d391de 0xfbc2dc89750856 0xa04291447788c6) (w 0x75c0ec87251352 0x107408e82310a1e 0x25d42dd8423085a 0x1c7c1f5867307de))) (q (q (w 0x181423b85350ab6 0x27442d485d90bea 0x54c38c87230e4e 0x1ca427286ed0e36) (w 0x26d40e341d98402 0x242435d81d908f3 0x1c644e885d90bea 0x23e24eac7290e46)) (q (w 0x58c224891f089e 0x23bc29f801502c2 0x16e42dd842b085a 0x1c841f7897503b2) (w 0x219440583eb0ce6 0x17642fa860508ee 0x1c9c27289d10b52 0x1bb438d81530e32)))))) (q (q (q (q (q (w 0x1a7c39482010e46 0x4b424241d993aa 0x1a7c0ec845102ce 0x11dc432880b13aa) (w 0x1c7c1f5871b0dda 0x1c8c38c820102a6 0x16a439484e50e4e 0x274430285f50bb2)) (q (w 0x7664e78722825b 0x23bc26883370915 0xa0422b850309fe 0x914291447789ca) (w 0x225c4a3448b848e 0x10844e6823b005e 0x12124eac13b12aa 0xbc2118947137a))) (q (q (w 0x108420e823f0476 0x168c1fd8522937b 0x6940b08449089e 0x275434f89bd023a) (w 0x1aec0ec88651016 0x16e42dd84770916 0x1c6c376872107de 0x54c38f83eb0ce6)) (q (w 0x1c8c39487190402 0x274430285d90e4e 0x23e223bc12d0486 0x134408389d791de) (w 0x121419b8281085a 0x11440e382d90b46 0x1814096847708c6 0x1bb427289d10bb2)))) (q (q (q (w 0x8040a986730e36 0x1c9c39187290e32 0x17b401780f0825b 0x257414888ff04de) (w 0x10844cb8111021e 0xb661f581530e3e 0x8d4082808103d1 0xb6408e803d0462)) (q (w 0x137c39286410d76 0x8042a285550a5a 0x16ec2a985430e52 0x1a7c234815307de) (w 0x4b436a87211376 0xd12082c72307d6 0x137c1cf88f908aa 0x19044e1872509b2))) (q (q (w 0x1c6c39488ef0e4e 0x257439241e98dda 0x146411884df03ae 0x6942a4880b0ff6) (w 0x444087829102c2 0x4740f486bb1192 0x25d4211842b083a 0x11a408285d90bea)) (q (w 0xfbc4dd85b90d3e 0xfac38d86ed0e42 0x1c6410081530e3e 0x1b5439387230e52) (w 0x176423c4105825a 0x1384231852d03d3 0x1ca438c820108ab 0x136c0d244778e46))))) (q (q (q (q (w 0xb6435d811d0916 0x14b426f87250c82 0x804339871b0a8a 0x16ec08287270e52) (w 0x1a7c234815307de 0x1b5423b87211376 0xb6639183eb025a 0x1aec24284570915)) (q (w 0x1c6c20e89bd0846 0x54c38f83eb0ce6 0x90c39387230e52 0x69426d803c8aa7) (w 0x1fc4018841a807b 0xa44242817d0846 0x1aec245818708ae 0x1c9438b86411232))) (q (q (w 0x202c28c84df09c6 0x17642a9811d007a 0x1a7c2a1846905b2 0xfbc08289bb0b76) (w 0x4b436a84770e42 0x1c7c1f586730e36 0x1c8c394820102a6 0x5434f41058e4e)) (q (w 0x56c148821d02c2 0x10744cb810f028e 0x1f44286871f07d6 0x16ec29f8725096e) (w 0x1c9c08284b10236 0x13c078412d82a6 0x257411c81f91072 0x1542268291022a)))) (q (q (q (w 0x1a7c0d281a902c2 0x4b408e813b027e 0x14340a9871f07d6 0x41425887250fa2) (w 0x5744de412d8e4e 0x137211cc41d132e 0xcdc1a2839f094e 0x13f216cc5670b2e)) (q (w 0x131447783e108f6 0x1a7c16c842b0996 0x1fdc2ec82390276 0x15342a288250f22) (w 0x1bb409685470a92 0x80438f83eb0e36 0x143439187290e32 0x46c2dc87d10a0a))) (q (q (w 0x54c39381050962 0x1a7c0b3801485b3 0x574331821d0daa 0x265c088814702b6) (w 0x143438f83eb083a 0x14fc39284b70fa2 0x414258811b0b76 0x5639081530e4e)) (q (w 0x23444308373095d 0x5840b386d5118e 0x47409d869f034a 0x54c38f83eb002a) (w 0x12c439287d10a1a 0x563908727020a 0xcdc26288ef09f9 0x20942ec81c7090a))))))) (q (q (q (q (q (w 0x114400a85470a8a 0x1c6438d86ed0e42 0x141428687230e52 0x414258811b0b72) (w 0x270200ac1530e4e 0xb642a284cd0bb2 0x4142868015025a 0x1c0200ac7270e46)) (q (w 0x17f4293859705ea 0x107415b842309ae 0x75c118811d0842 0x148c478820312ba) (w 0x15bc35d81c30382 0x16e42dd86410d3e 0x1c841f787251376 0x138426f84e30daa))) (q (q (w 0x19cc38d852d13a2 0x8040a9871f07d6 0x1c9c39187290e32 0x21242aa81d9002a) (w 0x6844838700820b 0x1b5413e825f0872 0x80c4ae81d703ee 0x1a7c0e181c10a46)) (q (w 0x1c9408d821d0b76 0x1c6c28287d10962 0x1c640a983eb0ce6 0x6fc39387230e52) (w 0x4b6424855f002a 0x1a7c35d81c10915 0x1c944dd86410b76 0x137c36a872107de)))) (q (q (q (w 0x14b44e8810509c2 0xfac339871b025a 0x1c8c394820102a6 0x4160ec80150e4e) (w 0x1fc2096c5970ad9 0x1b54333891905f6 0x138c27287250e2e 0xd1447c830309be)) (q (w 0xf84018839f099e 0x120420e841b11de 0x4b4211842b08fa 0x1bb439083ef0b72) (w 0x54c38f83eb0e36 0x1c8c39487190402 0x16a40ec80150e4e 0x4b608285f50bb2))) (q (q (w 0x127421584a313ad 0x46c0eb83db0b72 0x47428782310e4a 0x1c6c37686d5030a) (w 0x1c640a9871f07d6 0x181400a81bf0e4e 0x156c39184510866 0x1ca409684e10a6a)) (q (w 0x242435d820103b2 0x135a0c2c1050bea 0x1c8c39483db041a 0x23843f841a18e4e) (w 0x2740b788330366 0x8c411a85ad03ae 0x1aec0c28131027a 0x4740df871d1212))))) (q (q (q (q (w 0x156c0d08423083a 0x76439484e10a6a 0x17d4302812d0402 0x1c7c1f58015020a) (w 0x93c3d6418582a6 0x9e4083829b040e 0x247c47c84ff11de 0x4740c2869f0382)) (q (w 0x108c215842d083a 0x114429a855b0342 0x1c6c376812d09c2 0x54c38f83eb0ce6) (w 0x1c8c39487190402 0x76400a81bf0e4e 0x4b608286050bea 0x140426e83a111dd))) (q (q (w 0x1b542d1827d08fa 0x148c101895d03ee 0x1a7c0e181c1123e 0x46c10e85b90b76) (w 0x14143e884b10e4a 0x19cc38d86ed025a 0x1ca438c815307d6 0x540df87270e46)) (q (w 0x4b608286050bea 0x75c0f189a90419 0x62c22b816909fe 0x1aec29582450916) (w 0xc4c4ea86d50a6a 0x19cc38d819d1376 0x1ca4100871f07d6 0x18140ec87270e46)))) (q (q (w 0x4b40a58243020a 0x16ec2a18721002a 0x13520b4c15307de 0x249c23e88ef0742) (w 0x13fa0c2c4e50b46 0x2bc392844f09be 0x82c0c286d50c82 0x122c48f85230d76)) (q (w 0x16ec0b4869f0382 0x1bb439083ef0b72 0x54c1f586730e36 0x1c9c39187290e32) (w 0x90c08286050bea 0x2be00a812d0296 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,564555065922452710034360025104),(9,556757449782777159774275282973507859963922),(10,963824751854731312),(13,10847005300604660940839),(14,130868802688602808906743815),(27,977373487780929670),(29,95663820357678),(30,411110617750262490985292762503424583786534),(38,1094495120404078731),(51,55617340003333672558272650),(56,12349530259),(59,64685205987628933158977552),(63,114852565098913881226182741),(65,2096703839156378508813537338576752552196184090852178018338),(66,114852565094406983399596124),(67,1094504467595583690),(70,516155),(82,102816686727315),(87,7895737946584478564414),(89,1058466873409224843),(90,11812593803),(93,100615448510550),(95,13577312604388730871887),(114,1490998),(115,1515583),(126,91819019944070),(127,94018043199622),(128,98416089710726),(129,124804368777350),(130,1860104300492668990),(131,14905419600110310195234),(132,92918531571846),(133,95117554827398),(134,99515601338502),(141,194621209362531),(145,108203325463027739284398121),(149,79173159493713),(150,963824751854731320),(153,12765709902292852490266),(160,819750800968704134),(161,69521573520033431512113238),(162,1035927981128999046),(169,117654657196118),(181,123315045737123898500644930),(183,846779546095444138),(191,837765199746654346),(192,1053944579064430763),(193,1053937981860438154),(199,79172421288017),(202,842269349196808334),(203,129207784317098),(215,12550848575),(227,13577366650333239574576),(236,14362206294),(240,767558489956276409755230191635),(242,8670987648018593210506),(243,1058448728715903115),(244,1020127274514697713193388261424),(245,911188550614848878785086537776),(254,837769598330101906),(255,1089971177462849682),(256,95),(260,14020088508102268911676),(262,1089988765688963158),(264,120410617757883),(266,102816485294234),(267,1058470170803527855),(268,73450582456316567458594962),(269,102816753819818),(270,73450139572307770628399190),(273,2028466291749516073564784185065478),(279,874016801191291753827765051447),(281,767558491911644794567556259862),(284,7464508635786083680057941476360240),(292,12349472829),(293,8966176068552027988146),(294,91280208662807758449795110),(296,309520677191744295699076333600),(300,2434149150677748454006948261855266),(301,1163287),(306,6863008549519725232191),(307,6862837375892594237487),(308,851278747542053002),(310,330784038505651788419230822538409901785114),(322,2332717292293872877564855278870554),(323,116010557546642),(327,114852565094406981989916701),(328,129207784276138),(340,247614002861602096447494873094),(350,4192708897484716978948441061965146411800002626),(352,126035018231867612016033842),(353,12027736550504451858438),(363,2329668603827992449123508991316224334333540157312899424290),(366,8966144560948835467414),(367,128107534688406),(369,15638077608),(370,1094503917571219657),(371,14429937811),(376,15705268371),(377,262466865186225991416331452422),(380,1089997561312190569),(382,1785949),(390,4103505916690493054526937070523963172245274690),(391,120410617782426),(393,8670987645818764222550),(394,129207784677578),(395,292183169117072673797571133462),(414,96768768532615),(415,127006881423459),(418,14942313105852063088706),(420,2332724719933924086383570313297926),(421,12470404365078758055954),(422,12470512451469814947858),(423,127008761258150),(425,14430150803),(426,63145794036039534116643755205295996973),(433,1089990971155439762),(438,133605831155925),(439,792729752825897095),(442,8966176092744169619654),(443,2941281),(444,96768768655505),(445,302093943871829718097587798078),(446,2474746158743703583135799550918682),(447,564555066033151200969620537478),(454,972895730300936330),(462,34346682438567400797444304795534294061758384767010),(466,125358889951436),(467,14564376781),(469,1094503917571219669),(486,3752547870619504658639281086726206),(490,12618090910408166268998),(500,8412526042313250930856),(503,194620672491619),(504,194621209395299),(505,16242262243),(507,15705358563),(508,16242229475),(509,13577348635934796931113),(511,94905289007684416478355482),(520,886401642488316187993707397190),(524,73450766883216111613165715),(531,100949254004974105169363023),(532,2393596708452691265407853602922525),(535,13282196222757367775272),(536,15638003880),(543,930968692939112474409955991640),(545,2292184664666116030829683582632016),(553,114852565098911132379742253),(554,35559384480634961432773823039806095408),(556,2271899778577775247328590166507564),(557,103367400792108542938767439),(558,13429788193594314162220),(559,129758144512139),(560,15906472108),(572,911188551057584249002265329712),(581,123617129618052973334986786),(583,106390084312058685821747280),(584,2535600817311215543840439949131810),(586,2474746158743703448004168880832550),(597,1026919682966675598),(598,16443654356),(599,16443408564),(611,1053958323832209555),(637,6368986137433000385474047752159274),(643,2535605770280298477968316596682832),(644,7504793646388295530868210397569079),(645,98967590600824),(647,93696104969681552993083430),(649,747749032103273901555815071761),(652,15643388478538807754814),(653,14351864145614343323654),(654,8966176093294126874824),(655,14942159955973048975366),(656,1040455773099180166),(657,15089887040847405711394),(658,101251891319779729364008998),(659,3481969),(660,2474746158743814272607990684565536),(661,3547451),(662,15237560108917197619262),(663,126452159619177),(664,120960977551507),(665,2150183021712667094620374800023562),(666,15938536383718160580670),(667,3187043),(668,3252551),(669,11745312907),(670,2393564522011669832017055712542742),(671,3350823),(677,11179276412701096263742),(679,3547439),(680,116009685147786),(683,2474746143630839399212046044315670),(684,93998041037982652673867790),(685,3547447),(686,14698004619),(688,1035946125889290383),(689,1058470169796755610),(690,1906774311216278323433512003518490),(691,13577312602188096602159),(692,1035908187906162790),(693,14647165200672710262850),(696,3318099),(697,2454463750953809599534918059819040),(698,15052993570294320398402),(699,1094495119531794579),(700,1089951383434608754),(702,30510073364564858432969282645061969920210143592514),(703,80273610948720),(704,34156139369260888915304480),(705,1228939),(708,3481935),(709,3514703),(710,12507342870528068485154),(711,80273610948636),(712,2535603292888472296343975930331168),(713,871547570905799729630734385232),(715,111225787599531549473382477),(717,3514711),(718,1044962122311319752),(719,3416411),(721,14020088512500382261301),(722,3514715),(723,80273610948728),(725,14698274955),(726,8412566580757278351528),(727,8633918500243850543278),(728,302093037066712479041694851134),(729,8671005662967865237643),(730,842273196279382070),(731,1053922586415644778),(734,100949475365906288218857546),(735,3449191),(736,12987016787981905813536),(739,8634067138824306376842),(740,3383659),(741,3416427),(742,3481963),(746,10067517575),(747,13466573562360965169186),(751,13614246630430757077054),(752,108203325476542386793103430),(755,3383667),(756,3416435),(757,3449203),(758,127008760782983),(759,3039575),(760,1094478076094660755),(761,770207355635908746),(763,302093036956018486206422990874),(764,111225640025578960065454128),(765,1040450275608019079),(768,34156139369260888311283782),(769,911161652162949919973512552528),(771,1040455773099458665),(772,1040456873416392902),(774,4361238044940385957002076433416206),(775,129204361674891),(776,16443408573),(777,309521584070634995852744572988),(778,15495814525949131341886),(779,99517547561103),(780,309520677191744295698673778750),(781,94905288935628472513347613),(783,1026919683100868776),(784,2393596706639118028016075976294470),(800,1094503917235429559),(818,2028466290842674116885172300431366),(819,1094503917571113162),(820,517287686287244295162772619581169108484176),(822,837749804301860922),(824,80273610948686),(826,963869287847886934),(828,981864992377716826),(830,80273610948704),(832,127243944051481690294075442),(834,8633918497494601515146),(835,1094477526137757862),(837,20771662180298961502433198090561765424),(839,133605831123122),(840,9003105606939157643476),(842,98967590600828),(843,1062978716488294539),(844,102266259095598),(846,12349415559),(848,124825834121802204677070910),(850,16242221173),(851,1089975025887764626),(852,124806650757288),(853,133049028092016),(854,119855157018717),(856,113643491687329515422146616),(857,1094495120471548039),(864,1040428282691272873),(942,309519165923789313519502458912),(945,106389641527147771350720529),(958,783705507583754289),(959,12322934001327489499206),(960,15435964527),(961,13208400242012188368963),(962,13208400242012188368931),(963,103366643761299),(964,1053937981860438159),(965,3383655),(966,128657491705979),(967,126451421356128),(968,3449209),(969,13909353998815282921552),(970,1094503917638443206),(971,1058466323049701515),(972,2332717293200714834256562932154390),(973,13872496542763753201752),(974,1094503917638443174),(975,2474746158744220159527706924924970),(976,2474753588802602672452393478111288),(977,2474746158743814272607991221436448),(978,2474746158743814272605791661309984),(979,119859250946183),(980,3481959),(981,34760565381074805980643366),(983,102266258841655),(984,3023183),(985,1094478076094898346),(986,2535600817613520704664396290900024),(987,1058448728514674830),(988,747749032988717620942231429162),(989,1094477526137757846),(990,2535581007247054731934273276076046),(991,119854284415069),(992,15790962431128484167742),(993,1204366),(994,1026938926232289415),(995,1040432130981437511),(996,15436791927),(997,120960977617043),(998,73146911988722182323912850),(999,122105197404643204859756578),(1000,14362787959),(1001,15436529783),(1002,91277847263391892245962766),(1003,1094477525801844870),(1004,15385147574505182036028),(1005,100949106390483070995275783),(1006,111527760786504077349240870),(1007,309521583996834513706021339174),(1008,96768768655499),(1009,1044962122311065775),(1010,8929066404872709161106),(1011,100062068351030),(1012,1761422),(1013,1761434),(1014,101167351849095),(1015,10335469622),(1016,963850593868234838),(1017,856691383371008017142481805338),(1018,6510223377),(1019,3514721),(1020,18278791686639621810442803507880083470),(1021,3449143),(1022,3383643),(1023,309520677302469803284835729470),(1024,119859250683962),(1025,3416379),(1026,3121499),(1027,80273610948732),(1028,2028448957264014187371642338213922),(1029,3481903),(1030,1040450275608436886),(1031,120406858768467),(1032,15638143161),(1033,127005338452137),(1034,3449175),(1035,3383639),(1036,13355929156955920621615),(1037,227808473316528056540720521230),(1038,2474746158743703448004168880799758),(1039,2810191),(1040,14161199251),(1041,2892119),(1042,3416445),(1043,98967925784622),(1044,12618090910408166268950),(1045,14315123807345938333762),(1046,1261715),(1047,1532051),(1048,16309330098),(1049,103366643826827),(1050,106691762143936809099640846),(1051,78624410157102),(1053,102814740168794),(1054,96217603424395),(1055,102816082477195),(1056,12214788192),(1057,14698373255),(1058,1094504467595583658),(1059,14698602643),(1060,3383631),(1061,227808473537925018619830550550),(1062,118207567519833),(1063,94905289007702009469853725),(1064,2535593389368637628647693387022396),(1065,1094503917571162290),(1066,8929260079443331440723),(1067,886401642488316187993707167782),(1068,101251595955670977813463054),(1069,1053905541636317280),(1070,16309330130),(1071,34760417753075723381891134),(1072,102816619602090),(1073,15704899695),(1074,15643401989337689866299),(1075,128104850071694),(1076,63145348290970495287153816260730904605),(1077,1053962723422060682),(1078,8486484158686758821927),(1079,3121515),(1080,15200662117169748443192),(1081,1040455769877831815),(1082,106389936675054051289276448),(1083,16616688732438838669006218255830958086),(1084,599229175598864247485581377675),(1085,1053910488633172043),(1086,66528306159694),(1087,7852679246),(1088,916113412504594915006008148018),(1089,14832787660),(1090,1089992620221554834),(1091,1035927976296177703),(1092,8670987639222433071242),(1093,127008090284167),(1094,91280061088855168773382186),(1095,1058448728716075162),(1096,886400735498758529246915125295),(1097,3121467),(1098,129207784136843),(1099,129207784038539),(1100,916112505662633731796509712434),(1101,916112505662629218849355423799),(1102,15200626083974951534672),(1103,990912328639144083),(1104,788223404620963982),(1105,896305464738883709021490470959),(1106,129207784546474),(1107,13577312602188029493265),(1108,1228827),(1109,916112505662633731795905372215),(1110,129207783759947),(1111,120960977133715),(1112,986403777450991755),(1113,1058448728716075154),(1114,8080516174183870578843),(1115,6277849683764352588239926534490342815752531008130488092393506),(1116,127558852821127),(1117,4766925857139416334743547366916144),(1118,128452869835063674763034666),(1119,10335953035),(1120,1094477526070509718),(1121,130870278536229392593797134),(1122,792729753094414482),(1124,8560329705972183711912),(1125,1094498968963555482),(1126,118211594494102),(1127,1094503917571096746),(1129,309521584070634995852476137528),(1130,8670996655769281716424),(1131,35667259696244533498601534),(1132,1040450275608289415),(1133,2535581007851665260734022372622370),(1134,120409141239986),(1135,12617998490),(1137,13356005721448725102666),(1138,111225787599531549674766416),(1139,118211594018951),(1140,13577312604388663763017),(1141,12987070831177098764368),(1142,1187975),(1143,122408351372412926619615298),(1145,8929070911221921120426),(1146,15348240573359454928958),(1147,20771662180298054328394591107333488669),(1148,2535603293493636254492482014511166),(1149,133605831114962),(1150,2474746160557867156877481502982206),(1152,118761685926023),(1153,127558852821031),(1154,2474746158743703448010216396111898),(1155,12322934001327489499150),(1157,14497275987),(1158,14497276114),(1159,73148055835491134084399250),(1160,1058472918575866025),(1161,1058449279075893421),(1162,896317493198766215),(1163,8966176092744169717970),(1164,1094498968963342483),(1165,7627097171416302116710106792591401),(1166,309519165923820841466545766479),(1168,14497276102),(1169,111225787599529900205940815),(1170,1058470171944239243),(1172,8929066404873044705419),(1173,1053941280395296874),(1174,96218408689806),(1175,14020088512500852293692),(1176,8597223195222067519686),(1177,1094477525197996179),(1178,106389936675054051826204704),(1179,1040456873416532166),(1180,8929251051358054056050),(1181,2535600816102142132265419658395682),(1182,8412526040113959207050),(1183,2974031),(1184,130870721258093759498108954),(1185,14429569159),(1186,114852565098906733326589981),(1187,98416425255046),(1188,8966135548799832473746),(1189,1026919682966675591),(1190,826977195503139602116999766033),(1191,8966153565944704819334),(1192,1094498968963571890),(1193,837768498281513018),(1194,1040432681274695830),(1195,788210208669253766),(1196,981902926401323098),(1197,8523413684433464967302),(1198,133605830852786),(1199,120409074057386),(1200,95667176079409),(1201,6863008530825745580095),(1202,11745280135),(1203,1433735),(1204,981886985562701887),(1205,1794195),(1206,85221144526906),(1207,98967590600782),(1208,842269349062525062),(1209,6863008546769201127487),(1211,100949253964441708053258310),(1212,11208343687),(1213,1035927975088218151),(1214,14630527069),(1215,1089950282781990928),(1216,7896053243094320472150),(1217,886400735683257500131486654502),(1218,73450139572309419695079510),(1219,8966104026349072146571),(1220,79171347423260),(1221,8412548564159745613996),(1222,886400735498763035596462612518),(1223,2393596711172626767578180516175946),(1224,126452159406151),(1225,119853948862539),(1226,792729752087707787),(1227,127008760987814),(1228,102266795712559),(1229,1089933785140699151),(1230,98967590600800),(1231,5387097863744826122273),(1232,1035926881885814886),(1233,1035927977906790439),(1234,12617908281),(1235,7969961829223145488518),(1237,15704383535),(1238,109412398870107956040917039),(1239,12214452287),(1240,100949106390486919353589774),(1241,170161456581009092627932758757332226539537),(1242,963832449174519889),(1243,117654254436433),(1244,117655328178257),(1245,129207784399023),(1247,963839046244343894),(1249,68312204856963839812345942),(1250,930995593973861855463427858518),(1251,427435199235777583861113931542198951051323),(1252,111229071119975570261942358),(1253,8670987645819569496150),(1254,1040455770481934478),(1255,117655328383062),(1257,303091694105923954461054941277638954064492778576478274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571126,get4 s2571126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a638c89230e01 0x1f3a0c2c7290e46 0x23e427f88ef0316 0x6860a5842b09a2) (w 0x2bc2708451030a 0x804339871b0dda 0x1c9c39187290e32 0x41430285d903b2)) (q (w 0x9a2057c015025a 0x1c8414d844908be 0x257427f844f08a2 0x70429182030416) (w 0x46c10e85bb0d3e 0x1f4425884c90e4a 0x90c0a580af0a0a 0x6fc0828605025a))) (q (q (w 0x1ca43918727002a 0x54c1f586730e36 0x2604135823c802b 0x4164da8486815f) (w 0x4b604681af0da9 0x39c05580af0fdd 0x4b4113808d0daa 0x251a00ac015015f)) (q (w 0x1f844aa823b0056 0x265c0ad815d10ce 0x4b63f1813b0842 0x1b5425189c70419) (w 0x47412682908297 0x54e464841d021e 0x1394392820d1155 0xfd439241d98e52)))) (q (q (q (w 0x87639387c90962 0x14ac3c8814b09ad 0x1b5427285350c2a 0x1a4076414b8e52) (w 0x104400d8412849b 0x5ec0dc401b884a 0xb3213ec89704d7 0x6ec1a784210bda)) (q (w 0x4ec3f0806685b3 0x52c26787d880cf 0x1c0423385b111ea 0x139412b87270402) (w 0x4b438c8729137e 0x1ca4141864c8297 0x16c426988b685eb 0x52c380824708ce))) (q (q (w 0x19cc37689bf05ea 0x139439387190402 0x52e09686bb0e52 0x118c432852708f1) (w 0x1c64100814b0e42 0x5843cf42f58e52 0x5bc23184e108a2 0x1b544dd85ad0e42)) (q (w 0x1c7416c813105ea 0xb663948201002a 0x1094232852703d5 0x1384189872083d7) (w 0x7ac28c42f58e52 0x1c9c38c820108ca 0xc4e1e083e48607 0xbd418182d90e3d))))) (q (q (q (q (w 0xdce231868a85b3 0x6b419c81970e42 0x7340e889970c52 0xbd4181871f05b2) (w 0x6b639487190402 0x19c16cc39f0799 0x76435d81dd11b6 0x124c38c86730dda)) (q (w 0x83410088f50bd2 0x1c9439484df0e4e 0x16b40b74067802a 0x19a181c1791222) (w 0x1224243891b0856 0x146430a85270f22 0x8043808467065e 0x137c393820d0e32))) (q (q (w 0x1ca40d683f50e4a 0x19e38e83030daa 0x236c09d82d90475 0x10ac35d81d703ba) (w 0x121c48d81d90926 0x149c2f487910912 0x119c28c88f50c2a 0x19c31483390e02)) (q (w 0x83426f83030daa 0x1c7437683f50e4a 0x1c6410080150ce6 0x19e0d687270e52) (w 0x80403384550e41 0xf82033c7290e32 0x121c49d839f078e 0x1f0429387f70912)))) (q (q (q (w 0x1c9426f89cf0a32 0x80433986ed07ea 0xce40d687270e52 0x80c38c81d10c52) (w 0x19c0e681cb0cea 0xb66270837283bb 0x18a419c81dd0e42 0x1c64100806703a2)) (q (w 0x7c433a40678e52 0xa5c0e681cb04e2 0x1e2c209811d036e 0x5e44da84890bb2) (w 0x10940f588650daa 0x1c7c1fb83f908ca 0x80400a81ad00ce 0x19e39387290e32))) (q (q (w 0x58421e85c903d1 0x6b62288015036e 0x7340e589850475 0x87439081ad0532) (w 0x12c409d812d0e4a 0x143428287d10f92 0x1c9c394871900ce 0xc0c0a586d480cf)) (q (w 0x52e38e8067037e 0x8ec0db81711315 0x124c35d81d70276 0x273c47a85e903b2) (w 0x52c1fa8725041a 0x1c7418186d509ca 0x1c9c3948201002a 0xb0a0a5c067037e)))))) (q (q (q (q (q (w 0xc9400c80010af6 0x8c411a80810e02 0x47409d80550d76 0x1140b081b70372) (w 0x10f424081a10856 0x1734412818511c6 0x23d42ad85270b12 0x138422885350a32)) (q (w 0x1bb40a5872108c6 0x80400a86730e36 0x6fc39387290e32 0xc92022c40f00ce) (w 0x1c0419789230f8e 0x173c2e4858b0bb2 0x1543908451087a 0x6dc0dd821d02c2))) (q (q (w 0x14143e8813b025a 0x80400a80450a1a 0x19c0df87290e32 0x2fc4568906808b) (w 0x4740dd80550e02 0x149c2c487a90826 0x80400a82f50a32 0x1f2403381bf0e32)) (q (w 0x11438f842508ca 0x14fc00d412d8e4e 0xe7c46d8575048a 0xae4248837b09ae) (w 0x104c0a48701017e 0x1ea43c885970822 0x1bb428c86150a4e 0x80400a86730e36)))) (q (q (q (w 0x19c0ce87290e32 0x1c7c21284650f92 0x1f5a00dc727008a 0x9dc01484990f2e) (w 0x5e445a81b70372 0x138c27287170daa 0x1ca409683f90036 0x6e0228067037e)) (q (w 0x1c8427085df0309 0x1f2423284250036 0x1ca410080450e3e 0xe7c46d401b8e4e) (w 0x135c26a8245008b 0x159c24283370922 0x265c35d8423028e 0x19cc3768239083a))) (q (q (w 0x1da033c4690e4e 0x66c24383290672 0x1542248291089e 0x4740d281a902c2) (w 0x153c394871900ce 0x1e4428c85270a6a 0x6c34f84690c2a 0x93c11d40778402)) (q (w 0x236c1cf83e0825b 0x159c243891b0856 0xf1c49d413b88d2 0xcbc2b384870276) (w 0x19cc37681db0e02 0x146429387290e32 0x1f043fb86150f22 0x23d42f487250926))))) (q (q (q (q (w 0x6c34f84690402 0x4ee00a8727041a 0x112c05dc04f0175 0x121c22780ed01de) (w 0x58402a8701065e 0x4b408e81a50352 0x124c0eb813b0d76 0x1dc1fa8725041a)) (q (w 0x153c3938719002a 0x17a428c85270a6a 0x6c34f846911ea 0xba403c40778402) (w 0xadc20d86091262 0x1c74483877f00aa 0xaac30341478e32 0x64c22784610906))) (q (q (w 0x51c175844d088e 0x149c38c8701065e 0x11a410085190b12 0x1a7c03b81c50c52) (w 0xe8446d41498036 0x135c26a8205073e 0x16341a5414b88fa 0x13fc1e083c7040e)) (q (w 0x124c044814b11f2 0xfd4392820d11fa 0x1dc0e181c10292 0x18542f488250f22) (w 0x19cc38d86ed11ea 0x1ca438c8201002a 0x6c34f84690e4e 0xa4413780f080ef)))) (q (q (q (w 0x43c2f6802f12ba 0x265c21085210222 0x17b44bc408987ea 0xb0a0a4c45f0fe2) (w 0x150416888bb0a72 0x55c218816100be 0x54c0d281a9007a 0x113c24385e50a9e)) (q (w 0x11a4044811d0292 0x103c219801b0d3e 0xcbc1fa86d50c82 0xa6a01ec7190e02) (w 0xc4ae829104d2 0x1484088810f02ba 0x1c941fa841d132e 0x6c394807709be))) (q (q (w 0xb4402284d480bf 0x19d430487910406 0x51c09b80310b0e 0x117c17581750fe2) (w 0x11f427984470892 0x19cc38e86ed089e 0x246438087270e32 0x1b5426f872507ea)) (q (w 0x1ca4271871709ca 0x1160e286290386 0x43c3f8846108bd 0x147446480310556) (w 0x51a044c3f50836 0x1764333884905d6 0x55c21880bf0556 0x17c02280890846))))))) (q (q (q (q (q (q (w 0x1c0401e81c50c52 0x1b541fa89190c82 0x138c27287250e2e 0x1ca438c807709be) (w 0xdea022c01b0d3e 0xcdc24882a9073e 0x10942cb8567090a 0xe84154405f88d2)) (q (w 0x13ec4744077873e 0x127415486d503ae 0x128c10684a71386 0x17c0cf807706f6) (w 0x804339871b0dda 0x1ca439384250b2e 0x48409484690e32 0x6c34f81270d76))) (q (q (w 0x111c17589068113 0x2fc2b3844f0346 0x10442098089065e 0x14ac29385890f52) (w 0x80400a85350a32 0x6c34f84690e32 0x15d2044c727084a 0xe7c1d081378916)) (q (w 0x13dc279850709ae 0x165c2b384830382 0x104c3c585d90bea 0x50c35d89b7024e) (w 0x19cc38d86ed0112 0x11a43948719002a 0x1c7c212801b0d3e 0xcbc02f40898e4e)))) (q (q (q (w 0x23a202fc4250ace 0x129c15483370b26 0x97a03bc07706f6 0x7dc46d86d50416) (w 0x135c096814b073e 0x2fc15c849106f6 0x1aec02f819f00ee 0x47409381290242)) (q (w 0x1fdc2cb84110826 0x14ac29387a90f22 0x14d428c86150f82 0x54339871b0dda) (w 0x11a439487190402 0x1c9c212801b0d3e 0x90c34386ba80bf 0x104c26b811d024e))) (q (q (w 0x17642ee878b0f22 0x13cc380832f0ace 0x1c7c2128469002a 0x1de27286d507f2) (w 0x1aec0fb824b0d0d 0x1212090c11d024e 0x1c7c212846900ee 0x122c4e286ba80ef)) (q (w 0x135c1cf83a10aea 0x11fc27b84f30a0e 0x1c64339871b0dda 0x139436a8727084a) (w 0x1dc0e089c90e52 0x1e2c2ec85f50b2e 0x139436a81210826 0x109404483f900be))))) (q (q (q (q (w 0x1c6400a80450e3e 0x1a7c23487270e52 0x26fc10440458036 0x26fc334412984f2) (w 0x20943fb89b50ffe 0x138422888f50f82 0x1c9c39487190402 0x50e00d869f08d2)) (q (w 0x65c03381611119 0x1140df87290e32 0x14d42a781430e42 0x18543c885190a4e) (w 0x80400d869f08d2 0x112c05d80ec80cf 0x6a40d2805502c2 0x75c096823d023a))) (q (q (w 0x1c9409d84930d76 0x113c248806707ea 0x159c243842d0856 0x5433986ed1372) (w 0xa640df87270e52 0x153c0a18721008a 0x17a428c85270a6a 0x6c34f846911ea)) (q (w 0x17c1fc40678402 0x1c84033871f0112 0x246401e405f8286 0x1c8402281bf07ea) (w 0x1c5c26f87250286 0x17c27286d509c6 0x1f7403b403d8e52 0x1c7c04484250242)))) (q (q (q (w 0x139439286d5007a 0x1140df805f09be 0x1c6400a81430e42 0x1a7c23487270e52) (w 0x4544ae403d8036 0x117c3f8817f03f2 0x113c0824045908a 0x11a411c813f008a)) (q (w 0x57448a405f8d3e 0x10744cb84210a42 0xbac0cb814680cf 0x16c0b08629089a) (w 0x19c08e81a9034a 0x17642a788490e02 0x11a438c805f0bca 0x1f243e8801b0d3e))) (q (q (w 0x272c39384b10e4a 0x1ea02fc03d043a 0xb6c17084610336 0x108c3ca851d0556) (w 0xaac218859c80ef 0x21240a382eb0cce 0x113c03b80bf0bb2 0x19c09f8135008a)) (q (w 0x6fc0e286290e02 0x1c6410e89cb00be 0x1f243e8801b0d3e 0x1c9c01e84b10e4a) (w 0xd14477807e808b 0x17642418597066e 0x10ac4e9405f8c0a 0x17e302805f0902)))))) (q (q (q (q (q (w 0x11439084790e31 0x4a43d940678e52 0x26b421e86d502c2 0x17642ed85c9104a) (w 0x11442348719002a 0x168c08340778e52 0x17243fb860500be 0x114423489ad0b9e)) (q (w 0x5a4394405f8382 0x1fe34f872100ee 0x9cc419808f0fe1 0x230420f8295005e) (w 0x13f2044c1f70d0e 0x5844df843d10de 0x4d433a828b0f66 0x1fc21184c50112))) (q (q (w 0x17c36a81f70b5e 0x114403b83fb00ce 0x12c439280450e42 0xf428287d10f92) (w 0x1c9c00d869f08d2 0x1bb410087190e52 0x5600a86730e36 0x24ca00dc2fb0b65)) (q (w 0x54391403d81b6 0x223c04787ba802b 0x1160fb824b1166 0x244402fc1cb0d51) (w 0x218402283f90606 0x1160bc89bb035e 0x14d200ac0af0029 0x1a3c1af40679282)))) (q (q (q (w 0x10dc1d840778942 0xce4189407f8a06 0x13c41e185288113 0x47c43b40af811a) (w 0x2ee0b18165024a 0x1242082c3a107c1 0x2640fe411f8386 0x4961fa85208243)) (q (w 0x125a094c16704bd 0x16c191412d87da 0x50e2eb845c8277 0x11d427882ef1145) (w 0x19742528660828f 0x138427187308293 0x54e26f87348297 0x55e3bd83c10e6d))) (q (q (w 0xf941cd83310e25 0x138c0a9415d87c6 0x138426f876a82a7 0x5a615d889082c7) (w 0x5741f1839b0c75 0x11b4231870e82bb 0x197c4c4893482e3 0x1dec095893482eb)) (q (w 0x5760ae81750796 0x1fd4313832f0c6d 0x1ce4274877882eb 0x11cc385415382a6) (w 0x13843a0417f88ea 0x130c25f86c4830b 0x67e45081bc8337 0x24f20d0c3c110a1))))) (q (q (q (q (w 0x49c40e41a38016 0x1d520d2c4c108e6 0x1d5449c41ad90ba 0x11d4234870e836f) (w 0x76607e823a8387 0x76e09388591361 0x1ce20eec1d70bed 0x100426a41e989ca)) (q (w 0x12dc32f41eb880a 0x3400741f78c8a 0xf2c32e400f800e 0x1dd427286e2840b) (w 0x76608081d8840f 0x8da0f4c4f103d1 0x78c2fb420b8ab2 0x4fc081420d897a))) (q (q (w 0xcb4082413f87ee 0xec41a483ae820b 0x212440b8082843b 0x8de093898c8107) (w 0x8e63ba84e10ed1 0x52c39c84ed0edd 0x8ee15d84168297 0x9ca0b4c4c302d1)) (q (w 0x138c399423d83e2 0x1144387424b8eea 0x130435d42698e1a 0x163a0cdc19b0e3e) (w 0x9ce0058007001a 0x2c003800d0afd 0x78c1a184968553 0x1d3c37c88088587)))) (q (q (q (w 0x201427e42d18d12 0x12f425c86c485b7 0xbd6273876e85c3 0xc0e39b84b70d79) (w 0xc4e3b684ed0e6d 0x1cda0a0c141132d 0x1db43bd865f109e 0x139437043498dce)) (q (w 0x13bc27086e88697 0x1b8c0b3876886e7 0x1b3c25b877a879b 0x44408a81d487b7) (w 0x99e13386e283ab 0xfee38781c50c4d 0x10160d789990d31 0x2002106c4eb0419))) (q (q (w 0x139434a41e983d2 0x13943bc441192a6 0x137c372441789d6 0x18aa20bc4170dd2) (w 0x138c397441d89c6 0x107620e863c886f 0x10e6211811d083d 0x112e27484f10dc9)) (q (w 0x112c36b84eb0e69 0xaa63a882a888ab 0x1fca22fc2bb0ec1 0x18c4007446189da) (w 0x11de1e5865e801f 0x11e632583cb0e29 0x11fe3ba83cb0cb5 0x193223bc4770ef5)))))))) (q (q (q (q (q (q (q (w 0x18aa240c65f096a 0x6a2262c70300b6 0x1ccc31584c5038a 0xdcc1a544c98386) (w 0x132e23d84d48697 0x1de215ec36b0579 0xc520b1c16305ea 0xbd61dd83bd0932)) (q (w 0xc561b9834b0edd 0x1e921a5c36d11f5 0x304081436b865e 0x234c3b840b98172) (w 0x102420d40c18eea 0x30606087728837 0x21c2266c17d0899 0x13e444e44d18a5a))) (q (q (w 0x10941bd85b10a5a 0xaf226dc32f0966 0xdec2fa8335066e 0x12cc29687a50f46) (w 0x7142b342bd884a 0x226226ec4250672 0x139e3b887690d56 0x1a5227cc45111f1)) (q (w 0x195413944fb89be 0x4ac1e5898884e7 0x1476030855c89fb 0x11c03887ed03b1) (w 0x1c605580eb01de 0xd5c06b885d05b9 0x14e6023806e83b3 0x18e2038c24f00e1)))) (q (q (q (w 0x234130424f9336 0x98e046826284c3 0x186a12fc08d04bd 0x2343ea453f811a) (w 0x143e25e850e8a83 0x25da2a1c3d91361 0x11d44a6454587ae 0x8ce25e82328a8f)) (q (w 0x2222a4c3d310e9 0x11c40b44089879e 0x4a6277812882d3 0x9622a6c4e51289) (w 0x2343de42598802 0x116620184588aa7 0x1592284c4e90a11 0x3e405d4555811a))) (q (q (w 0x69614981a48177 0xb0a11bc471046d 0x100c0a142c389d2 0x156604689048287) (w 0x1fe22aec4b50f69 0x234033455f88ea 0x15961e7879880cf 0x21a2105c2930415)) (q (w 0x11b44d9456d811a 0x76e23881da8adf 0x139a0aec3d102b9 0x138403f43d18966) (w 0x876274821c80ff 0x20a1cec4b50739 0x145c202408387b2 0x101623285e087b3))))) (q (q (q (q (w 0x17e2119c08d0465 0xf4c08244e788ca 0xf4e1eb8460820b 0x1422094c08d0251) (w 0x12fc11b44618986 0xb0e26182c2846f 0x15ba0d0c3cf0341 0xa4c0ed43cf89c2)) (q (w 0xf4611c83d083b7 0x20a10ec3d70439 0x12c43c4083897e 0x1dcc1e8876087af) (w 0xdc415885c687a3 0x243a158c86b06c2 0x68a1b0c8e70056 0x11443a041938326))) (q (q (w 0xf5e00483d686e3 0x142631e84e10c69 0x59c1e681c50c69 0x1b5c1e28646879b) (w 0x1344469852e8a2f 0xa2c144850a8a5f 0xa2c14481b68adf 0x154e19985528af7)) (q (w 0x163636a839b0db1 0x1e043b084710e1d 0x134429782f88b27 0xe6c39440c18182) (w 0x137c3bd42f98e92 0x47c241452f8eee 0x1e0c3c284d70ace 0x7142a94567884a)))) (q (q (q (w 0xede1ab83b68aa7 0xa3a2a0c54f0a81 0x11b4385428f878a 0x142c1cd899c8b47) (w 0x13ac3a245af8cea 0xe6c3a145b38db2 0x1b9a2e3c7730e46 0xf0c39b458d8b1a)) (q (w 0x1b6427787408b9f 0x176e408841e8baf 0x1340dc88c5130d 0x18e031826a809b) (w 0x150a135c0ff0521 0x25c2b045dd865e 0x178603480ee8bbf 0x163a2b2c3c30ac9))) (q (q (w 0xefc29e45e581a2 0x14f61de83bb0676 0x3122fcc17b1249 0x1cca01bc0c7006e) (w 0x169a2fec6e309e2 0x4b2303c0d101aa 0x11ac2db412d8686 0x65c13e461b8ad2)) (q (w 0x12942c8427d82f6 0xbfe41e82fe8b23 0x1c322d1c5a30ebd 0x11ae2d1846b08e2) (w 0x168e04a80970941 0xd82314c4e50e29 0x37443c4361800a 0x106c49b46318012)))))) (q (q (q (q (q (w 0x19061ac889e8837 0x237a2a9c05b0aa5 0x2f42ea466381b2 0x19ce05685e08bab) (w 0x265a135c10b04d5 0x1f2a343c0fd0212 0x40c135468b86ba 0x2ce06b80b284d7)) (q (w 0x1a7e06880d50afd 0x1b1a35dc89701d9 0xf4c39c46c5896e 0x1da236ac76f0e2a) (w 0xe42380c17108ce 0x155238bc02b004e 0xbbc10080cf0506 0x1b16362876c8aab))) (q (q (w 0x80404681dd04d9 0x9b60b3855483bb 0x1c54095813b0c79 0x152c0d5412b8402) (w 0x4ee10081270982 0x152e0b887010e19 0x77614180cf03b9 0x16c427c84cf0ffd)) (q (w 0xcfa267c201065e 0x151421d8923056e 0x182c42485c90a4e 0x824228832f0c0a) (w 0xb6c1e9433f85de 0xdc43a142db88a2 0x51e228814686e3 0x1556381832f0e65)))) (q (q (q (w 0x1f122e4c2ef11c5 0x11b43a042c7858e 0x1543f4460b8e0a 0x18cc09386228e33) (w 0xdbe09e836e8e37 0x1da238ec3951215 0xc9c19282ef065e 0xdc43a4471f8402)) (q (w 0x4de0e0813686e3 0x1d563b081270d91 0x1586056856101dd 0x1dda1bec20106f9) (w 0x1db23b5c4b7097a 0x1dba3c0c71308da 0x14fa3c1c71508da 0x24ba147c28f1126))) (q (q (w 0xe0a3c2c2611126 0x8041f343838402 0xf8e10083e287cf 0xeba1d8c2010761) (w 0x8041d643af8402 0xf9610083e4875b 0xe1a1f0c20107c1 0x8041c443878402)) (q (w 0xe1610083848713 0xc8a1d9c2010765 0x80419243238402 0xc861008320864b) (w 0x1e8a193c201064d 0x804469478b8402 0x110e10084428f2b 0x1e82296c2010a59))))) (q (q (q (q (w 0x80429a47998402 0x185610086148a6b 0x1f023cfc20111e9 0x80428c47a18402) (w 0x4e10080128a33 0x15b22acc2010ab1 0x8043ed456d8402 0x15f6100857c8f47)) (q (w 0x1e9201dc2010075 0x80421447a58402 0x1eb610087fe8853 0x23f23d5c2010f55) (w 0x8042b947b38402 0x1a8610086a08ae7 0xdea294c2010a51 0x8042af437b8402))) (q (q (w 0x1ed610088f88abf 0x184a34cc2010d31 0x8042fb46138402 0xf3e10083ce8bef) (w 0xb6203fc20100fd 0x80433442d98402 0x2be10080ae8cd3 0x69224ac2010929)) (q (w 0x8040ed41a58402 0x19e100806683b7 0xaf2106c2010419 0x80406042bd8402) (w 0x13e610084f88183 0x134226dc20109b5 0x80447b44d18402 0x164610085908f77)))) (q (q (q (w 0x14f21b5c20106d5 0x16943d042018402 0x1ef62cd83868a7b 0xeb22abc2830aad) (w 0x9c1b047c185d6 0x1f1e15b832486c3 0x1dae3b580710d95 0x1f2e03280610af1)) (q (w 0x1e843e7c7f707c1 0x15e23ecc39b0fab 0x1c423edc0a90146 0xe6c3b5808d0b62) (w 0xf0c37287710eee 0x3b439a80d50896 0x1f6c03087250a3a 0x19740798639015a))) (q (q (w 0x95412981b68897 0x1c9622580ea836f 0x15340d4811f08b1 0xbbc05d8369020a) (w 0x1fdc2a7860505da 0x1b2c03385f70342 0x14d4296837d0852 0x1ddc03882830f42)) (q (w 0x1bec3a981870ef2 0x1abc23a876b0d1a 0x16c205dc3c3011a 0x6dc0638771072a) (w 0x115404683c30176 0x22c06986e50e6a 0x17843e5871101a2 0x15432e80f30c72))))))) (q (q (q (q (q (q (w 0x1dac39280cb01de 0x6bc37240bb8896 0x3540f3411f811a 0x686412879e830f) (w 0x1d120f3c0091329 0x44421840bb8176 0x112e0b385588853 0x5dc0ca819f0015)) (q (w 0x11663d8832288ab 0x1a362a1881f08b5 0x13a6274834306f9 0xdfa1d9c3430765) (w 0x23ca005c00b000e 0x144318421b8436 0x1d9a0c0c1810306 0x149c28c437f886e))) (q (q (w 0x7761e281dc886f 0x18c62a583f50b25 0x1462160c2c10f3d 0xf041f146cb917a) (w 0x1c8426186c68df7 0xa2c0e5816e8e4b 0x173428c416f82da 0x1543e3841e8e6b)) (q (w 0x4c436081bd02b6 0x7c4144827082b7 0x1b061e085c083e3 0xf923a9c09903fd) (w 0xcbc1f347778672 0x1f1e2c587a08f63 0xbbc36547dd8646 0x1ee2365c46d09da)))) (q (q (q (w 0x6bc35a47b988e6 0xf3413347e1811a 0x15d2133c1a90356 0x109a1e6c3970732) (w 0x7fa213c4ed0f8e 0x14a21acc35906ae 0x67c0a247e38796 0x1ef43d0419f837a)) (q (w 0x14b23dec4710576 0xdaa3f6c08d09d6 0x1b44a1436b88ce 0x137c25287b48fdf) (w 0x1fce23187a08fe3 0x14d2220c7350881 0x5f43e647358a9e 0x78c2ac47cd830e))) (q (q (w 0x11943d04559897a 0x116622c84868feb 0x2406d84c710d5 0x6e40a887b681b7) (w 0x220c1de415182f2 0x216c39f44c78776 0x1e2c40783848ff3 0xe123ffc615102a)) (q (w 0x1d0a3dec7bd10aa 0x1122400c175031e 0x20263a6880582f2 0x203e18a846b0f41) (w 0x207636f84e50ecd 0x1d24382826d0ca1 0xbf436c872b0e82 0xb4c16a848284db))))) (q (q (q (q (w 0xf6603883d885a7 0x4e40de826f0481 0x23436980d112ae 0x4e607883d9135e) (w 0x1b433880e70149 0xf6404686d30272 0x20dc07740a5935e 0x2ac1ec819d014a)) (q (w 0xe6c3cd40a5935e 0x4e603680ec8157 0x1faa120c39b07c5 0x102c0c943e381b2) (w 0x23b428e85b68327 0x1384403479b92d6 0x3542f2481f8b6e 0x1ee614987b88bcb))) (q (q (w 0x215a40dc81b0149 0x12c4440483388ca 0xb1e15582c6906f 0x4ea3c2c4eb0f09) (w 0x1c0438f413b88e6 0x13a625d84e88e03 0x14ca38fc4b50fb1 0x12c43f8453381ee)) (q (w 0x116623384588fb3 0xb6a096c4ed0259 0x35422a42db89da 0x1f3600487cc88ab) (w 0x772213c46d084d 0x11c404141dd89c6 0xcfe276833e8107 0x20ca3f8c1790371)))) (q (q (q (w 0x137c41b48338966 0xb1e15782c6906f 0x4b209dc2930275 0x118c27c412d8972) (w 0xf5e06e83d68973 0x13227cc4df0b21 0x1ac22a404d8012 0x109e25f842688ab)) (q (w 0x133a26dc46709b5 0xf0419f44cf88ce 0x159e2348566867f 0x164612a8253000d) (w 0x3640bb8139103d 0x3b240fc3150296 0x23740c8881f0f12 0xc540a580d904ee))) (q (q (w 0x1a1418782fe8323 0x241ae80a30aee 0x52c06c81630322 0x6143a44191862a) (w 0x20ec27685b6830b 0x4bc0da42ff81a2 0x13bc368412f80da 0xb2c08141b58dee)) (q (w 0x76416e839301a6 0xb2c20d41d986ae 0xa04229430f9116 0x18b43be85128503) (w 0x1cac0ee86508837 0x1b62229c7490db2 0x150a276c74909ca 0x13be15d84bf0a4a)))))) (q (q (q (q (q (w 0x13f63d284fd0f15 0x1b3a289c1970371 0x7ec250452589c6 0x12c180477d86b6) (w 0x1e2643d87388603 0x1c143a083710d95 0xbbc3ee46cb8e56 0x207e1b587728fbb)) (q (w 0x63e1918907031d 0x10ee21d893f0645 0x1d2241cc3c10e29 0x21b241ec72b09c6) (w 0x14961bf81270a4a 0x1d9241cc8390e05 0xe0a422c71308e2 0x22141de484f8576))) (q (q (w 0xc6417943bd8776 0x20400c83050086 0xe141d683af106e 0x137c40b87fd0bce) (w 0xe6c1e083430962 0x111c0c9844c8033 0x206237844a8087 0x1b4a0c9c45f0e1d)) (q (w 0xcbc37142f38c52 0x1894272863c860b 0x23c08184a08897 0xbec1c783b9128e) (w 0x117e1db83571202 0x18a632384e50cc1 0xc84183829f0af9 0xa3e0f1828e860f)))) (q (q (q (w 0x76e02d81c503b5 0xc8a29ec53d07a5 0x59c033432385de 0x197c1bd86568afb) (w 0x207c3a348518cb6 0x144a7481f8e26 0x59402e813a90ab 0x78604f81e080bb)) (q (w 0xe3a42bc3f50b45 0xd3a42cc3510746 0xfd416282e5071a 0x1a3c1b689a6858b) (w 0xe6c3d2434f86a2 0xe360b387b886db 0x223a42dc35711cd 0xa2411e485d8fae))) (q (q (w 0xeac17282b4847b 0x138c1e0871e85cb 0x2186197864a8757 0x13843f948658cb6) (w 0x5f4467801a8fe7 0x138c314865d0c9e 0x138432c866109be 0xbec327401b8cc2)) (q (w 0x85422a48678cb2 0x21a60bb80030bca 0x138c27088670035 0x113c34b86588037) (w 0x122405f88e5037e 0x1944197866108ce 0x35c02583ba90cf 0x25f41cd80150fd2))))) (q (q (q (q (w 0x197c29487a5077e 0x7dc2338651065e 0x10e432b486f80e2 0x71426e88a70352) (w 0x184192861d056e 0xcbc233865f00aa 0x1c7400a41a98ca2 0xbf41d5837d0b62)) (q (w 0x3b406580d70c9e 0xcbc330865f0352 0x162440585270ca2 0x119c03881f70a32) (w 0xf1c1cf85b08353 0x10ac21f82d28873 0x41623381050742 0x1a5c101815b00bd))) (q (q (w 0x113c49d817b04fa 0x18fc26786690cb2 0x1e7c412832f0c92 0x10e43d087f70b12) (w 0x109432b86610ca2 0x149c0d4864310ce 0x119c03881f70a32 0x122c3cc405f8cbe)) (q (w 0x2d20adc4570922 0xf740ad8487037e 0x10ac216805f02d6 0x21bc0d4864310ce) (w 0x18fc32985190a4e 0x1914233865f0c92 0xcbc330807103ee 0x21a4321405f8ca2)))) (q (q (q (w 0x195404682930c8e 0x17a0adc0710c8a 0x192c330815b0036 0x17e1c780148037) (w 0x23ea00dc01b0cb5 0x56e2d1835d1196 0x3aa0d4c39b0f31 0x192a049c0930b46)) (q (w 0x1ed2101c65b08ce 0xbf41cd83ab0996 0x1984327865f0ca2 0x196c10186150f22) (w 0x2340fc81f70946 0x193c0fd864709e2 0x12bc1a7864d02b6 0x24c25081f30936))) (q (q (w 0x2402049c01b000a 0xb443941f38696 0x17b409e89cc83f3 0xbd446588d484fb) (w 0xa4432781fd04de 0x44408783ab12ba 0xb2c16489970c9a 0x198432f86550062)) (q (w 0x1914149865110ca 0x9f4321846900e2 0x196c00d80930b1e 0xd7c1da80f08063) (w 0xab416f866711f6 0x196401886090556 0x196c32a84230f5a 0x7e42f6866103ee))))))))) (q (q (q (q (q (q (q (q (w 0x190c149865110ca 0x6c049858f04fa 0x163c45c80710c8a 0x190a018c01b0126) (w 0x196431481270f6e 0x1ea43f987f5082a 0x119433085990b36 0xac01780ee81e3)) (q (w 0xbe00d80930b1e 0x1c404681af0c8d 0xaec07883868523 0x197c212839b0c96) (w 0x3c405e801481e3 0xce32d8033013a 0x193c17e84e30fa9 0x21941c8885b072a))) (q (q (w 0x9c32d84650cc2 0x195c01782910066 0x19140fb86510062 0x6c049858f00e2) (w 0x214429386028067 0x109423285190e3e 0x197c1cd865b0cae 0x13dc3c980aa81e3)) (q (w 0x1194078850709ea 0xe6c32d8657084a 0x193443080ab8cbe 0x7dc32d82910066) (w 0xc4328866100e2 0x1f7c02286588067 0xa4c32382bb0c86 0x1954055808d014a)))) (q (q (q (w 0x7dc322865b0cbe 0x195c328866100e2 0x1ff43e08446808b 0x110c32c85a9089e) (w 0xbf4271891d07c2 0xd5c32583950c9e 0x540f983910676 0x4740168861008a)) (q (w 0x1194212802f0066 0x163c32f80310cae 0x198432d801b0126 0x138c26d402f8ca2) (w 0xd5c32583950c9e 0x2ac00a81f30722 0x218421082910cae 0xbc01280230042))) (q (q (w 0x1c40fb86610ca2 0x197c049858f0cb6 0x57c21840218036 0x14c417e402385d2) (w 0xe542834025877e 0xedc2c783bf0d66 0x18a400d865f0aee 0x1aca017c4e30c9e)) (q (w 0x163a018c655074a 0x111417b8031007a 0x18a4271864f005e 0x2ac00a86570036) (w 0x192c197802107ea 0x115c24586b0805f 0x120c09185750922 0x17d42df83a10b2e))))) (q (q (q (q (w 0x185426d84390bb2 0x195c212802f0a5a 0x192431f865307ea 0x191401083eb0cbe) (w 0x192c197846700e2 0x193425481a8805f 0x6241db848b0a46 0x5ac471843d05d6)) (q (w 0x10ac2e683bf05fa 0x1eb428c84cf029a 0x1964270845105b2 0x192c233832f005e) (w 0x18fc32980710c8a 0x841f5865f0c92 0x6ba017c6610ca2 0x10641c9403180e2))) (q (q (w 0x176c11f403386b6 0x163c09f88d90596 0x195c05c83f50066 0xbc25981f70902) (w 0x8400d865f0522 0xe541cd805e8043 0x86010865a805f 0xce05380b10b1d)) (q (w 0x6c01988210b1d 0xf438b87e8807b 0xe6c00a8033005e 0x19441ca865f0036) (w 0xbe19d88368037 0x5ac49d83550915 0x91419785b10872 0x135421586050bb2)))) (q (q (q (w 0x1f62019c52d0bea 0x14b42d483e108f6 0x121a01ec4b109be 0x122c27f818b10ca) (w 0xf41e3816b1276 0x17d430284d50856 0x1e5429682450bb2 0x196c32884df0406)) (q (w 0x1c432286610292 0x1974258801b0522 0x18fc329865f0042 0x2dc2d3401b8c92) (w 0x36410c4021817a 0x2b416e81d901a6 0x12f43b584c3002a 0x12dc3ac82270fa6))) (q (q (w 0x169c1ad8916807b 0x1d6444b85ed069e 0xfd42618015096e 0x89c3e984bd0ed6) (w 0x11626180150fd2 0x17e26187e90029 0x71422c84350abd 0x1ac31d803b0666)) (q (w 0x24e02a851100c2 0x1b9a055c0cb0fd5 0x238c0a383eb0efa 0xadc19385850b96) (w 0x842d3835b0726 0x1a403280610076 0xbbc02a850d0a22 0x12f43b5805f0e26)))))) (q (q (q (q (q (w 0x1143b684c3002a 0x89c1ed803d0606 0xeb2030c4b70ee6 0xa9c03e834d0d5a) (w 0x2394036842f0b4e 0x176401d85710b8a 0x7142dc85370b3e 0x24c2c288490392)) (q (w 0x10ec19184590236 0x1144030863b0666 0x1c4c17783db0ee6 0x1143b6805f00aa) (w 0x1434288803d0606 0x130c26084b70a0a 0x1f4a01ec4bd044e 0x19cc4004045844e))) (q (q (w 0x14ec036866c80bf 0x208c22d406181da 0x2e63d787e08127 0x2524051809501d5) (w 0x3a2078c3f50942 0x11340bd81b30aa2 0xeb41d782eb0196 0x46e1fa80f10676)) (q (w 0x1b405487a701d1 0x215c44a80de81d3 0x16341c240df87ea 0x205406f80eb013a) (w 0x46c07885a10676 0x144404680e90a42 0xea41fa838100e2 0xf6403884e3035e)))) (q (q (q (w 0x24bc37340e98782 0x212c2ca80e1104a 0xf041a188290aca 0x22a414240e1811a) (w 0x2742f0862501e6 0x163404683d901c2 0x6bc1c0808d0dca 0x1b7a070c07101d2)) (q (w 0x1c404680e1035e 0x25c079860c81c3 0x3ac02a89730c4a 0xcbc05687e90ce6) (w 0x1c405285150dc6 0x5401883d9011a 0x17bc41b40e181c2 0xd0c11582291052))) (q (q (w 0x17fc00c87ce81d3 0x3a426c855d0bea 0x1444373858d094a 0x1ad433580150782) (w 0xa4200cc08d00e2 0x5ec33640e181c2 0x2344b98943033e 0x2dc07740e980e2)) (q (w 0xae4454821c81e3 0x21243fe87a3064a 0x145407983e50b52 0x23436d866b0782) (w 0x1b9432380a50662 0x154034862510aa 0x23407480b701e2 0x3a6070840f07b2))))) (q (q (q (q (w 0x205433280a10711 0x1a342c383970732 0xaec288881b0a86 0x1992078c343014a) (w 0x167c2d483ad11d6 0xf0427185851092 0xf3404988ea8237 0x46c19082ed0cca)) (q (w 0xd0c05282bb0a2a 0x116c41183e08127 0x15c00080930732 0x29419880f100b2) (w 0x10cc00c40578782 0x1a43e1401981d2 0x212400985ba80b3 0x8bc18b85a907e2))) (q (q (w 0xaec28a851107c2 0xcc42c68013814a 0x1f400c80590c4a 0x19ac1e083d90866) (w 0x5404686b50da2 0x294070807101d2 0x27c02b80128033 0x1444198858d062e)) (q (w 0x1b6c33583c10866 0xaec04686b50da2 0x29407080e9002a 0xcf4077401380e2) (w 0x18940e8806312c6 0x23400c89730026 0xfe2009c3d900e2 0x1fc4255851303e2)))) (q (q (q (w 0x6bc009401982f2 0xc436c401380e2 0x1b62009c08d0026 0x15e32385170ec6) (w 0xe542c682b71241 0x1b641e0891d0c02 0x1b8422880a505de 0xcfa031c08d0026)) (q (w 0x1b6421286df0492 0x1b9c052851500c6 0x18e04680130dc2 0x71c2f187f700ad) (w 0x6fc0e886250666 0x1b841ec83a900c6 0x1b8c052808d0026 0x6bc009c0e7011a))) (q (q (w 0x182c29e405780e2 0x10f2031c7410e0a 0x15e203ec0f701f6 0x243f2409381aa) (w 0x1cd40d340a580e2 0x1dac388824f08ea 0x4f403681bc81c3 0x39c06a810281cf)) (q (w 0x24442bd878704ea 0x39e4dd83f902f2 0x3aa074c071023d 0x3b2078c09101a2) (w 0x75414d411b8f96 0x47a08dc11b023f 0x46c06a857911da 0x1c435381ff0426))))))) (q (q (q (q (q (q (w 0x24c07640f181e2 0x24e41787cb11da 0x61c06c87db01d5 0x29208dc16302a6) (w 0x3ac07687db0092 0x1dc40e280e0814b 0x1abc074827102c2 0x1a72070c63901e2)) (q (w 0x384145857b036e 0x46c05280d50af2 0x24e078882f0126 0x2960e288350eed) (w 0x38629482050ef1 0x1dac35784750176 0xcbc3b840f181d2 0x24c20b80f10237))) (q (q (w 0xe1a049c7110e8a 0x1eda078c2bb0736 0x1f8a08fc02d004e 0x382091c467065e) (w 0x2ee05d80e90ed6 0x2ee05d811b0e21 0x58c20b80e70125 0x119c3b840938176)) (q (w 0x24e3a280930e22 0x125a05dc4b506d9 0x146c2b581df0682 0x11740a185d10ba6) (w 0x5c0c6814d08fa 0x6ac24a82d5007e 0x1ea429a854f1306 0xc243cf85e90a32)))) (q (q (q (w 0x5e23783ed0882 0x151201fc2830c25 0x1722070c46d0f8e 0xa0c2fb40e787da) (w 0x46e4a8809281d3 0x18b43a181db0e09 0x2004351873f0d7e 0x18dc02d870e827b)) (q (w 0x50e19981da827f 0x51e038803d0d99 0x52610a875908a9 0x1db439b83130fb9) (w 0x252c097856e82bf 0x9d40a487d70eb2 0x1a9a097c277042a 0x9d4002812f00e2))) (q (q (w 0x5243c385a68293 0x1734073877282d7 0x1d94389877b0a32 0x51c422812f0126) (w 0x39c435873681cf 0x5242d380990eda 0xefc281877a8133 0xc9c15d87270c82)) (q (w 0x664285815100aa 0x79440282eb089e 0x162c3028099042e 0x51c38987a10a5a) (w 0x4bc1fc88450eca 0x9e40a485a703de 0x6bc097852f02d6 0x2660a485a703ea))))) (q (q (q (q (w 0x4bc04c80711251 0x15bc13a409984ee 0x244404c40e782f2 0x181a073c17901ce) (w 0x1d1a073c0e700da 0xbc40af412f8662 0x1c4366803d025e 0x1c4c3c085a70c76)) (q (w 0x154036806b00d2 0x58a073c03101ce 0x2400281910fae 0x51e42a8092825f) (w 0x127434786110be1 0x1c320a4c1fb0b46 0x1d7a0afc71509c2 0x57c15d899109c2))) (q (q (w 0x25a400986e882d7 0x10dc2444013811a 0x3d4105418788ce 0x25ea07bc0f701f2) (w 0xb6207cc71b00b6 0x138c38a41899002 0x6661ab8092831b 0x24a0d3c1ed0125)) (q (w 0x127c04941a9893a 0x6f61fa8092836f 0x24a0e2c48d0959 0x12341f941c98fae) (w 0x77e24c809283b7 0x24a0f6c48d03fd 0xd7404941ef86a2 0x7de1ad809283eb)))) (q (q (q (w 0x24a0fdc48d07f1 0x23ec04941ff9196 0x82e48b8092840b 0x24a043c0870125) (w 0xdd404942138d22 0x86610c8092842f 0x24a210ec48d0fc9 0x12344bf4229891a)) (q (w 0x8be4ae80928457 0x1aaa11fc48d0d49 0x2524049424f891a 0x9de16e809284eb) (w 0x24a03bc0770125 0x12340604285919e 0xa4624684168183 0xf5a153c48d07a1))) (q (q (w 0x12342d942ad891a 0xb2624683608573 0x24a026c04d0125 0x77404942d38b46) (w 0xb56345809283bb 0xac20c0c48d0301 0x123410d42b1891a 0xb7642980928437)) (q (w 0x1f3216fc79d0125 0x12343de42e9891a 0xbd6246836285db 0x58a0a9c48d02a5) (w 0x7640494163891a 0xbde229809283b3 0xef2181c8310125 0x117c0494309891a)))))) (q (q (q (q (q (w 0xb1616280928627 0x24a11ec23d0125 0x215c04941f183e2 0xb961728092862f) (w 0x24a06fc0df0125 0xd3c049432590ba 0xcf642c8092864f 0x24a19fc48d0ea5)) (q (w 0x56c04941f383e6 0xd0642d809282b7 0x24a092c1250125 0x18c404941498292) (w 0x1b642b682f68127 0x1e7c412859f1006 0x138c02b874308ce 0x1d221a5c7490e56))) (q (q (w 0x1d1a1a6c72b00ae 0x40c4dd434f8b9e 0xc921a8c0d101aa 0x1aa422a891103f6) (w 0xd4410a816f080e 0x1fbc4dd835582f2 0x15c1e2853c86af 0x12f4403805788da)) (q (w 0x1c42da85e50196 0xd5c2db82ff1076 0x3443f780d50ce2 0xf1416d42ff8fd6) (w 0x4040d488070946 0x16dc33882ff0d3e 0x3542f2883b0206 0xd5c3f580cb01a2)))) (q (q (q (w 0x1fc13141a98fde 0x139406783c50506 0x1ac0bd819e80ff 0xe6c39b40cf8006) (w 0x11bc01d419f8e56 0x208c1ea42638a2a 0x12c4212898285b7 0x1b4c25e836a85ff)) (q (w 0xd5e37186d90d6a 0xfa040c1e30101 0x205430a403f8796 0xde21adc4bb1052) (w 0xf820e7c131039e 0x2540db435d8b52 0xd7e0de89ba836f 0xd861e084e30a51))) (q (q (w 0x19f2194c32907c1 0xd8e2ea851d108e 0x9ce00780f304e5 0xdb632c80f30c69) (w 0xcbc0418369109d 0x24413b4083902e 0x46e10c811b05a6 0x194210cc4670dc5)) (q (w 0x1b2a169c7050696 0x10242ce434b869a 0xc741f042af855e 0x1ff440a85a907aa) (w 0xb6c247431d8b42 0xc741d6831b063e 0x17ac30a42db8686 0x12ec16d82508637))))) (q (q (q (q (w 0x35411442518782 0x13a418e83ae85b7 0xd4062431d8686 0xc7e20382ae806b) (w 0x19c20abc1570e8d 0x20ec1d985b705de 0xd360b180cb01a2 0x19c42cf846d0f3d)) (q (w 0x12ec068834d0b6e 0x35429d434d82c6 0xda44b3834c86d3 0x3b403881af002a) (w 0xd3408f8350869b 0x14821a6c0ed01de 0x1b4488813103b6 0xfa435482ae86a3))) (q (q (w 0x24aa157c28906a2 0x6bc4dd833305b2 0x25bc354800f0552 0xabc0df81cd104e) (w 0x1c400a84bb0512 0x76a007c34d00d2 0x86c14d428986aa 0x6cc0d8821b80e2)) (q (w 0x3c03682890a42 0xf6401d400f869a 0x1820d9c00f0363 0x35c336406192d6) (w 0x684104428981a6 0x54c1ad41a188c6 0xaa61e586548413 0x102408984071191)))) (q (q (q (w 0xc0c09081ac855f 0x11cc4d041218232 0x101c08c803b1192 0x1c420481170226) (w 0x15d42458566869b 0xd34231880886a3 0x84a1a6c40b080e 0x1cb41e080850352)) (q (w 0x1d64159840d080e 0x1a541a6852d0c0a 0x84e08c81170226 0x1a540d082790cc5) (w 0xaa408c81170226 0x46408b81130d2a 0x165c09b82308553 0x49c27388e903ae))) (q (q (w 0x26842538303084a 0xec46484b9010a 0xaa439682130782 0x10241fe840708a2) (w 0x1c436186f30cfe 0x46408b81130d2a 0x14b430285d90eb2 0x2161a685350ab6)) (q (w 0xcbc21c810506a1 0x7042cb88330e12 0x26843dc8425024e 0x112401d82af02c2) (w 0x16fc042874d100a 0x16a42ec85f50a9e 0x101c29685350c2a 0x1bcc33f840b07fa)))))))) (q (q (q (q (q (q (q (w 0x44c34a80710d86 0x1d641a68119022e 0x263c4d040858ea2 0x1c2418f82eb065e) (w 0xd6422386750b5e 0x6b4396874d0676 0x13ec27184e10606 0x102c203834d010a)) (q (w 0x45c089869500e2 0x1d62042c7510232 0x41603886c3096e 0xc608280310109) (w 0x19fc1fe80330f29 0x41434a86c30de6 0x46408b841104ca 0x48411f87590226))) (q (q (w 0x1c2423380710062 0x236c05f40338ea2 0x1bcc33f824509a6 0x1a5420884390d86) (w 0x44c08c811704ca 0x1fb42ec85f51236 0x48411f86dd08ce 0x1c2419780710062)) (q (w 0xcc1d08751020a 0x240c3a540338eb2 0x156c01986b10a1e 0x119c3f685350bea) (w 0x4843ac823f0e12 0xc436e82650822 0x101c08c8751020a 0x1b0c20481170226)))) (q (q (q (w 0x1dea018c73d00e2 0x78c340403385f2 0x15a433683ed0c2a 0x1dda042c5b70c36) (w 0x188c35e86450786 0x52082c6bf0d92 0x27415b838b0712 0x3e446141138676)) (q (w 0x3e60bf84950a6a 0xe9208bc0310569 0xc43e241198062 0x4de018820a8243) (w 0x1a006c0310019 0xc410b40078062 0x75e018861e835b 0x16b2105c03107d1))) (q (q (w 0xc413b42138062 0x68e01881a2842f 0x762005c0310015 0xc42c841d98062) (w 0x8fe01882e48463 0x46a00cc0310031 0x25ac4c940318062 0x1b4034818f0cfa)) (q (w 0x1e842c5805500d6 0x2343a084630bae 0x8d208dc7050db2 0x1afc0dd811d04b6) (w 0x23430a87fb00e2 0x1d0423185d70db2 0x1d241e7870484b7 0x96c0df81d10c5a))))) (q (q (q (q (w 0x1d0436c808d0e86 0x1cac17e806284b7 0x1c40d780d9030a 0x46c3a142658196) (w 0x96e132825b0237 0x162c0c782f11325 0x6bc09787a10e86 0x1b4034867d0236)) (q (w 0x1c43a0805500d6 0x96c07687050c16 0x46e038884080d7 0xc04012406b80d6) (w 0x2d433e87c305e2 0x1d0413c82970342 0x259c0c287490236 0x6fc0e88188830b))) (q (q (w 0x1d043a181850536 0x1ac3a482430236 0x2340d786d880d7 0xe1a035c07100d6) (w 0xec411183190142 0x166c1ef832d06fa 0x46e26187a10b4a 0x1a6413181670881)) (q (w 0x10cc0da82a3053e 0x226a0c2c6d1011a 0x62615082a309d6 0x63e1c1839b0de1) (w 0x22420dac5bf0c29 0x1be423482a3053a 0x137c25287b28447 0x1bc212dc2a10546)))) (q (q (q (w 0xa7c14e82638efe 0x9de2c4826284cb 0x186437842a98a32 0x1bf2157c2a1053e) (w 0xa7419786210736 0x130c37882a1053e 0x1be423486eb0dda 0xabc37f42b38d36)) (q (w 0xc9a157c4690dde 0x6f43cb813703e6 0x1fcc11186f70dea 0x1dfc2c3858b0b7e) (w 0x1bfc12d81990de2 0xa7c14e82af0dfa 0x7ce37c84690526 0x7cc12dc4b70df9))) (q (q (w 0x7ce34d86eb0566 0xa7437784f10551 0x98a154c469053e 0xabe2e182638b16) (w 0xc40de86f50446 0x89c14f829d0552 0x1b4437c869b0526 0x7cc12d81850dee)) (q (w 0x624275831a830b 0x11a4149825b030a 0x7cc36886f90d36 0xa8414e818e830b) (w 0x16620c4c6ed0986 0x61437e818904ee 0x1bac37c829f053a 0x1bf41578404830b)))))) (q (q (q (q (q (w 0x1bd4151829f053a 0x98a0c7c6eb0df2 0x1bac37c829f053a 0x88e11381ae83e7) (w 0x1baa131c4df0dfd 0x6242cc858904ca 0x13c437e86ef0062 0x89c0de835f0da2)) (q (w 0x1bfa0c2c1850df2 0x98c0c286f709c2 0x88c3684185831e 0x119c3754189811a) (w 0x6140c486f90f42 0x1ada0c2c25b03e6 0x23220c2c18500e2 0x6260de8111034e))) (q (q (w 0x624021813503f9 0xa42021c1bd05be 0x51209ac15307c6 0x2a0a2c7b702a2) (w 0x5e40a88195042a 0x4be09783148017 0xb2c08080dd0629 0x66410b8393012a)) (q (w 0x20320a8c14b0322 0x6b208bc117047e 0x62600182cb058a 0x1e2c3d283c30aa9) (w 0x7dc1938136831f 0xb4a09bc1bd0012 0x10a402141919082 0x4440a0404383fa)))) (q (q (q (w 0xc440bd8043045e 0x7bc08b82ab114a 0x4dc13581bd04ea 0x7bc1c740438312) (w 0x10a08bc23f022e 0x6f41358311099a 0x1c40c48137022e 0x4dc07f8051010e)) (q (w 0x6f408b88a50312 0x1844b382888087 0x1c404680b90026 0x1a0a009c071035e) (w 0x14607a80fb0476 0x4c25f81b50825 0x21e1cd83e680c3 0x2361e5828309f1))) (q (q (w 0xa140de804f0ac5 0x8b41c4404f82fa 0x1dca05cc0130f56 0x93c26c40f5849e) (w 0xc8a08bc7730b8e 0x4de38787690a96 0x5064b587bf0e85 0x152a0bdc0130639)) (q (w 0xd720bec59301be 0x5f40c7852d0236 0xe0426185c702f6 0x32c399874f0d12) (w 0x1c3c3a1865b0bfa 0x162c380411b8026 0xe4c18b87a1056e 0x25c399814702fa))))) (q (q (q (q (w 0x4c387896b0bfa 0x8341418774828f 0x3cc046877282f7 0xe3c31b83950eea) (w 0x5ec0e1803b0bc2 0x46c391803d028e 0x32c05180ef00aa 0x1434f86e3012e)) (q (w 0x1b24416865b12d6 0x4c3a1814100e2 0x23605b80428077 0x8d208dc0130355) (w 0x4c3c541418026 0x5ee009852c828f 0x14d20bec0130b61 0x4c30a418f8026))) (q (q (w 0x69e009879e832b 0x14620d5c0130f41 0x4c46b41ad8026 0x6d60c2851e835f) (w 0xc32000c1850001 0x6141a241ef830a 0x8560c2882a83e7 0x217a10bc1850a35)) (q (w 0x61424842238026 0x8d600987a4845b 0xb5a11dc0130f59 0x4c350425b830a) (w 0x996009852884c7 0xe7213ac01306f5 0x6144774277830a 0xa4e00982d8850b)))) (q (q (q (w 0xaf214ec0130991 0x30214fc1850026 0x4c25c40c18026 0xa8e00984da8543) (w 0x1eea154c01309a1 0x4c1b542af8026 0xad6009837c8567 0x13a215bc013099d)) (q (w 0x4c38f42bd8026 0x99e0098266858b 0x1f8a169c0130fb1 0x4c21342d78026) (w 0xb9600987fe85b3 0x106a176c01305d9 0x4c40742f98026 0xc3600984fc8607))) (q (q (w 0x207a160c0130581 0x4c0f043118026 0x29600980a483c3 0xeaa031c01300c5) (w 0x4c09143198026 0x61400980168247 0x61e0098186802f 0x2ea070c01301c1)) (q (w 0x4c07c40bb8026 0x946009825081f3 0x21201fc013007d 0x4c1ab40858026) (w 0xc7600983608637 0x20a0d0c0130341 0x4c1044083830a 0x61623683228027))))))) (q (q (q (q (q (w 0x782104c4bf109d 0xea400941e18986 0xc7e038821c8027 0x3c2191c47109dd) (w 0x118c17f40f18966 0x20625e808085ff 0xbe2060c4b10181 0x6a400742f988ce)) (q (w 0x2e625e80b8801f 0x852042c0450109 0xcc1f34217842e 0x1e22193c8490b52) (w 0x28c40380cf01ae 0x6c44b380ef01da 0x150c19080550a8e 0x11c42078331064e))) (q (q (w 0x89e11387290576 0x89e11380710d9d 0x143c31e814f114d 0x1fec0e887750a66) (w 0x15642ec827f04f6 0x1d6c3f685f7032a 0x7a40658039033a 0x6fc08e84330cc2)) (q (w 0x1b3c25e86e903c6 0x1c406780df0e2a 0x79c30780d701aa 0xe423387748073) (w 0x2ba01cc7830e2a 0x1ba43a480f30672 0x198406b873901aa 0x74431e87750072)))) (q (q (q (w 0xe60f3807107b6 0x10612f804104c1 0x9aa06fc0690c4d 0x119c2bf402d805a) (w 0x119c313414f8ce2 0x3cc10141e78c6e 0x119c07a41e783ce 0x119c39940f590fe)) (q (w 0xe7c0a342038e06 0x1d042a9874284bf 0x6f446442618db2 0xdc053810c84f7) (w 0xd400340a78222 0xa6a003c0b10462 0xd612a80c502b2 0x175c36c8541031d))) (q (q (w 0x26c00340b18e82 0x4460fb81b6800f 0x4060818101045d 0x11c2ea84af0222) (w 0x2b419e87eb0fd2 0x444003810082b3 0x11c056833d095e 0xf82003c7e90fd6)) (q (w 0x221c17c41b785fa 0x153c0db87430e0a 0x70c0bd818f0b52 0x244a0dbc8010362) (w 0xfdc0db81e90516 0xa720dbc071045e 0x63c15a854f10da 0x9bc17e88a50296))))) (q (q (q (w 0x107c0db81fd03be 0xcec003810f0862 0x239c0d881c3072a 0xd0416387170242) (w 0x40403680290056 0x1c401e84af0222 0x1fac06587e9008e 0x3940568159067a)) (q (w 0x1d414d400780e2 0x44406280a70442 0x94c023810d0116 0x31410f829a80eb) (w 0x1b400f811183aa 0x1c12980750baa 0x1e05687eb0fd2 0x99a03ac2530221))) (q (q (w 0x7ec06088891346 0x3141218811083e 0x63c2a780750136 0xe8c06c83b50386) (w 0xb2447381b1072a 0x7c014802b0e2e 0x1c400285d500da 0x1fa40238055015a)) (w 0x2c1350fd6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1841990940500246534),(2,118206560649331),(3,1761394),(5,1058448728514576526),(6,98967590600851),(7,8523238031402942226478),(9,4243246582945892982806),(10,1753174),(11,11327998195403995034260151152720303148608314982434),(12,1058472368820052110),(13,28),(14,130868802688602808906743815),(16,118207634555000),(17,1908873),(18,13557194845),(22,1058437731787620490),(23,13651540942794041221170),(24,8338914727845095194738),(25,14362312793),(26,103365435637908),(27,6789158506335818612870),(28,96217670443132),(29,1204336),(30,974903),(31,37783396492997436218236957),(32,11585104750433446281227),(33,1058472920454709362),(34,15436013623),(38,8080642274973436698738),(39,1058472918575571058),(40,108207346889268452538310691),(43,309521886412756851503273320474),(44,11745255569),(46,36876037883342183842832395),(47,14429839441),(48,36876296250373398602637350),(49,70726661984487330613518362),(51,36876591425276533602074650),(53,15704907872),(56,183),(59,8338910223695174844530),(62,13355992209000642732067),(63,940939013525403961419945697309),(64,36876480731300742438445082),(65,4605264516216032274536673765187844167745265698),(66,38884584291475454665116174380178227255),(67,12987052816778589241376),(68,106390084321065885076029457),(70,1058472920454684786),(73,15234646127),(76,8486344543255389225080),(82,2292184661341127079820912601735182),(83,64986552021338349334773894),(85,1761307),(87,292187098310467369028666261533),(88,579412157790097099043658653710),(89,129207382007947),(90,11812593803),(92,6936868843000473018281953585455155),(93,36876702105761318703857696),(95,13577312604388730871887),(103,1058472368484507787),(109,1053962721878720659),(111,96216864636944),(112,36876591411782778559782982),(114,1490998),(115,102816082419832),(116,309521886412770344708023230490),(120,103367622153040725921095702),(122,7852679279),(123,35667370210051597132808206),(124,569507429509279189338343989290),(126,91819019944070),(127,94018043199622),(128,810728206537638002),(129,124804368777350),(130,12987489712675513352224),(131,14905419600110310195234),(132,92918531571846),(133,95117554827398),(134,99515601338502),(137,1540347084393341046),(139,13872915378628744577080),(140,14564384972),(141,11142328842320922066958),(143,1058448728514551943),(145,309521886412783876399572451357),(146,8671010163816297185394),(148,11585037196439035723823),(149,100950619158621597882466351),(150,111829881547431942942285874),(151,15704678523),(153,12765709902292852490266),(154,14429413491),(155,12323478945129543893006),(156,11745312903),(157,4501469454986473979918),(158,8486322024705751253079),(159,79172353777679),(160,11437512781245968597014),(161,34155954825249060334985233),(162,71032878246906568029356166),(163,36876591425296876782157856),(164,124257364500594),(165,15705260155),(167,80273610948719),(168,8634116676217560064114),(169,14630740083),(171,14630715485),(173,124259511984242),(174,1585346240181887008),(175,15704481870),(177,15704481907),(180,108202661326189092844003375),(181,1053968764896993351),(183,12550791341),(184,909419),(186,9664471121),(189,227057339383918),(190,36876591438807675664269391),(191,15435948079),(192,70730241085226080816947315),(193,1053937981860438154),(194,12322906976431257542670),(195,36876591438811523149586480),(196,1058472920454586482),(198,8255135822),(199,237502699847790),(200,119859251167328),(201,126451354099783),(202,230905630081134),(203,129207784317098),(204,120410953375858),(205,126458199982199),(207,119852807954519),(208,37783433399998032458252348),(209,98967590625448),(210,4501469454986541129742),(211,228706606825582),(212,14429937839),(213,235303676592238),(214,233104653336686),(215,4353913537139225280591),(216,1425454),(217,8523359635189950996526),(218,1823976541990764550),(222,129208120270962),(225,909359),(226,16443408499),(227,13577366650333239574576),(228,842271545871089778),(231,127005338443921),(235,98968060395688),(236,8523418199580178825330),(237,15705333875),(238,37783285808029393930903581),(239,124808731189362),(240,11437373171306787553299),(242,8670987648018593210506),(243,79172287078433),(244,14631256187),(245,1693419988264460376),(246,819754100241612915),(247,500916249596007452945182747866694723174472),(248,102816485294194),(249,1824012830304206920),(250,120410684416114),(252,127008760848519),(253,15436898419),(255,1017933926604423282),(256,4442347877523585040137674163486742),(257,14630641754),(258,124259042738290),(259,12483256432),(260,12618036865563303231567),(261,810744701695393960),(262,4243246565901516333082),(264,120410617757883),(265,851283145722814632),(266,1747451636638908488),(267,247613398103517339262421909510),(268,102262031114298),(269,846779546095403123),(270,6899902032168378056819),(273,4243215057748501389391),(275,64682106605837034050551825),(276,6899902034917157068915),(277,648584874647511056),(278,309521584144435491191459741730),(281,11437499272096421175318),(282,36876591425296876513656864),(283,108202698242195238399959087),(284,15704481904),(285,4612217505313006092368),(286,102816485163122),(287,1058472920589369458),(288,12987052816778924843040),(292,12349472829),(293,14630740080),(294,11745312913),(295,66528306159728),(296,2535603292586240827927320664334368),(300,297137347494716228791800496162),(301,284383374490721734512147093666531290812199726234411042),(303,302093943945603180294874767392),(304,70729023199253961954942993),(305,1860049875405463639),(306,36876591425296876782092320),(308,128651249950798),(309,129202415288454),(310,1053962172055158831),(313,6641602578039987511329),(314,4501550553319300980824),(315,511805451490984386646572047264783700131874),(317,71032952232041246404968562),(318,127008761045127),(320,114852565098911132379734061),(322,14942425704640249831496),(323,116010557546642),(324,986390583378493498),(327,37783396492986988307603485),(328,12483256435),(329,4612217505313005895728),(335,168800327174175044371917928079354711703584),(336,37783433399999682128470108),(337,309521886523464344141573062735),(339,13651644583309428523058),(340,36876702141797263689318456),(342,8080637777418975797363),(343,309521886412770365601294319645),(344,70730241085215083955568755),(345,36876591438807675395760160),(347,2535603294400404419689998061371471),(348,102262836715616),(350,4243246583495850123290),(352,36876591452328371358941234),(353,111829881506892948957519927),(354,36876702105761319039459408),(356,981902925864427635),(360,33853022344527157685223464),(361,4612231017211601191004),(362,120960977100914),(363,309521886412770365600757448733),(364,3948067152569081397327),(365,842273197621600371),(366,1058472920119394418),(367,1058473471284396146),(368,126456051982451),(369,15638077608),(370,36390740177784071334019018552219271190),(371,14429937811),(372,8670811987839701573747),(374,56829162313792727170708869477579743254),(376,15705268371),(377,12483256398),(378,981904029939548275),(379,8043618150546892767328),(380,747768377314694175176274599974),(382,1785949),(383,108203325485551235583762470),(384,128657491845263),(385,1927669298811584630),(386,837722862441324602),(387,454635521241498863886101142189060144037958),(388,8080637785666051260531),(390,43525831043165871099543584),(391,127008761372807),(392,549505133156433952),(393,8670960626972531286130),(394,15704998011),(395,1058472916428152946),(396,37783396470472290853380176),(397,56221765776425469264478240),(398,37783285790007848596013088),(399,842266599142604915),(400,12322920481182758551622),(401,31435871731116696058249230),(402,71031291772857637833588850),(404,1585381974309830744),(415,950359589014364275),(416,986406525491798130),(420,11585609240461653770287),(421,1053962167491756074),(423,119854821253149),(425,14430150803),(433,120410952835168),(436,12550791307),(438,1053921484756230177),(439,1040428282691068039),(440,15704367200),(441,12483256427),(443,2941281),(447,126458467934310),(449,12618104419557713788998),(454,91277847448039477437923375),(467,14564376781),(489,12765628834750780792858),(496,1585320401323098192),(498,1585320401323032608),(499,1585320401054597152),(503,194620672491619),(504,194621209395299),(507,15705358563),(509,79170072092719),(511,94905289007684416478355482),(526,119856432111632),(536,15638003880),(549,102264246067216),(560,111829918476942290041921591),(565,15705358447),(571,8053858397),(572,6510321742),(575,7516987485),(610,981863889644150799),(611,120410215104666),(630,12483256416),(644,128652525133840),(654,14698029195),(656,1040455773099180166),(658,8486484158688973414439),(659,3481969),(661,3547451),(667,3187043),(668,783711556978466950),(669,11745312907),(671,11585118278274758623261),(673,12322888959833724805134),(676,12987052816778052313120),(677,1917039),(678,14020088505352482938909),(679,3547439),(680,116009685147786),(682,119853277724753),(683,20771662180282638974469816520144011286),(684,36876480744811541320515610),(685,3547447),(688,15436800210),(692,1035908187906162790),(694,940939013525403965817992208413),(697,299617157098853710880324583456),(702,302093036956077033001578782746),(703,80273610948720),(704,34156139369260888915304480),(705,1228939),(709,3514703),(710,117660227149882),(713,1884271),(715,111225787599531549473382477),(717,3514711),(719,3416411),(722,3514715),(723,80273610948728),(725,14698274955),(730,842273196279382070),(731,1053922586415644778),(734,100949475365906288218857546),(735,3449191),(736,12987016787981905813536),(741,3416427),(746,14429593735),(750,100949475365906288218857486),(751,8486470633048497086607),(752,11745280145),(754,102814740168732),(755,3383667),(757,3449203),(758,127008760782983),(761,770207355635908746),(764,1058470171944280203),(765,1040450275608019079),(769,911161652162949919973512552528),(775,129204361674891),(779,99517547561103),(817,14698381499),(822,837749804301860922),(824,80273610948686),(828,981864992377716826),(830,80273610948704),(834,8633918497494601515146),(835,1040455768535548038),(847,102814740168816),(852,124806650757288),(861,129207784128651),(864,106390084321065885076414496),(866,128655075237994),(874,12766200861174904094746),(893,12987070831177367224352),(907,118761685377159),(908,1761295),(909,8486322008206566809616),(914,1053959972763656298),(938,1035927977369919527),(942,309519165923789313519502458912),(962,309521584070553912365539541018),(964,1053962167894270027),(966,128657491705979),(967,126451421356128),(973,128657558478954),(984,12987016787981637378080),(993,1204366),(996,15436791927),(1000,14362787959),(1001,15436529783),(1011,100062068351030),(1012,1761422),(1013,1761434),(1014,1860051525008474171),(1015,14429839495),(1019,3514721),(1020,1053968764360220768),(1021,3449143),(1024,1179729),(1025,3416379),(1027,80273610948732),(1033,127005338452137),(1034,3449175),(1035,3383639),(1036,13355929156955920621615),(1038,126456320450662),(1042,3416445),(1047,1532051),(1049,13208413754460270542886),(1051,13651153631026661179442),(1052,119853277749326),(1053,102814740168794),(1054,14630740064),(1055,102816082477195),(1057,14698373255),(1059,14698602643),(1062,118207567519833),(1073,15704899695),(1077,1053962723422060682),(1078,8486484158686758821927),(1086,66528306159694),(1091,1035927976296177703),(1092,8670987639222433071242),(1093,127008090284167),(1095,1058448728716075162),(1096,886400735498758529246915125295),(1098,129207784136843),(1099,129207784038539),(1100,916112505662633731796509712434),(1111,120960977133715),(1112,986403777450991755),(1119,10335953035),(1124,8560329705972183711912),(1126,118211594494102),(1142,1187975),(1158,14497276114),(1169,111225787599529900205940815),(1174,96218408689806),(1185,14429569159),(1187,98416425255046),(1195,788210208669253766),(1196,981902926401323098),(1197,8523413684433464967302),(1199,120409074057386),(1200,95667176079409),(1202,11745280135),(1203,1433735),(1205,1794195),(1206,85221144526906),(1208,842269349062525062),(1212,11208343687),(1214,14630527069),(1224,126452159406151),(1227,127008760987814),(1231,5387097863744826122273),(1232,1035926881885814886),(1234,12617908281),(1237,15704383535),(1238,109412398870107956040917039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x143f585390fd1 0x1c03880e5097a 0x5f407980de803f 0xec17e81910036) (w 0x6a4105810b108e 0x1fa40238395003e 0x12f400281350fd6 0x954003807101ca)) (q (w 0x265c042401f8532 0x3fc07e826b04e2 0xcec04b833f0206 0x644194807a8053) (w 0xb9c423805305fa 0x5ec08186a90b52 0x6c416781c31192 0x464061801f0bc2))) (q (q (w 0xe3c1c98431072a 0xa5414c8029119a 0x1fac3f4804704aa 0x12f400280ad026a) (w 0x7e003807101ca 0x70c0be820d0da5 0xa60d8819104f2 0xdc0e985e10536)) (q (w 0x22c006803b05fa 0x32c0568071108e 0x12f400281350fd6 0x129413a89a0801b) (w 0x42c2d3857f132e 0xae081880701fa 0x11c01582e70019 0x1409a87eb0fd2)))) (q (q (q (w 0xa3401a400d897a 0x43c08482e70116 0x1fac3f48047015a 0x31c04b82868057) (w 0xac0068395121a 0x1405687eb003e 0x1c03880e5097a 0x17840148224801b)) (q (w 0x31c05381c5072a 0x2541a9803b05fa 0x43417388470116 0x2b4002800d04a6) (w 0x1fac06587e9008e 0x4d403880e5097a 0xbd41c94007800e 0x10c0a8400d8722))) (q (q (w 0xa60868100803f 0x41c1ef818b0a05 0x8b40f98483090a 0xb12015c4a70b2e) (w 0x135401583370c06 0x17642fa8247048a 0x69c0bd82a9104a 0x14741b6402b8736)) (q (w 0xd442185b6806b 0xd60a58315025e 0xd43b4817d0e19 0xf0c00380710e4a) (w 0x3cc31a879b0e62 0xe6c3b640358cb2 0x1c00a8035006f 0xd40a58264806b))))) (q (q (q (q (w 0x1c32021c7310786 0xd43b4876f0246 0x1b1432c879b0296 0x152c157405380e2) (w 0xd412b876f062a 0xcc438640758cb2 0x14c31a8035046a 0x11c04b85b680f7)) (q (w 0x24343f585fb010b 0x1c82045c7e9015a 0x11ac1ca808b006e 0x1c5c042403780ea) (w 0x1c843f4890d0fd6 0x1d61ca876d0736 0x95c18a803700f6 0x1ee4b38862806f))) (q (q (w 0x3ac06c80430cb1 0x2a401b86e100f6 0x14c31a870d0662 0x5ec100814a8087) (w 0x1c841f389ab0b52 0xcc404e804b0362 0x3ac076853b0fd6 0x20bc2db80d50e1a)) (q (w 0xdc37080750086 0x1b140298635006a 0x5bc0d8403780e2 0x14e0b681b08087) (w 0x1c0a005c00b0361 0x1ba2009c01305da 0x1b5c369858d04a2 0x26203ac153002a)))) (q (q (q (w 0x1ee2d3817701ba 0x21638582b30ec1 0xc6a045c3370469 0xbf413240958b1a) (w 0xae212802a812f 0x1d943b6832f05b1 0x26638987370ee6 0x1c4a04dc1af0e25)) (q (w 0x16ea053c5c10482 0x6c2000c3f10002 0x63438140c18372 0x3160f587568187) (w 0x31e19583c907c9 0x29e12080a70ee5 0x2fe2008403017d 0x18f2031c0630e55))) (q (q (w 0xbc1dc40dd844e 0xb4c27f83bf04ba 0xc4a017c0cb094a 0x1ec42e08395077e) (w 0x3c43d8876081bf 0xc2c0f740f18736 0x13943bd40fd854a 0x12f418e41018dce)) (q (w 0x41e36b86e90d6a 0x192a086c3050da5 0x1552087c70d00fe 0x6c2088c3e70df6) (w 0x56c33e411980d6 0x4d60ad826a8243 0x54638284670e85 0x17e413e815b029d)))))) (q (q (q (q (q (w 0x152c0e180930362 0x56e10c86d282b3 0x124c39c84a50e6d 0x5be1d3823e82db) (w 0x20942cf8803021d 0xd601a8740821f 0x1d020bbc2430491 0x26940a04037806e)) (q (w 0x62e1c68127037e 0x3f619a80fd04c9 0x22a000c0fb0001 0x5dc0a0408b8742) (w 0x6ec0b0811d00ce 0x19e0ca87fb0372 0xae003802b0029 0x176407e40fb8dd2))) (q (q (w 0x43c38a40fd82f6 0xefc132410f8e06 0x90c0cb829a8283 0x1564119827902c2) (w 0x19a0bbc1fb041a 0x5c448406783a2 0x1d540448766802f 0x169a044c1270e36)) (q (w 0x17c132418d92d6 0x25942d3405f8b26 0x2fc18340218042 0xe5c19785c10576) (w 0x1fbc13540bf8732 0xb5c0954197908e 0xbac2ea801b1002 0x6ac2c5888904d6)))) (q (q (q (w 0x6be42381b10522 0x3bc18683950e2d 0x1faa0dbc0bd0baa 0x20040a041b981ae) (w 0x6ba059c51d0166 0x50614880b3032e 0x11e423f839b0565 0x50400a80a708ee)) (q (w 0xa440d587f703f6 0x520a0c593097a 0x91c12d8277121a 0xcec1b28395048a) (w 0x129441b827509ae 0x1cfc0f187470f1e 0x1b6433d87490e86 0x18142f581410e76))) (q (q (w 0x5ec0ca85d90bea 0x50625e85930522 0x1aea0d7c0d70d75 0x1a449641c5912a) (w 0x7564be805e83a7 0x1fa405685df04d5 0x1625e80050fd6 0x160a083c10d020d)) (q (w 0x212002c005015a 0x2ec1cd85550446 0x1fdc053883902ae 0x540a985930356) (w 0x160a084bd000a 0x16943a4856d0ca1 0x18140c7852b0356 0x1cac25e815302f6))))) (q (q (q (q (w 0x5042c980050db2 0x25ac4b385a6800b 0x5060e988010176 0x7ae07589650511) (w 0x6de42381b704d5 0x34c135806502b9 0x9aa069c0eb01de 0xefc06988af0152)) (q (w 0x1fdc0db8015014e 0x12f414880b30356 0x25ac4b3814e82bb 0x5740e181b10b56) (w 0x211c187826a82bb 0x194406680e8836f 0x25ac1358011036a 0x16e40db8015068e))) (q (q (w 0x124c1f583ef035e 0x17ac3a484a5106e 0x1d1c0a881e3032a 0x57436c867b0572) (w 0x142078433097a 0x3361cd818c800b 0x2406b82fb0611 0x194414180408013)) (q (w 0x19f42dc8011036a 0xd1c249896b07de 0x654160852b0bd6 0x129433d84bd031e) (w 0x2dc426401183c6 0x1064be826b028e 0x10205bc2c91285 0x54c05b80ad0b06)))) (q (q (q (w 0x1c4a074c005097a 0x119c00d8715051e 0x155c01c41478076 0x27408e801b0196) (w 0x53c2c1860f0a76 0x70c0f181b1028e 0x2dc074820302b6 0xe625e800502a6)) (q (w 0xe6c08882b30ee9 0x2de053883902ae 0x1fb410180f508c1 0x1d405b85a90bce) (w 0x54c25e8039002a 0x25f42e04039800a 0x14ac29f865080eb 0x5443a481e3031e))) (q (q (w 0x12f401c86d90e56 0x5b2002c00502a6 0x78c0a984bd0586 0x193c14187848073) (w 0x256407580cb05fa 0x6c2074c7370e72 0xbfc056812703d6 0x3d636f86e30dce)) (q (w 0x1b4c08687190309 0x21f444c41118dae 0x248a0a3c70b0e26 0x844038569084a) (w 0x38c00d40218fde 0x840d881290102 0x5ec2ec818f0a56 0x6542f581e3028e))))))) (q (q (q (q (q (q (w 0x51c2e081b9097a 0x211c07a81e3054e 0x17ac2df81ab0fee 0x58c25e854b032a) (w 0xe6c23b4021806e 0xa9c0a380e38566 0x5404a80a703c6 0x6ac3fb80710042)) (q (w 0x12f42a581950bd6 0x51a010c03702c6 0x41c0f182a700ea 0x1fdc01b80710042) (w 0x152c0ca85eb0356 0x860028163097a 0x59c4d680171031 0x1cfc3fc81b1110e))) (q (q (w 0x1b6433d874300d6 0x16fc01b80710e76 0x58c0d385cb032a 0x142a58021097a) (w 0x1fac4458288802f 0xc6c04a8111072a 0xfc00d402180e2 0x22c201fc7130e2a)) (q (w 0x35c4ad80ed0226 0x211c34385830b56 0x3a204ac30f00e2 0x160c065897d07a6) (w 0xfc04a80ad01d6 0x78c2d2859b03b6 0x6ac2c580170042 0xdc0b184bd0a96)))) (q (q (q (w 0x11e4053403f800a 0xf1c14082d0812b 0x9141278549018e 0x45c3b98775048e) (w 0x54053809501c6 0x162c01b8021007e 0x18142fa81ab0fee 0x58c25e854b02f6)) (q (w 0x1d2200bc017000a 0x2041a58371005e 0x1ac0d8874702ce 0x18142f580170db2) (w 0x12f42a5817b032a 0x160028163006e 0x5e06f80bf0029 0x25ac0a0802d01a5))) (q (q (w 0x6ac3fb8197002a 0x8603880cf008a 0x8405b81d50029 0x8602281ab0fee) (w 0xa7c1cf80fd0429 0x97c0f9402d8116 0x14dc0168597050a 0x49c20983f10b72)) (q (w 0x22c21280210362 0x1c2c383870f0e26 0x5ec2ec8433000a 0x8602281950b7e) (w 0x3c4400809d0bc1 0x6ac3fb859b0176 0x9ac1df82d4805b 0x543f7805f0082))))) (q (q (q (q (w 0xb603880cf005a 0x25ac2bf83411285 0x6ac3fb80b301be 0xd9c02e8216805f) (w 0x434195809f0142 0x14404280c50412 0xe6c05d80a701e2 0x16fc0bd85f50b36)) (q (w 0x6ac3fb8549032a 0x77432d403f808a 0x1d437187330eea 0x6c401f8015005e) (w 0x6ac3fb8005005a 0xd3a016c021008a 0x162c21980af002e 0xcbc373817b0bb2))) (q (q (w 0x197c0d587f70b82 0xb418887650ee6 0x5e02280050042 0x33c4b3896b0cf9) (w 0x8600a82370362 0x6fc4b0804d032d 0x1d0c1b18801030e 0x1cfc02280210e0a)) (q (w 0x1d0c3c782f70e0a 0x1c40ca85bf002e 0x15fa00bc045000a 0x1582010c51d11da) (w 0x1a4c041402d8332 0x16042b985a909e6 0xb400a839b010e 0x20741d4832f084a)))) (q (q (q (w 0xbcc0f48101040e 0x13b400b8045000a 0x17b40774017802e 0x154416e402d83f2) (w 0xc5c09280eb128e 0x7140168687011a 0x5c01fc1bd005f 0x24c0174017800a)) (q (w 0x5e00280170b26 0xc41fb80ad03b1 0x20041978020805f 0x18b402d80b08043) (w 0x192a018c1b112c2 0x9a438a84790a9a 0x11da020c6d30e2a 0xcbc23f404d8176))) (q (q (w 0xbc00a80a7009a 0x5ec3fb86050082 0x152c038803d0356 0x160028017062a) (w 0x152c0bd86050081 0x43c369402f862a 0x10618a854b034e 0x1360d587f700e9)) (q (w 0x1ccc17780ab0265 0x54020804d0eea 0x6ac2d287f7016e 0xc542a58037007a) (w 0xffa002c017000a 0x1944076852b0196 0x19f42618065031e 0xbc41b1851d002a)))))) (q (q (q (q (q (w 0x984316826d0db2 0x1ac38287490362 0xdc2a58315000a 0x1603880e5002e) (w 0x114400bc3cb0a99 0x187403f862a8083 0x109411b404d8c7a 0x1b8c36f86e70da6)) (q (w 0x16ac4b3826a80a3 0x14402fc96b0362 0x1140ca85bf002a 0x59407c40458b26) (w 0x18415f83fb0002 0x16fc2128833046e 0x156c09381e1032a 0x72028c593031e))) (q (q (w 0x69400080730142 0x18dc02e81690a86 0x7843878193027e 0x18ea000c55b024e) (w 0x402887130286 0x16fc0d5858b031e 0x6c2000c593032a 0xccc070401d83a2)) (q (w 0x18f438a89910e72 0x40c34340518eea 0x1860bc81b080bb 0x1ba035c06d0361) (w 0x6ec0d8406d833a 0x1ce0ce818280df 0x6c203ac1cd0361 0x4c40d8406980d2)))) (q (q (q (w 0x20e0e581b08103 0x6c2042c19d1191 0x6744444087925a 0x24e4ab81b08117) (w 0x256a04ac2290361 0x259c0d8409f833a 0x2ae0f281b08143 0x6c2057c6170361)) (q (w 0x84c0d840b1816a 0x2d629d81b08167 0x1a1205dc83f0361 0xdbc0d840bf833a) (w 0x34e12681b0818f 0x6c206bc19d0301 0x67406d40df911e 0x3860ce82f881b7))) (q (q (w 0x6c2071c5e10361 0x1640d840e98272 0x3c619281b080b3 0x6c200cc0190361) (w 0x67409e40f5823e 0x39e07381b081f3 0x6c207ec9710361 0x33c0d84101839e)) (q (w 0x41e0d481b0819f 0x6c2086c3690361 0xb6c0d8400f801e 0x44e0a281b08223) (w 0x6c208bc19d12c1 0x67413d411f9026 0x1ee03d81b0824b 0x6c2018c19d0061))))) (q (q (q (q (w 0x16ac0d8412783a6 0x19e03381b08253 0x1b8a098c0070029 0x19ac36c86e701f6) (w 0x3ee36d81310986 0x3bc04780a90125 0x4c42a1805501da 0x1a44bc826a811f)) (q (w 0xa8a093c059024e 0x19b42d380cd09ca 0x201c33e86710afe 0x1474098896b11da) (w 0x50c22540cd800a 0x195a099c20705e6 0x1c2c1cd817d0796 0x20743b287610ece))) (q (q (w 0xac38a41398e7e 0x1c1c38787130cde 0x4f638281310986 0x1d9c385832f0631) (w 0x1cfc3b287610e5e 0xc84175808a8283 0x162c15d81fb0012 0x6ac022813d0002)) (q (w 0x10cc09884c3000e 0x4cc02f88010b26 0x4c403880cd00be 0x4c42618139000a) (w 0x33c0934045800a 0x16f40c8405f80e2 0x22c13582eb0076 0x5a447683eb038a)))) (q (q (q (w 0x6542df807100be 0x4c426181ab0b16 0x164c02281e9027a 0x33c047405f800a) (w 0x32c04e81770002 0x150c02a80ed01de 0x3ec09e805f1002 0x63c2ad843300e2)) (q (w 0x1140f481ab0b16 0x164c00281310986 0x4c42c980450282 0xbf41624001800a) (w 0x3bc0548288808b 0x1b4c2ee805501da 0x17e36f86d90dc6 0x32c077809d00cd))) (q (q (w 0x267a033c0d300d2 0x17c033808b8142 0xbc41b983030b16 0x46401b81310986) (w 0x14094800108d6 0x1cbc015873280bf 0x14440083190cee 0x3042f980ee80a3)) (q (w 0x1a404380590162 0xe6c0628051003a 0x1e340bd85f50132 0x130c08c846b00be) (w 0x401b80050262 0x16607d86de80a3 0x2742be82790315 0x15407680ef0196)))))))) (q (q (q (q (q (q (q (w 0x63c2ad854f0276 0x6a02fc16708de 0x1cfc3b387610082 0x5ec302805900be) (w 0xdc028846f06e6 0x1409884c30002 0x5d4162863a8003 0x1661e5801a80a3)) (q (w 0x6f401681af0269 0x1640be805f8522 0x21e37486e30da6 0xc543698059056d) (w 0x4c42618087006e 0x14003858d0002 0x1ba437186e70db2 0xf040be86d280b3))) (q (q (w 0x1ba402c81e90dae 0x1c2c686d90dc6 0x16600281310986 0x18f4476851d00b9) (w 0x23b4135408792d6 0x146028896b0a3a 0x7406380690125 0x70c0f3896b0012)) (q (w 0x21c1e5805102b2 0x4c4003801b01e6 0xb40d7812080a3 0x24008408f837a) (w 0x1d1c0a88749011e 0x103c098800700a2 0x1401b805f006e 0x21a004c0590002)))) (q (q (q (w 0xb12008c01b01e6 0x1041e587730042 0x401780110036 0x181421982f100b2) (w 0x4c4261817102f6 0x460048373000a 0xfac28e802d00b9 0x46438288190062)) (q (w 0x69c2e5801106e2 0x10cc0b8837305e2 0x1409884c30012 0x772004c0590002) (w 0x46315863b0456 0xcc38a82fd02f9 0x6f2010c4c30eea 0x46a017c3eb0072))) (q (q (w 0x4422480e302c2 0x5c280844f0146 0xbf402a80f30506 0x9ac08e87c30036) (w 0xbc01681c50a42 0x18142a785eb0042 0x1c0bd818f032a 0x400281310986)) (q (w 0xdc00481e900b2 0x31c3e180928023 0x79c00e80b100d2 0x400280110386) (w 0x600480710322 0x5f42aa807f0ee9 0x19c1a4839b058a 0xbf408780f3009a))))) (q (q (q (q (w 0x181421980590036 0x167c0c7852b02f6 0x7a40008171034e 0x1409884c30012) (w 0xd2c0b381188023 0x2400084330022 0x1409884c300b2 0x212000c07101ca)) (q (w 0x6f401182df02aa 0x1ccc09f8136800b 0x6ac2cd80128013 0x4e06e87668023) (w 0x200bc2570001 0x724000401d80c2 0x8e06c80008043 0x2016c0d50001))) (q (q (w 0x9c4000402f81a2 0xce02980008063 0x201cc28b0001 0x20bc000404182e6) (w 0x14641d8000809b 0x2029c5b50001 0x2540004059863e 0x5e00b896c80bf)) (q (w 0x2030c0ab0001 0xab400040678166 0x21605d800080ff 0x2043c5e50001) (w 0x2fc000408f8d3e 0x25606f80008127 0x204cc6630001 0x10c00040ab81b6)))) (q (q (q (w 0x2c617480008087 0x2059c2110001 0x8f400040bb843a 0x3060f88000817f) (w 0x2062c0f10001 0x3d400040198032 0x3360a48000818f 0x2068c0e70001)) (q (w 0x3f400040d592be 0x36e10d800081b3 0x206ec1070001 0x3c00040df821a) (w 0x39e0888000801f 0x2078c1b30001 0x2c00040f58226 0x13e02780008017))) (q (q (w 0x1c52000c07b0001 0x1b3a009c7490026 0x1ee3f386bd063a 0x18207dc89500c1) (w 0x17e0fd80fb00be 0x25405d809101d5 0xac2030c023003a 0x8c073806105e2)) (q (w 0x2dc00a406181ba 0x11ac048c17b0b52 0x3743e4815300be 0x4b41a180b8812b) (w 0x1d0405bc7050576 0x25435f873f0e56 0x11ac0ca88150bd6 0x17c0a980150f92)))))) (q (q (q (q (q (w 0x267a04ac0dd00c2 0x38c050804d010a 0x54c3e48011013a 0x37402f846b002a) (w 0xf741a1809a8023 0x1f24008819f0736 0x17c04a8035002a 0x1caa008c06101ba)) (q (w 0x17ac008873f016e 0x3942358195102a 0x54c02f8095006a 0x37400a87c900c2) (w 0x314035800a8023 0x3a4000400b819e 0xa2000c0230736 0x274077808500d6))) (q (q (w 0x8140fa800105ca 0x540ff846b0f92 0x8c00583f701ba 0x1ec411c405f8022) (w 0xcec1c188170b52 0x40af820502d6 0x1f240ff805f025e 0x2c1fb80dd002a)) (q (w 0x2c08c80110046 0x9ca000c0110046 0x2bc33e81090216 0x34c07682f100d6) (w 0x8c00580010252 0x138c3bd40018022 0x1ac00c405f8e6e 0x2c01780fb0206)))) (q (q (q (w 0x660008011019e 0x1f24235814b0121 0x464000801901ba 0x200402240198032) (w 0x3b40a5846b01a2 0x37400a800b01a6 0x3d2005c0010022 0x15c3384011818e)) (q (w 0xb4065808700a2 0x1b540508045805e 0xbf406581ab0b4a 0x4401a846b0296) (w 0xbc045806901de 0x3743e4800b005a 0x19f2000c0190002 0x1340508017016a))) (q (q (w 0x21aa000c0710002 0xa5c033400b83ea 0x75c0184011823e 0x47c06080430022) (w 0x1d7435f40118002 0x1b2436386cf0d72 0x4bc01282c48033 0x5d406c800b0602)) (q (w 0x46403580d102e2 0x20403a806f006e 0xcc00781a30202 0x37c00a8001003a) (w 0xe406d400b81ba 0x2c00880f10106 0x2fa005c0dd0002 0x40058115001e))))) (q (q (q (q (w 0xbc050805c8017 0x6000800b005a 0x2e4368089110d 0x2ea007c04101ad) (w 0x9c036401181fe 0x3200ec0ed01d6 0x454039400d8596 0x9604980bb03da)) (q (w 0x19c42bf86c10cf9 0x48a018c679100e 0x23c4038671097a 0xb400b8053010e) (w 0x5e0118153005e 0x32019c0b10021 0x3605e802f0046 0xd6055807f0561))) (q (q (w 0xca01cc0490175 0x71a019c071009a 0x3843824041822e 0x414132800b0e86) (w 0x153c0d587f705fa 0xc2005c801031e 0x16a445f80ed006a 0xdc4d5801504c6)) (q (w 0x1640078010806b 0x1d22007c0710002 0x25c008c7430082 0x58c25d80351002) (w 0x26ac00a82630bb2 0x43f5800f006e 0x3b2007c04d0066 0x3c001801d00ca)))) (q (q (q (w 0x1c400b400f8002 0x5fc0054017801e 0xb8401181530002 0x1754038800f001a) (w 0x994395400d802e 0x54c0e18801057a 0x5417e88ed0976 0x32c0118017001a)) (q (w 0xca006c001001e 0x3e07580ed004e 0x3c05180390049 0x3ac07680710002) (w 0x5e23a82bc801f 0xb406580510ce2 0x3cc315401d805e 0x4c40f382bd0c9e))) (q (q (w 0x1c1400b872a804b 0x4c400e88ed004a 0x401182fd0196 0x201a006c00d001e) (w 0xbc01685b7008a 0x5e03d86be801f 0x76046818900b9 0x4aa012c00d009e)) (q (w 0x392013c7150f12 0x3400e402f80e2 0xce006803e803b 0x23b404788bf0afd) (w 0x3c45f40358076 0x34476804d0052 0x840818076801f 0xe6006802d0046))))))) (q (q (q (q (q (w 0x1d943b981430e25 0x49417180788077 0x1406482550532 0x160388001001a) (w 0x1201fc5270021 0xa40b781f90bda 0x6f402780cd003a 0x10941914005801a)) (q (w 0x41bf852500be 0x30c09e401d80e2 0x29412540418e16 0x2c41e841d0a4a) (w 0x40e1807105fa 0x3fc01080d48017 0x3ac054804d001a 0x27c00040218046))) (q (q (w 0x10e07580a900e2 0x3e400984e104c9 0x6401b84c30086 0x77c1df82cd112e) (w 0x131c05983bb0556 0x124025880101aa 0x2a400a80210a3a 0x3ac3f580ed04f2)) (q (w 0x3403880230132 0xa200cc0010386 0x343f487eb008e 0x3a022c8ed009a) (w 0x1600c80050296 0x29c2128377046d 0x20f4061837f00be 0xc401688be801f)))) (q (q (q (w 0x1400781ab0fee 0x11400a87d1002e 0x13403888ed006a 0x6417e80010386) (w 0xf41328062800b 0x70c012802f003e 0x2004006801905fa 0x43f580cb015a)) (q (w 0x1f4c005400f800a 0x1c43f48055001e 0xfa007c0050032 0x1f4400081ad04ca) (w 0x40e180370296 0x14400801905fa 0x131200bc071001e 0x66c009800b063a))) (q (q (w 0x5400b803301f2 0x640028801001e 0x1600081c300e2 0x18f431985090055) (w 0x3cc317863b0c6e 0xb3402180f90036 0x3dc0ef82ab112e 0x15406a84c70166)) (q (w 0x1474024804b013a 0x8407580ed0006 0x40e1800d0046 0x1c407284c3000e) (w 0xa2001c0050262 0x344768039117e 0x962003c007009a 0x1f40a6820f0382))))) (q (q (q (w 0x8ec15082930732 0x9c1f081a108a2 0x149c0048011058a 0x6b42c587f70b96) (w 0xdc0a581ab034e 0x40e1840f0066 0x4c403880e50986 0xc003880105fa)) (q (w 0x16c00e4009800a 0x2e000841d0496 0x2c162803b0c75 0x200400480f90082) (w 0x39400182fd000e 0x40e180050262 0xe2 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  intro h76 h78 h79 h95 h96 h97 h103 h112 h128
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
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
  have good : Claims4 f s2571126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1286,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u1 Z420 1),Z1509,Z2878,Z4004⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1904 u97 97) u103 103),(R Z3200 u64 64),(R Z4103 u103 103)⟩,⟨Z1071,Z2170,Z3670,Z1071⟩⟩,⟨⟨(R u65 Z116 65),(R u82 Z1332 82),(R (R Z2646 u119 119) u123 123),Z3900⟩,⟨Z532,(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),Z4024⟩,⟨Z924,Z1979,Z3327,Z4119⟩,⟨Z1132,Z2240,Z3737,Z1132⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1393 u95 95) u123 123),Z2726,(R Z3942 u78 78)⟩,⟨Z558,Z1768,(R u63 Z3036 63),Z4042⟩,⟨Z964,Z2074,Z3521,(R Z4136 u112 112)⟩,⟨Z1186,Z2332,Z3789,Z1186⟩⟩,⟨⟨(R u79 Z328 79),Z1470,(R (R Z2805 u120 120) u126 126),(R (R Z3960 u78 78) u126 126)⟩,⟨Z674,(R u98 Z1829 98),(R u63 Z3126 63),Z4060⟩,⟨Z1023,(R Z2114 u97 97),Z3591,(R Z4154 u120 120)⟩,⟨Z1247,(R Z2456 u64 64),Z3830,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1296 18),(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨(R u1 Z426 1),(R u96 Z1527 96),(R Z2884 u64 64),(R Z4009 u120 120)⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),(R u63 Z3239 63),(R Z4107 u103 103)⟩,⟨(R u18 Z1077 18),Z2196,Z3684,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z126 65),Z1342,Z2656,Z3907⟩,⟨(R u79 (R u76 Z543 76) 79),(R u34 (R Z1729 u2 2) 34),Z2978,Z4028⟩,⟨Z936,Z2011,Z3337,(R Z4123 u126 126)⟩,⟨Z1154,Z2276,Z3758,Z1154⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1415 u12 12) u32 32),(R (R Z2748 u119 119) u125 125),(R Z3947 u78 78)⟩,⟨(R (R u76 Z616 76) u80 80),Z1782,Z3075,(R Z4046 u120 120)⟩,⟨(R u18 Z971 18),Z2083,Z3539,(R (R Z4140 u112 112) u126 126)⟩,⟨Z1201,Z2343,Z3801,Z1201⟩⟩,⟨⟨(R u79 Z334 79),Z1478,(R u63 Z2815 63),Z3984⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1841 98),(R u63 Z3136 63),(R Z4064 u126 126)⟩,⟨Z1046,(R u34 Z2125 34),Z3613,(R Z4158 u120 120)⟩,⟨Z1260,(R Z2461 u64 64),Z3835,Z1260⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1308 18),Z2615,Z3881⟩,⟨(R u65 Z446 65),(R u63 Z1568 63),Z2933,(R Z4014 u124 124)⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R u63 Z3243 63),(R Z4111 u103 103)⟩,⟨(R u82 Z1107 82),(R (R Z2221 u111 111) u123 123),Z3706,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1363,(R (R Z2699 u120 120) u124 124),Z3911⟩,⟨(R u76 Z547 76),(R u98 Z1739 98),(R u63 Z3019 63),(R Z4032 u124 124)⟩,⟨Z950,Z2020,Z3458,Z4128⟩,⟨Z1161,Z2300,Z3762,Z1161⟩⟩,⟨⟨(R u65 Z239 65),(R u76 Z1428 76),Z2755,(R (R Z3952 u78 78) u112 112)⟩,⟨(R u79 Z656 79),Z1799,Z3086,Z4051⟩,⟨(R u82 Z997 82),Z2093,Z3553,(R Z4146 u120 120)⟩,⟨(R u96 Z1216 96),(R u63 Z2388 63),Z3810,(R u96 Z1216 96)⟩⟩,⟨⟨Z361,(R (R Z1495 u95 95) u125 125),(R u63 Z2823 63),(R Z3994 u103 103)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1867,(R u63 Z3140 63),(R Z4085 u112 112)⟩,⟨Z1053,(R u98 Z2148 98),Z3635,(R Z4162 u120 120)⟩,⟨Z1268,Z2512,Z3848,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1323 82),Z2636,Z3885⟩,⟨(R u65 Z452 65),(R u128 (R u96 Z1650 96) 128),Z2958,Z4018⟩,⟨(R u82 Z914 82),Z1959,(R (R u63 Z3247 63) u64 64),(R Z4115 u112 112)⟩,⟨(R u82 Z1120 82),Z2228,Z3721,(R u82 Z1120 82)⟩⟩,⟨⟨Z194,Z1381,Z2719,Z3915⟩,⟨Z554,Z1752,(R u63 Z3029 63),(R Z4038 u103 103)⟩,⟨Z960,Z2031,Z3495,(R Z4132 u126 126)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2325 u111 111) u125 125),Z3773,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z307,Z1448,Z2776,(R Z3956 u78 78)⟩,⟨(R u79 Z660 79),(R u34 Z1811 34),(R Z3094 u64 64),(R Z4056 u112 112)⟩,⟨(R u82 Z1008 82),Z2103,Z3575,(R Z4150 u124 124)⟩,⟨Z1236,(R u63 Z2399 63),Z3826,Z1236⟩⟩,⟨⟨(R Z404 u80 80),Z1500,Z2865,Z3998⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,Z3194,(R Z4095 u120 120)⟩,⟨Z1064,(R u98 Z2157 98),Z3645,(R Z4166 u126 126)⟩,⟨Z1277,(R Z2538 u97 97),Z3860,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1288,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u1 Z421 1),Z1510,(R Z2880 u64 64),Z4005⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R Z3201 u64 64),(R Z4104 u103 103)⟩,⟨Z1072,Z2191,Z3680,Z1072⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1334 82),Z2647,Z3901⟩,⟨(R u79 (R u76 Z539 76) 79),(R u34 (R u1 Z1669 1) 34),Z2965,(R Z4025 u112 112)⟩,⟨Z926,Z1982,Z3328,(R Z4120 u120 120)⟩,⟨Z1135,(R u76 Z2253 76),Z3738,Z1135⟩⟩,⟨⟨(R u1 Z212 1),Z1394,Z2732,(R Z3943 u78 78)⟩,⟨(R u76 Z611 76),Z1770,(R u63 Z3037 63),Z4043⟩,⟨Z966,Z2076,Z3525,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1189,Z2333,Z3791,Z1189⟩⟩,⟨⟨Z329,Z1471,(R u63 Z2808 63),Z3981⟩,⟨Z681,(R u98 Z1837 98),(R u63 Z3127 63),(R Z4061 u120 120)⟩,⟨Z1025,(R Z2115 u97 97),Z3593,Z4155⟩,⟨Z1248,(R Z2458 u64 64),Z3831,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1299 18),(R u98 (R u82 Z2586 82) 98),Z3877⟩,⟨(R u65 Z437 65),(R u96 Z1528 96),(R Z2885 u64 64),(R Z4010 u120 120)⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),(R u63 Z3240 63),(R Z4108 u103 103)⟩,⟨(R u18 Z1087 18),Z2211,Z3686,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1347,Z2664,Z3908⟩,⟨(R u79 (R u76 Z544 76) 79),(R u98 Z1735 98),Z2990,Z4029⟩,⟨Z938,Z2013,Z3339,(R Z4124 u112 112)⟩,⟨Z1155,Z2281,Z3759,Z1155⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1421 96),(R (R Z2750 u119 119) u125 125),(R (R Z3949 u78 78) u103 103)⟩,⟨Z618,Z1792,Z3079,Z4047⟩,⟨(R u18 Z981 18),Z2086,Z3540,Z4142⟩,⟨(R u96 Z1210 96),Z2345,Z3803,(R u96 Z1210 96)⟩⟩,⟨⟨(R u79 Z340 79),Z1479,(R u63 Z2817 63),Z3985⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1852,(R u63 Z3137 63),(R Z4079 u103 103)⟩,⟨Z1048,(R u34 Z2134 34),Z3620,Z4159⟩,⟨Z1262,Z2488,Z3837,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1316 82),Z2616,Z3882⟩,⟨(R u65 Z447 65),(R u63 Z1571 63),Z2934,(R Z4015 u126 126)⟩,⟨(R u82 Z909 82),(R u98 Z1943 98),(R u63 Z3244 63),(R (R Z4112 u103 103) u124 124)⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3716,(R u82 Z1109 82)⟩⟩,⟨⟨Z139,Z1364,Z2700,Z3912⟩,⟨(R u76 Z548 76),(R u98 Z1742 98),(R u63 Z3023 63),(R Z4033 u126 126)⟩,⟨Z951,Z2021,Z3488,(R Z4129 u120 120)⟩,⟨Z1167,Z2302,Z3763,Z1167⟩⟩,⟨⟨Z289,(R u96 (R u76 Z1432 76) 96),Z2762,(R Z3953 u78 78)⟩,⟨(R u79 Z657 79),(R u34 Z1800 34),Z3091,(R Z4053 u103 103)⟩,⟨(R u82 Z998 82),Z2094,Z3561,Z4147⟩,⟨(R u96 Z1222 96),(R u63 Z2390 63),Z3813,(R u96 Z1222 96)⟩⟩,⟨⟨Z372,(R (R Z1496 u95 95) u125 125),(R u63 Z2824 63),Z3995⟩,⟨Z792,Z1875,Z3182,Z4088⟩,⟨Z1057,(R u98 Z2151 98),Z3639,(R (R Z4163 u120 120) u124 124)⟩,⟨Z1271,Z2513,Z3854,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),Z3886⟩,⟨(R (R Z510 u66 66) u78 78),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨(R u82 (R Z916 u66 66) 82),Z1961,Z3317,Z4116⟩,⟨(R u82 Z1121 82),Z2229,Z3722,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1389 u95 95) u123 123),Z2721,(R Z3916 u124 124)⟩,⟨(R u79 Z555 79),Z1763,(R u63 Z3030 63),Z4039⟩,⟨Z961,Z2064,Z3496,(R Z4133 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3774,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z310,Z1450,Z2778,(R (R Z3957 u78 78) u120 120)⟩,⟨Z663,(R u98 Z1826 98),(R Z3096 u64 64),Z4057⟩,⟨(R u82 Z1009 82),Z2106,Z3579,(R Z4151 u126 126)⟩,⟨Z1239,Z2446,Z3827,Z1239⟩⟩,⟨⟨(R Z405 u80 80),Z1506,Z2871,(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1898,Z3195,Z4097⟩,⟨Z1065,(R u98 Z2158 98),Z3651,(R (R Z4167 u124 124) u126 126)⟩,⟨Z1280,(R Z2539 u97 97),Z3861,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1290 18),(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u1 Z423 1),Z1519,(R Z2881 u64 64),Z4006⟩,⟨(R u18 Z894 18),(R u34 Z1906 34),(R u63 Z3237 63),(R (R Z4105 u103 103) u112 112)⟩,⟨Z1074,Z2193,Z3682,Z1074⟩⟩,⟨⟨(R u65 Z118 65),Z1337,Z2652,Z3902⟩,⟨(R u76 Z541 76),(R u34 Z1719 34),Z2966,Z4026⟩,⟨Z934,Z1983,Z3333,Z4121⟩,⟨Z1151,(R u76 Z2258 76),Z3739,Z1151⟩⟩,⟨⟨(R u1 Z213 1),Z1398,Z2745,(R Z3944 u78 78)⟩,⟨(R (R u76 Z612 76) u80 80),Z1780,Z3073,Z4044⟩,⟨Z967,Z2077,Z3536,(R Z4138 u112 112)⟩,⟨Z1192,Z2339,Z3793,Z1192⟩⟩,⟨⟨(R u79 Z331 79),Z1472,(R u63 Z2811 63),Z3982⟩,⟨Z694,(R u98 Z1839 98),(R u63 Z3128 63),Z4062⟩,⟨Z1037,(R u34 Z2119 34),Z3595,(R Z4156 u124 124)⟩,⟨Z1256,(R Z2459 u64 64),Z3832,Z1256⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),Z3878⟩,⟨(R u65 Z440 65),(R (R Z1551 u78 78) u126 126),Z2912,Z4011⟩,⟨(R u82 Z903 82),(R u34 Z1922 34),(R u63 Z3241 63),(R Z4109 u103 103)⟩,⟨(R u18 Z1089 18),(R (R Z2217 u111 111) u123 123),Z3697,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1355,Z2665,(R Z3909 u112 112)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u98 Z1736 98),(R (R Z3012 u124 124) u126 126),(R Z4030 u120 120)⟩,⟨Z941,Z2016,Z3341,Z4126⟩,⟨Z1156,Z2297,Z3760,Z1156⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1425 96),(R (R Z2752 u119 119) u125 125),(R Z3950 u78 78)⟩,⟨Z626,(R (R Z1794 u97 97) u103 103),Z3080,(R Z4048 u124 124)⟩,⟨(R u18 Z983 18),Z2088,Z3542,Z4144⟩,⟨(R u96 Z1213 96),(R (R (R Z2381 u78 78) u112 112) u126 126),Z3806,(R u96 Z1213 96)⟩⟩,⟨⟨(R u79 Z343 79),Z1481,(R u63 Z2820 63),Z3986⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1854,(R u63 Z3138 63),Z4081⟩,⟨Z1051,(R u34 Z2137 34),Z3632,(R Z4160 u124 124)⟩,⟨Z1265,Z2499,Z3839,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1319 82),Z2619,Z3883⟩,⟨(R u65 Z449 65),(R u128 (R u96 Z1645 96) 128),Z2935,(R Z4016 u126 126)⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),(R u63 Z3245 63),(R (R Z4113 u103 103) u126 126)⟩,⟨(R u82 Z1113 82),Z2223,Z3718,(R u82 Z1113 82)⟩⟩,⟨⟨(R u76 Z175 76),Z1366,Z2707,Z3913⟩,⟨(R u79 Z550 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3024 63),Z4034⟩,⟨Z952,Z2025,Z3489,Z4130⟩,⟨(R Z1176 u95 95),Z2320,Z3764,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,(R u96 (R u76 Z1437 76) 96),Z2767,(R Z3954 u78 78)⟩,⟨(R u79 Z658 79),(R u34 Z1802 34),(R Z3092 u64 64),Z4054⟩,⟨(R u82 Z999 82),Z2096,Z3572,Z4148⟩,⟨(R Z1231 u120 120),(R u63 Z2394 63),Z3816,(R Z1231 u120 120)⟩⟩,⟨⟨Z385,(R (R Z1497 u95 95) u125 125),(R u63 Z2826 63),Z3996⟩,⟨(R u18 (R u1 Z833 1) 18),Z1877,Z3183,Z4091⟩,⟨Z1058,(R u98 Z2152 98),Z3641,(R (R Z4164 u120 120) u126 126)⟩,⟨Z1273,Z2525,Z3858,Z1273⟩⟩⟩,⟨⟨⟨Z113,(R u82 Z1329 82),(R (R Z2642 u119 119) u123 123),(R Z3896 u78 78)⟩,⟨Z512,(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),(R Z4022 u103 103)⟩,⟨Z917,Z1964,Z3318,Z4117⟩,⟨Z1129,Z2231,Z3733,Z1129⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1390 u95 95) u123 123),Z2722,(R Z3917 u126 126)⟩,⟨(R u79 Z556 79),Z1765,(R u63 Z3031 63),Z4040⟩,⟨Z962,Z2065,Z3500,(R Z4134 u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3784,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z316,Z1453,Z2779,(R Z3958 u78 78)⟩,⟨Z664,(R u98 Z1827 98),(R Z3097 u64 64),Z4058⟩,⟨(R u82 Z1011 82),Z2109,Z3582,(R Z4152 u126 126)⟩,⟨Z1242,Z2448,Z3828,Z1242⟩⟩,⟨⟨Z406,Z1507,Z2872,(R Z4000 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1900 u97 97) u103 103),(R Z3198 u64 64),(R Z4099 u124 124)⟩,⟨Z1069,(R u98 Z2160 98),Z3661,Z1069⟩,⟨Z1282,Z2541,Z3862,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1293 18),(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u1 Z424 1),Z1520,(R Z2883 u64 64),Z4008⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R u63 Z3238 63),(R Z4106 u103 103)⟩,⟨Z1076,Z2195,Z3683,Z1076⟩⟩,⟨⟨(R u65 Z125 65),Z1341,Z2653,(R Z3906 u103 103)⟩,⟨(R u76 Z542 76),(R u34 Z1720 34),Z2977,Z4027⟩,⟨Z935,Z1984,Z3335,(R Z4122 u124 124)⟩,⟨Z1153,(R (R Z2270 u112 112) u124 124),Z3756,Z1153⟩⟩,⟨⟨(R u65 Z231 65),Z1403,(R (R Z2747 u119 119) u125 125),(R Z3945 u78 78)⟩,⟨(R (R u76 Z614 76) u80 80),Z1781,Z3074,Z4045⟩,⟨Z970,Z2080,Z3538,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1198,Z2341,Z3800,Z1198⟩⟩,⟨⟨Z332,Z1473,(R u63 Z2814 63),Z3983⟩,⟨(R u79 Z761 79),(R u98 Z1840 98),(R u63 Z3135 63),(R Z4063 u124 124)⟩,⟨Z1038,(R u34 Z2122 34),Z3596,(R Z4157 u126 126)⟩,⟨Z1259,(R Z2460 u64 64),Z3833,Z1259⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 Z1306 18),Z2594,Z3880⟩,⟨(R u65 Z443 65),(R u63 Z1566 63),Z2922,Z4012⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u63 Z3242 63),(R (R Z4110 u103 103) u120 120)⟩,⟨(R u82 Z1103 82),(R (R Z2219 u111 111) u123 123),Z3704,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1358,Z2671,Z3910⟩,⟨(R u76 Z546 76),(R u98 Z1737 98),(R (R Z3017 u124 124) u126 126),Z4031⟩,⟨Z949,Z2019,Z3349,Z4127⟩,⟨Z1158,Z2299,Z3761,Z1158⟩⟩,⟨⟨(R u65 Z238 65),(R u96 (R u76 Z1426 76) 96),Z2753,(R Z3951 u78 78)⟩,⟨Z628,(R (R Z1795 u97 97) u103 103),Z3085,(R Z4049 u126 126)⟩,⟨(R u18 Z985 18),Z2089,Z3543,(R Z4145 u120 120)⟩,⟨Z1214,(R u63 Z2385 63),Z3808,Z1214⟩⟩,⟨⟨(R Z349 u103 103),Z1490,(R u63 Z2821 63),(R Z3993 u103 103)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1866,(R u63 Z3139 63),Z4083⟩,⟨Z1052,(R u98 Z2145 98),Z3633,(R Z4161 u126 126)⟩,⟨Z1267,Z2511,Z3840,Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1322 82),Z2620,Z3884⟩,⟨(R u65 Z450 65),(R u128 (R u96 Z1647 96) 128),Z2938,Z4017⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),(R u63 Z3246 63),Z4114⟩,⟨(R u82 Z1115 82),Z2224,Z3719,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1367,Z2710,(R Z3914 u120 120)⟩,⟨(R u79 Z551 79),Z1746,(R u63 Z3025 63),Z4036⟩,⟨Z953,Z2028,Z3491,(R Z4131 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3765,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z304,Z1447,Z2768,(R Z3955 u78 78)⟩,⟨(R u79 Z659 79),(R u34 Z1810 34),(R Z3093 u64 64),Z4055⟩,⟨(R u82 Z1000 82),Z2102,Z3574,(R Z4149 u124 124)⟩,⟨Z1235,(R u63 Z2396 63),Z3817,Z1235⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1499 u95 95) u125 125),Z2860,Z3997⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,Z3185,Z4093⟩,⟨Z1063,(R u98 Z2154 98),Z3644,(R Z4165 u124 124)⟩,⟨Z1274,(R Z2537 u97 97),Z3859,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1331 82),(R (R Z2645 u119 119) u123 123),Z3899⟩,⟨Z528,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z4023⟩,⟨Z922,Z1970,Z3325,Z4118⟩,⟨Z1130,Z2235,Z3735,Z1130⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1392 u95 95) u123 123),Z2724,(R Z3941 u78 78)⟩,⟨(R u79 Z557 79),Z1766,(R u63 Z3035 63),(R Z4041 u112 112)⟩,⟨Z963,Z2070,Z3506,(R Z4135 u112 112)⟩,⟨Z1182,Z2329,Z3787,Z1182⟩⟩,⟨⟨Z319,Z1469,Z2789,(R (R Z3959 u78 78) u124 124)⟩,⟨(R Z669 u78 78),(R u98 Z1828 98),(R u63 Z3125 63),Z4059⟩,⟨(R u82 Z1012 82),(R Z2112 u97 97),Z3589,Z4153⟩,⟨Z1245,Z2450,Z3829,Z1245⟩⟩,⟨⟨(R u1 Z417 1),Z1508,Z2875,Z4002⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u103 103),(R Z3199 u64 64),(R Z4101 u126 126)⟩,⟨Z1070,(R u98 Z2163 98),Z3668,Z1070⟩,⟨Z1285,(R u34 (R u18 Z2551 18) 34),Z3863,Z1285⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
