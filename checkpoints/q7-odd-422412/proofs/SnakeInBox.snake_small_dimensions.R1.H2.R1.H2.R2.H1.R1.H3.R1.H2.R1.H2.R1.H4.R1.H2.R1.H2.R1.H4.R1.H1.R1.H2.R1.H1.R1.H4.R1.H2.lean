import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101717107859607) (lf 106994141370980030466244642) (lf 102265050841116)) (node (lf 29139004497941) (lf 532539) (lf 9224480056519836713138) (lf 12214730806)) (node (lf 35736342749209) (lf 120410282221707) (lf 2023663) (lf 35736342749209)) (node (lf 4094042157) (lf 122610110881943) (lf 3539291) (lf 4094042157))) (node (node (lf 13355901063) (lf 12416639129) (lf 62129454243881) (lf 14630469662)) (node (lf 963853893275631750) (lf 106115557171361) (lf 16577880279) (lf 117660629778496)) (node (lf 12886220956) (lf 8707854109071898132620) (lf 3490065) (lf 12886220956)) (node (lf 97318524477583) (lf 14564368537) (lf 3441003) (lf 97318524477583))) (node (node (lf 11476787339) (lf 138001260109995) (lf 8781713157805590528170) (lf 1335374)) (node (lf 102814874558611) (lf 11953940565911115726914) (lf 16980599019) (lf 917582)) (node (lf 100617059377319) (lf 50033618231379) (lf 3309885) (lf 100617059377319)) (node (lf 62125695639569) (lf 9224371956933029675210) (lf 3449251) (lf 62125695639569))) (node (node (lf 11678113930) (lf 106115557187757) (lf 16040935598) (lf 11677777966)) (node (lf 103914654638221) (lf 1646665) (lf 141304224522429) (lf 15704342630)) (node (lf 1400875) (lf 5704933397) (lf 3440975) (lf 1400875)) (node (lf 8929043885775664726162) (lf 139103053766813) (lf 638992) (lf 8929043885775664726162)))) (node (node (node (lf 1204363) (lf 1107986675685277846) (lf 827491) (lf 10469769244)) (node (lf 954862087519248530) (lf 483383) (lf 68727329415221) (lf 12482887738)) (node (lf 53330676293663) (lf 128656552321162) (lf 2105597) (lf 53330676293663)) (node (lf 12684992683) (lf 9076770979996205891734) (lf 3440993) (lf 12684992683))) (node (node (lf 40133852274697) (lf 12953526425) (lf 1925227) (lf 835614)) (node (lf 101715631349911) (lf 106115288670369) (lf 16443580633) (lf 15369502784)) (node (lf 1400995) (lf 1504246261309030414) (lf 3408159) (lf 1400995)) (node (lf 131403384971407) (lf 1558296054712647754) (lf 3375473) (lf 131403384971407))) (node (node (lf 13624500363) (lf 1126003273486450858) (lf 1941613) (lf 1335408)) (node (lf 120409073885339) (lf 1876173) (lf 16846315739) (lf 128657222615126)) (node (lf 783718705347707014) (lf 50033618214931) (lf 3547567) (lf 783718705347707014)) (node (lf 106114751783081) (lf 9224371956382669815962) (lf 3391869) (lf 106114751783081))) (node (node (lf 82209907429036952849072136) (lf 139100906021045) (lf 1657386792259289136) (lf 138550143057966)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 139104127525053) (lf 16241279088)) (node (lf 102815948431499) (lf 16443416787) (lf 3277139) (lf 102815948431499)) (node (lf 12416622771) (lf 995415378645057692) (lf 85772107743256) (lf 12416622771)))) (node (node (node (lf 1543626759) (lf 106115288719541) (lf 1941733) (lf 1335326)) (node (lf 84022336846697872777953286) (lf 450591) (lf 139104664576181) (lf 15369453626)) (node (lf 53328528777233) (lf 7315628109) (lf 3195139) (lf 53328528777233)) (node (lf 15906250925) (lf 53332287348761) (lf 3309923) (lf 15906250925))) (node (node (lf 2885787659) (lf 3959840811) (lf 1630361895557480490) (lf 16912449566)) (node (lf 7969822190145161576596) (lf 1153027620096901296) (lf 15638143161) (lf 133053792796736)) (node (lf 1384611) (lf 62128917192783) (lf 3195173) (lf 1384611)) (node (lf 1071953480082866318) (lf 122610379350227) (lf 3506545) (lf 1071953480082866318))) (node (node (lf 112161729912970) (lf 1548349) (lf 139104127639757) (lf 105564793733166)) (node (lf 1286173) (lf 47834058006599) (lf 16846119099) (lf 14630649946)) (node (lf 11879653543) (lf 133605361361107) (lf 3293509) (lf 11879653543)) (node (lf 100617462112403) (lf 68725718605853) (lf 3539325) (lf 100617462112403))) (node (node (lf 10403094675) (lf 106115557138589) (lf 1666395641519685682) (lf 12214452278)) (node (lf 2080563215) (lf 58829174317131) (lf 9445872513899808129212) (lf 2080563215)) (node (lf 129204361715851) (lf 14832803989) (lf 3424599) (lf 129204361715851)) (node (lf 12685090997) (lf 14967062742) (lf 102264782405656) (lf 12685090997)))) (node (node (node (lf 10134610055) (lf 106115288719513) (lf 1612345848116068390) (lf 12885426206)) (node (lf 118209782161559) (lf 4362477601) (lf 9298262528114529304756) (lf 133053390143546)) (node (lf 53330676293657) (lf 13758980237) (lf 3547567) (lf 53330676293657)) (node (lf 1433647) (lf 119311441764505) (lf 3506535) (lf 1433647))) (node (node (lf 9597722763) (lf 103916399583387) (lf 131407411962027) (lf 12215148598)) (node (lf 50029859676187) (lf 581699) (lf 1108019664322756792) (lf 827470)) (node (lf 1482925) (lf 62128917192721) (lf 3309867) (lf 1482925)) (node (lf 62125695688721) (lf 121510733373595) (lf 3424627) (lf 62125695688721))) (node (node (lf 43432789811215) (lf 68723570810909) (lf 1135037413930598572) (lf 119858445107246)) (node (lf 121506840682651) (lf 56630151012359) (lf 1711436585663037532) (lf 16912449632)) (node (lf 15637815465) (lf 1089988771796639890) (lf 3162443) (lf 15637815465)) (node (lf 133603213631667) (lf 139103053766869) (lf 11677319184) (lf 133603213631667))) (node (node (lf 14161207443) (lf 139101174472861) (lf 134706483716275) (lf 12214640694)) (node (lf 18144022470673) (lf 58829174300683) (lf 2105567) (lf 18144022470673)) (node (lf 1417261) (lf 1540279456911376406) (lf 3391835) (lf 1417261)) (node (lf 1499191) (lf 1585320401054597152) (lf 10469228572) (lf 1499191))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 128658163130530) (lf 105563585773596)) (node (lf 46731190542357) (lf 532535) (lf 9224480055968940048562) (lf 133053121708086)) (node (lf 53328528793625) (lf 129206375243915) (lf 2023647) (lf 53328528793625)) (node (lf 7315267629) (lf 122609976631447) (lf 3318163) (lf 7315267629))) (node (node (lf 13356032135) (lf 106115288703129) (lf 13282128667113555558440) (lf 786462)) (node (lf 1253401) (lf 106115557105825) (lf 16577880247) (lf 119859653066816)) (node (lf 352291) (lf 44535523139655) (lf 3522833) (lf 352291)) (node (lf 131403519221927) (lf 14564270233) (lf 3457387) (lf 131403519221927))) (node (node (lf 13624270987) (lf 138001260109979) (lf 9224444023324234301610) (lf 14631067738)) (node (lf 120407060603027) (lf 1679561) (lf 16980599003) (lf 16241279054)) (node (lf 96218610196615) (lf 63227757764691) (lf 3244351) (lf 96218610196615)) (node (lf 62126769446929) (lf 9224371956933029675162) (lf 3187075) (lf 62126769446929))) (node (node (lf 11678113926) (lf 106115557187741) (lf 1657386792527921232) (lf 128654538260526)) (node (lf 121508719763613) (lf 7047028807) (lf 139104664527069) (lf 917606)) (node (lf 90067113590792198824411146) (lf 102762974726248130400632852) (lf 3457359) (lf 90067113590792198824411146)) (node (lf 8929061900174174208146) (lf 139103053717661) (lf 786448) (lf 8929061900174174208146)))) (node (node (node (lf 1335435) (lf 1107986675685179542) (lf 860261) (lf 10469900316)) (node (lf 1237015) (lf 483375) (lf 16980549875) (lf 117660227125306)) (node (lf 35736342732825) (lf 1679437) (lf 17249050817) (lf 35736342732825)) (node (lf 11611234445) (lf 9076798002144061472918) (lf 3473761) (lf 11611234445))) (node (node (lf 109962438189190) (lf 7084382990303170461848) (lf 1630362445917470794) (lf 15704342558)) (node (lf 119307817394327) (lf 141300197695649) (lf 16443449529) (lf 12885737536)) (node (lf 1466531) (lf 1504245711217672206) (lf 3473695) (lf 1466531)) (node (lf 131403384938639) (lf 1558296054712647706) (lf 3408241) (lf 131403384938639))) (node (node (lf 7453250302387237781643) (lf 1126003273486450842) (lf 68727060930667) (lf 16912769148)) (node (lf 120409073868947) (lf 1876181) (lf 16846315707) (lf 133055269191766)) (node (lf 819747502366670982) (lf 63227757748243) (lf 3178821) (lf 819747502366670982)) (node (lf 97318457409704) (lf 1810525) (lf 3416479) (lf 97318457409704))) (node (node (lf 1204243) (lf 103916399599773) (lf 1990771) (lf 102266795671606)) (node (lf 8117414155484147122316) (lf 15638143177) (lf 9445872513900345131228) (lf 16912449648)) (node (lf 129205167038635) (lf 14832836821) (lf 3391829) (lf 129205167038635)) (node (lf 12685058227) (lf 1135028616763703452) (lf 10200793112) (lf 12685058227)))) (node (node (node (lf 4764852231) (lf 101717107974297) (lf 2007269) (lf 11677319198)) (node (lf 100615582834835) (lf 385055) (lf 16980549845) (lf 12483084346)) (node (lf 53330676293661) (lf 7315496973) (lf 3293443) (lf 53330676293661)) (node (lf 15906349229) (lf 53332287332377) (lf 3359079) (lf 15906349229))) (node (node (lf 5033287691) (lf 103916399648939) (lf 131407546245323) (lf 11677319203)) (node (lf 7969822186296669536392) (lf 1153027620096901280) (lf 1153056760913527000) (lf 138551351017536)) (node (lf 1417379) (lf 53331750412305) (lf 3227941) (lf 1417379)) (node (lf 1071953480082833550) (lf 122610379350171) (lf 3539313) (lf 1071953480082833550))) (node (node (lf 112161730035853) (lf 68723839311931) (lf 139104127639725) (lf 11677491246)) (node (lf 85835946946058649289785356) (lf 56630151028807) (lf 2072701) (lf 138553095848026)) (node (lf 12416524455) (lf 133605361377491) (lf 3342661) (lf 12416524455)) (node (lf 133602945179827) (lf 53332555767837) (lf 3383707) (lf 133602945179827))) (node (node (lf 12013707411) (lf 139101174472885) (lf 1666395090623021106) (lf 117659958689846)) (node (lf 10551681742394114621454) (lf 58829979623499) (lf 2105595) (lf 10551681742394114621454)) (node (lf 129205167022219) (lf 1761367) (lf 3473751) (lf 129205167022219)) (node (lf 16443187381) (lf 1585320401323098192) (lf 105563317338136) (lf 16443187381)))) (node (node (node (lf 11208351879) (lf 12953526455) (lf 1612345298024710182) (lf 548894)) (node (lf 118209782145171) (lf 35738221944865) (lf 2023667) (lf 138550948364346)) (node (lf 53330676293649) (lf 15906611405) (lf 3383707) (lf 53330676293649)) (node (lf 3154468903) (lf 14564384969) (lf 3342697) (lf 3154468903))) (node (node (lf 11476770955) (lf 138001394393259) (lf 131407411765419) (lf 12483584058)) (node (lf 50029725442067) (lf 614467) (lf 1153056760108089528) (lf 1876046)) (node (lf 1876149) (lf 1712332) (lf 3326251) (lf 1876149)) (node (lf 62126769446957) (lf 122610245066955) (lf 3473779) (lf 62126769446957))) (node (node (lf 43433863553039) (lf 68723570745373) (lf 1067481769849749676) (lf 11677728814)) (node (lf 121506572230805) (lf 98530627489893313900199942) (lf 1711436585663037500) (lf 1876080)) (node (lf 12416524425) (lf 1089990970819895442) (lf 3293515) (lf 12416524425)) (node (lf 133602945163411) (lf 121510733455517) (lf 12214255632) (lf 133602945163411))) (node (node (lf 12013756563) (lf 9298023808194401697964) (lf 134706483585203) (lf 15369420854)) (node (lf 35736342749213) (lf 99739700883462732043010058) (lf 2056439) (lf 35736342749213)) (node (lf 3288703019) (lf 1540278906820018198) (lf 3440987) (lf 3288703019)) (node (lf 101717107957927) (lf 12986944727638820388896) (lf 10940022812) (lf 101717107957927))))) (node (node (node (node (lf 1204359) (lf 828762948696850582) (lf 133056209641634) (lf 10469621788)) (node (lf 99516339658901) (lf 532527) (lf 2007157) (lf 138550679928886)) (node (lf 35736342749201) (lf 129207314768011) (lf 1958111) (lf 35736342749201)) (node (lf 4094009357) (lf 9076798002144061571270) (lf 3375457) (lf 4094009357))) (node (node (lf 7305658333200028598407) (lf 12953526453) (lf 15638012073) (lf 827422)) (node (lf 88520954929301) (lf 141300197728433) (lf 16577650871) (lf 12885688384)) (node (lf 811043) (lf 1504246261309063238) (lf 3211543) (lf 811043)) (node (lf 131403519221903) (lf 977398781112287384) (lf 3506539) (lf 131403519221903))) (node (node (lf 11476885643) (lf 138001260044443) (lf 9224435015574619766954) (lf 1335392)) (node (lf 102814874558603) (lf 1745097) (lf 16980598971) (lf 16912449614)) (node (lf 100616656707719) (lf 63228026200147) (lf 3350935) (lf 100616656707719)) (node (lf 91880723694654925561987088) (lf 9224371956933029609626) (lf 3219847) (lf 91880723694654925561987088))) (node (node (lf 26939175854089) (lf 139101174472891) (lf 1657386792527921200) (lf 11677859886)) (node (lf 121508719730829) (lf 99135754527527676485877768) (lf 139104664527037) (lf 15704391786)) (node (lf 102816082665643) (lf 14564368595) (lf 3490127) (lf 102816082665643)) (node (lf 1482805) (lf 139103053652125) (lf 917520) (lf 1482805)))) (node (node (node (lf 1335443) (lf 1107986125593821334) (lf 1876195) (lf 138548935098396)) (node (lf 47830836387863) (lf 483359) (lf 16443662549) (lf 119859250413626)) (node (lf 53328528777241) (lf 6241755211) (lf 2105537) (lf 53328528777241)) (node (lf 15906218155) (lf 9076798001593970114710) (lf 3490145) (lf 15906218155))) (node (node (lf 109962438312073) (lf 1531963) (lf 1630362445917470762) (lf 917534)) (node (lf 119307817394325) (lf 141300197630113) (lf 17248887001) (lf 128655746220096)) (node (lf 1859747) (lf 62127843434573) (lf 3522847) (lf 1859747)) (node (lf 792729753094504590) (lf 1558296054712582170) (lf 3457393) (lf 792729753094504590))) (node (node (lf 1155085) (lf 1126003273486385306) (lf 68727060930637) (lf 100067235512366)) (node (lf 120409073868939) (lf 125358554317000) (lf 16846250203) (lf 14630518874)) (node (lf 1384489) (lf 63228026183699) (lf 3195205) (lf 1384489)) (node (lf 1466419) (lf 68725987057755) (lf 3473789) (lf 1466419))) (node (node (lf 5570256915) (lf 139100906021037) (lf 1666395641519816786) (lf 105565330604086)) (node (lf 2080595991) (lf 15638012041) (lf 9445872513900345131196) (lf 2080595991)) (node (lf 102816082649227) (lf 16443449557) (lf 3359063) (lf 102816082649227)) (node (lf 12148170901) (lf 1135028616763637916) (lf 95667712540696) (lf 12148170901)))) (node (node (node (lf 4764917767) (lf 12416639157) (lf 1612345848116297798) (lf 12214255646)) (node (lf 100615582834823) (lf 11732417493144888000542) (lf 16980549813) (lf 128655343566906)) (node (lf 35736342700049) (lf 14832738507) (lf 3350935) (lf 35736342700049)) (node (lf 15906218125) (lf 53332287234073) (lf 3408231) (lf 15906218125))) (node (node (lf 5033385995) (lf 103916399648923) (lf 131407546245291) (lf 11678277678)) (node (lf 7969822190145161560200) (lf 1153027620096835744) (lf 1153056760913526968) (lf 14630469710)) (node (lf 1417385) (lf 62127843434513) (lf 3326245) (lf 1417385)) (node (lf 1071952929991475342) (lf 121510733439179) (lf 3359091) (lf 1071952929991475342))) (node (node (lf 1171471) (lf 68723570860061) (lf 130307900154029) (lf 11677581358)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 68727329366077) (lf 15704342624)) (node (lf 15637749927) (lf 133605092909203) (lf 3211591) (lf 15637749927)) (node (lf 133603213615283) (lf 68725987057741) (lf 10200743952) (lf 133603213615283))) (node (node (lf 10403111059) (lf 106115557073053) (lf 138005152948403) (lf 119858981978166)) (node (lf 1318945) (lf 58829979639883) (lf 2105591) (lf 1318945)) (node (lf 8633859947400709554314) (lf 1540279456911474758) (lf 3490135) (lf 8633859947400709554314)) (node (lf 12685058197) (lf 1585320401323098144) (lf 10201333784) (lf 12685058197)))) (node (node (node (lf 13355835527) (lf 101717107875993) (lf 1908841) (lf 639006)) (node (lf 118209782145159) (lf 11806208974138999439392) (lf 2023639) (lf 12885450816)) (node (lf 106113677893785) (lf 14832738445) (lf 3293453) (lf 106113677893785)) (node (lf 97318524510375) (lf 119311441666201) (lf 3359083) (lf 97318524510375))) (node (node (lf 13624254603) (lf 138001394393243) (lf 9224444023324234498250) (lf 12885426211)) (node (lf 50029725442059) (lf 680003) (lf 1153055660596461752) (lf 835662)) (node (lf 1026919682631073954) (lf 1712328) (lf 3211569) (lf 1026919682631073954)) (node (lf 62125695672337) (lf 122610245001371) (lf 3506547) (lf 62125695672337))) (node (node (lf 95667109314694) (lf 95507501207548606221221916) (lf 1135037413527748780) (lf 11677769774)) (node (lf 121506572230797) (lf 118210990497927) (lf 1711436585662906428) (lf 16242221170)) (node (lf 15637881001) (lf 1744981) (lf 3359055) (lf 15637881001)) (node (lf 133603213598867) (lf 139103053766861) (lf 12482723856) (lf 133603213598867))) (node (node (lf 14161240211) (lf 9298010295745849426076) (lf 9224480056519836844242) (lf 12214648886)) (node (lf 53328528793629) (lf 99740291233316286277107722) (lf 2056431) (lf 53328528793629)) (node (lf 3020251149) (lf 122610110882003) (lf 3473755) (lf 3020251149)) (node (lf 101717107957911) (lf 1859683) (lf 95667980976156) (lf 101717107957911))))) (node (node (node (node (lf 1335431) (lf 1107986675685277862) (lf 1089999767986790562) (lf 119857237147676)) (node (lf 954862087250813074) (lf 532511) (lf 68727329415253) (lf 105565599039546)) (node (lf 53328528793617) (lf 119860459298954) (lf 1153058960071049438) (lf 53328528793617)) (node (lf 11879686315) (lf 9076798002144061571222) (lf 3408225) (lf 11879686315))) (node (node (lf 13745036271623) (lf 12953526441) (lf 128108407095464) (lf 1875998)) (node (lf 101715094462613) (lf 141300197728417) (lf 17248985273) (lf 12885729344)) (node (lf 1368227) (lf 1504246261309063182) (lf 3522845) (lf 1368227)) (node (lf 131403384971431) (lf 1794139) (lf 3285391) (lf 131403384971431))) (node (node (lf 13624369291) (lf 846779546229620890) (lf 9224444022773874507946) (lf 15704809578)) (node (lf 120407060603019) (lf 1745101) (lf 16846315755) (lf 119861129461846)) (node (lf 100617059360903) (lf 63228026216531) (lf 3522881) (lf 100617059360903)) (node (lf 106114751783085) (lf 9224362949183415074970) (lf 3375485) (lf 106114751783085))) (node (node (lf 82209907429036952849072140) (lf 103916399665309) (lf 1657386792527724592) (lf 133052584837166)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 139104664395965) (lf 138554169589866)) (node (lf 96218878664843) (lf 14832804051) (lf 3539279) (lf 96218878664843)) (node (lf 7852236853) (lf 1135028616763703500) (lf 16912449552) (lf 7852236853)))) (node (node (node (lf 89070240874630) (lf 1515577) (lf 1908965) (lf 286750)) (node (lf 47832447000599) (lf 450607) (lf 16443662517) (lf 12483035194)) (node (lf 35736342732817) (lf 5167996941) (lf 3162371) (lf 35736342732817)) (node (lf 12685025453) (lf 1777753) (lf 3514795) (lf 12685025453))) (node (node (lf 1138699) (lf 4094124083) (lf 1630362445917274154) (lf 16241279006)) (node (lf 119309428007049) (lf 869298094524989600) (lf 17248755897) (lf 12885819456)) (node (lf 10773348927599370633250) (lf 62127843434569) (lf 3178789) (lf 10773348927599370633250)) (node (lf 1071953480082866342) (lf 1558295504352788506) (lf 3482023) (lf 1071953480082866342))) (node (node (lf 9887797121270329483274) (lf 1126002723126591642) (lf 68727060930605) (lf 102266258800686)) (node (lf 981870491076804746) (lf 1630279) (lf 16846250171) (lf 14630568026)) (node (lf 7046832169) (lf 102157552558725185994768402) (lf 3260741) (lf 7046832169)) (node (lf 102816619602099) (lf 53332555816989) (lf 3506557) (lf 102816619602099))) (node (node (lf 5570453523) (lf 139100906021021) (lf 1666395641519816754) (lf 12214362166)) (node (lf 2080595983) (lf 1663051) (lf 9445872513900345000124) (lf 2080595983)) (node (lf 129205167055019) (lf 16443482325) (lf 3408215) (lf 129205167055019)) (node (lf 16443154611) (lf 14967070935) (lf 100065759117336) (lf 16443154611)))) (node (node (node (lf 10134560903) (lf 106115288719529) (lf 1612345848116297766) (lf 12482723870)) (node (lf 118207768879239) (lf 1581121) (lf 16443416757) (lf 12483166266)) (node (lf 53328528744465) (lf 15906480331) (lf 3482023) (lf 53328528744465)) (node (lf 8707709976289488486540) (lf 14564384981) (lf 3457383) (lf 8707709976289488486540))) (node (node (lf 5033517067) (lf 138001394393267) (lf 130307900334251) (lf 12214255651)) (node (lf 1269787) (lf 1153027619828400288) (lf 1153056760913395896) (lf 786510)) (node (lf 1482921) (lf 62128917192777) (lf 3162411) (lf 1482921)) (node (lf 1450033) (lf 121510733439131) (lf 3391859) (lf 1450033))) (node (node (lf 43431850270727) (lf 68723839311901) (lf 139104127393965) (lf 117659421818926)) (node (lf 85837127663781805736280076) (lf 47834057990151) (lf 68726792364093) (lf 917600)) (node (lf 12416589993) (lf 981902380739747986) (lf 3457353) (lf 12416589993)) (node (lf 102816619585683) (lf 68725987057693) (lf 245776) (lf 102816619585683))) (node (node (lf 12013723795) (lf 139101174472877) (lf 134706483716307) (lf 12214599734)) (node (lf 18144022470681) (lf 50033081278475) (lf 2105583) (lf 18144022470681)) (node (lf 8633913990596238000266) (lf 1540279456911474710) (lf 3359067) (lf 8633913990596238000266)) (node (lf 16443220149) (lf 1585320401323032608) (lf 128653061865496) (lf 16443220149)))) (node (node (node (lf 11208417415) (lf 12416639145) (lf 62129454243913) (lf 14362001438)) (node (lf 819738705199775878) (lf 106115557171377) (lf 2023607) (lf 12885540928)) (node (lf 10805805208) (lf 15906480269) (lf 3375377) (lf 10805805208)) (node (lf 131403519221931) (lf 14564384921) (lf 3391851) (lf 131403519221931))) (node (node (lf 10403045515) (lf 102816351084699) (lf 9224444023324234498218) (lf 12886237248)) (node (lf 50031738724379) (lf 811075) (lf 16980599027) (lf 15704342606)) (node (lf 1368103) (lf 1728595) (lf 3244349) (lf 1368103)) (node (lf 62126769446953) (lf 120410684874907) (lf 3252619) (lf 62126769446953))) (node (node (lf 9597698182) (lf 106115557187765) (lf 16040943791) (lf 15369355310)) (node (lf 121508719730843) (lf 13423403142) (lf 1711436585126035516) (lf 16913309820)) (node (lf 8560118009301034123400) (lf 7852433491) (lf 3408207) (lf 8560118009301034123400)) (node (lf 6863008549520194945170) (lf 121510733389981) (lf 12885426192) (lf 6863008549520194945170))) (node (node (lf 14161436819) (lf 9298023808193998979228) (lf 9224480056519836844210) (lf 128655075131446)) (node (lf 18144022437905) (lf 129207314784459) (lf 2056415) (lf 18144022437905)) (node (lf 7315234859) (lf 119311441748119) (lf 3490139) (lf 7315234859)) (node (lf 135802102669491) (lf 63229100089443) (lf 100066027552796) (lf 135802102669491))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164a376c3310649 0x10402e45938ba6 0x151e28c85468ddf 0x175a1cec39d0599) (w 0x145c2cb46f18672 0x1bd62e985a88de7 0x14b237bc3210599 0x163c29045198a32)) (q (w 0x14b60b781b48a43 0x82a37cc1d90411 0xfe237dc095028e 0x186237ec339022e) (w 0xe2a336c66d0522 0x4142f14097812e 0xa0432741058212 0x77400746ff850a))) (q (q (w 0x10c22147018256 0x7a40ef47038362 0x1acc131869a8e0b 0x9e413786868e0f) (w 0x172c2c347078e0e 0x1c2e1fb87098b92 0x18c2386c51b0b8d 0x163213cc61904f2)) (q (w 0x16bc2b1470f8b1e 0x15962c785648ac7 0x3a388c2890c2d 0x15da061c0c3018e) (w 0x1c4e2c285778ba6 0x30e31d80c30d19 0x3040628643001d 0x171a061c0c30192)))) (q (q (q (w 0x192c00746438aee 0x18fe31f800e8e2b 0x3a322c645001d 0x63c13e463b8c76) (w 0x154a38bc2b3056e 0x1c6629a82c10a2a 0x8221ccc3990739 0x17042b8439d894a)) (q (w 0x1c6e2e9856c8ae3 0x1c76140828d0c31 0x158231cc639001d 0x1c7e19483790ae2) (w 0xb320b3c1670361 0x1c6c2c2472187ba 0x1c962e585c88e47 0xb02393c1550279))) (q (q (w 0x104c27647298a96 0x192c09e472b8822 0xa44309464b8dbe 0x1852396c64d0dbf) (w 0x1cb4397c293051e 0x4bc28a85348e63 0x14d625185068a2b 0x1852399c03f0369)) (q (w 0x122c25b42838506 0xac40c382488e6b 0x123c393473784c2 0x49c25b84bb0826) (w 0x92c02282488e4f 0x1cee28582b28e73 0x110a39ec16f035d 0x11fa39fc4cf02de))))) (q (q (q (q (w 0x1c342ae47418916 0x142c26185068e1b 0x1d162e9855c8e87 0x1d2619487478b0a) (w 0x15bc2bcc5cb0af1 0x1d362b1852a8e97 0x1d3e31783470c41 0x10643a8c6f30ae5)) (q (w 0xa34327475386f2 0xa2c30b47558c26 0x1d3a145c7550526 0x1ac23a7c4d10996) (w 0x134426586a3068e 0x186414286128eaf 0xa1c14986508eb3 0x1ccc12647598eb2))) (q (q (w 0x1cce28284ff02da 0x2223adc635001d 0x1c6038837101b6 0x226350871f0d3d) (w 0x18aa06dc641001d 0x1b321b8c62f07fe 0x522320c6090172 0x11d40f14149824e)) (q (w 0x73c124475d83de 0x104c25a475f84be 0x75c1044761881e 0x145c2d647638126) (w 0x1b641e886cc8a2f 0x64c22145ad8c12 0x174c2ce46cd8312 0xbbc19f83c88ecb)))) (q (q (q (w 0x1da62e085b88ecf 0x16d23b5c0c9023d 0x1d942e3476d8ba6 0x7a40f8824a8edf) (w 0x143e2e1850e8ee3 0x11ba3b9c5cb0b6d 0x16522dac51b0b6a 0x106c2dbc5b70b96)) (q (w 0x1274365477588e6 0x167421646cb8936 0x1c942d5451b8a36 0x4b420684048b3b) (w 0x11402384468eef 0x10402184468ef3 0x1bd637a855c8ef7 0x19ca3bec33908d1))) (q (q (w 0x10123bfc49f093a 0x128c20247818936 0xf661ec8720880b 0x168a390c3b70499) (w 0x63c0d845a38b5e 0x172c2cf47838312 0x1e161b483588b3f 0x16e62dc85c10b41)) (q (w 0x152c2acc5c30ab1 0x13ba17dc2c105f6 0x112c26f45c184ca 0x1e2627886b28f0f) (w 0x1e2e26483530791 0xe323c6c44b08cd 0x12ca3c7c01f0046 0x11c1844791890a)))))) (q (q (q (q (q (w 0x12ec0f984988f27 0x6240d647958966 0x1e4620e87908f2f 0x109a115c1e90455) (w 0x1e6625984b702ba 0x5223cdc1590975 0x152a3cec20902a6 0x143e16080010a1e)) (q (w 0x3a2a5c45f0805 0x76410641318262 0x1e860ec824e8f3f 0x98412647a389fa) (w 0x4ba3d3c4fd0f4b 0x103420147198e32 0xfac16383ec8807 0xfb619c83f887d7))) (q (q (w 0x4f23d4c58f0b61 0x8340f8816b02a6 0x128c125824f0412 0x12841c347ab83b2) (w 0xe6404b47ad86a6 0x1ebe1b7847c812f 0x12ca39ac49b0e69 0x12da3d8c4250736)) (q (w 0x1ce20aec4b302ba 0x27400747b389e6 0xc541e147b58136 0x76424147b78792) (w 0x74410447b98996 0xf0c3c983c08f77 0xc9c3a383f28f27 0x112c21547bd8662)))) (q (q (q (w 0xde439183f88f7f 0x1f0e08e82b28f83 0xd061a483410a1d 0x1f1617a80b90759) (w 0x1f1e0f781f70491 0x13aa3e4c4cb0a0d 0xf341d647cb897e 0xeac38983f48f9b)) (q (w 0x1ea63d4858c8f9f 0x118a3e8c1d908fd 0x195219bc41f066e 0xcc423147d38662) (w 0x131c0b987a08fab 0x1f660a881488faf 0x1f6e2c884010829 0x82a3eec1d90515))) (q (q (w 0x1f0a10ec145043a 0x154c16047df84c6 0x1f8628685068aa7 0x12043f1c7dd0e59) (w 0x163c2ba47e5891a 0x194637f86508aeb 0xe1a37fc2df0709 0x137a010c3850042)) (q (w 0x1f9e2c6858f0b9e 0x16bc2b947e987ea 0x172426f47eb86f2 0xe3c25d45c98b96) (w 0x1bfe01086fe8fdb 0x81c104801f0291 0xe3c3f585968fdf 0x4fc393808b0836))))) (q (q (q (q (w 0x4f410f82070412 0x1eac3264597891e 0x197c31a828b0522 0xa2a3d5c613098e) (w 0x82a3f5c75904ca 0x15c41bb47f182ae 0x1e410445898b12 0x123c0e9847e8fe7)) (q (w 0x118c2ce84d88feb 0x131c3f184828fef 0x27e3ee809e8ff3 0x92414547dd871a) (w 0x120424284dd04a2 0x16342c785cf0fba 0x12023eec3cd07e6 0x1f74334848b013e))) (q (q (w 0x10e426382df071a 0x1bfc1cf838f0ff2 0x27e33286550662 0x82c10d879f0ca1) (w 0x1e3c3968651813a 0x26c396409f813e 0x27c00282df071a 0x142424587ca813f)) (q (w 0x1fe62c283f68fbb 0x141c3fdc50d0eb1 0x1ed204fc4c7013e 0xb7c1c6828b019a) (w 0x1ed43c786508f6b 0x1edc31a86df0c9a 0xb34263809f0cb2 0xe7204fc65b0cbe)))) (q (q (q (w 0xe0439346518956 0x86c1ce82070e6e 0x13e4145875903b2 0x27c30982910c9a) (w 0x1cdc2cb409f898e 0x143410d83fd0902 0xa2c3ac87b903b2 0x107c2c187da8b2f)) (q (w 0x4400083410a26 0xdd41bc82f70692 0x15742b686ed0652 0x16142c785d30b32) (w 0xcc416a83f30b1a 0xbde0aa84268023 0x195c33086350b2d 0x131c32a82d50cbe))) (q (q (w 0x1cb4330809f0cae 0xd0624284dc813f 0xd2624781d30901 0xfca2aec48509b1) (w 0xb022b6c3790e46 0x1d1c1fb45518aa2 0x165e02c858d864e 0x15fa2e9c74907f1)) (q (w 0x3341e4457f8b1e 0x131c3f2809e8b1f 0x23408187c0813f 0x10f402483068c6b) (w 0xb54192478f887e 0x1bb616a86ec8f6b 0x81a04fc49b013d 0x12da3edc209003e))))))) (q (q (q (q (q (q (w 0x4b420147e58436 0x78e09581e28807 0x101a24cc4130931 0x4ac0f04407825a) (w 0x5de094817683c3 0x52a0bac12902e9 0x4ac0ef414b824e 0x116e208845a83bf)) (q (w 0x1172213c40f084d 0x104422c445d8822 0x1c16095870488b3 0x1e2a3aec12b0eb9) (w 0x4b43c0478b87de 0x101609684048f03 0x1ee22a5c12d0a95 0x128c3cf47b98946))) (q (q (w 0xa3e14786de8f3f 0x108a17ec2bb05f9 0xaf41a7440b8816 0x58e0918162857b) (w 0x100216dc2b905b5 0x12743d84125824a 0x87604a821c869f 0x1c9a200c4a30f91)) (q (w 0x144c00044238936 0x628880008a27 0x4ba288c52f025d 0x14cc097452f8a62) (w 0xa562a18294825f 0xb02298c54d0581 0x155c17242c18a9e 0x172c2b5836285cb)))) (q (q (q (w 0xb962d782e486c7 0x149a291c5490a45 0x170c29b45278a92 0x62e280008a67) (w 0x14c2297c5c50a5d 0x16fc09745318b8a 0xb062d382c0825f 0x156a28ec5830a39)) (q (w 0x160c28945378b06 0x150e2c185508a27 0x3a29dc5450a75 0x4b40074127824e) (w 0x4a6094800e825b 0x3a095c12b001d 0x184400741338266 0x1526324800e8a8b))) (q (q (w 0x3a2a6c5fb001d 0x1c09e400f8c8e 0x2e005813c800f 0x492006c00d0279) (w 0x101a092c409057e 0x10342a5413d881a 0x101e17a87b4857f 0x4aa204c5790abd)) (q (w 0x5d22a5c00b000e 0xd9c3d7454f808a 0x11fc1b484828aa3 0x156e3b787be8aaf) (w 0x137c2b5c6430759 0x2fe12a83d1017e 0xc9a2c1c3d10f89 0x1e41ab45a780b2))))) (q (q (q (q (w 0x16fe03f83568b5f 0x119c2e1c59d09b5 0x34003875a8b8b 0xcfc24045cb8016) (w 0x184613284f08bf7 0xad2321c33f06ed 0x1582323c1b704a2 0x1b7e23686498ed2)) (q (w 0x15e02b82d90651 0x19262378649064d 0xdda393c7250b29 0xa723a5c3ab0e96) (w 0x1ebe2e8876f8a8e 0xdda3d8c18d08b9 0x6c093408f811e 0x113c22687188f6b))) (q (q (w 0xacc0c781ca8e33 0x112c23147c9856e 0x1ffe16a84148ffb 0x2e4400c3d10755) (w 0x20163b4857a9007 0x63c2e5c65f0b95 0xf8c1f282cc900f 0xb3c19f83849013)) (q (w 0x5442e5480b8752 0xb341a8809e901b 0x1bc15e43518cbe 0xbf2037c46f08da) (w 0xce19483250066 0xfd215ec5150b35 0x141a17ec4dd0e12 0xc141e2459b8a16)))) (q (q (q (w 0xc141e3480f819a 0x1e8c2004811819a 0x2056132824c9027 0x92a2c4c58907e9) (w 0x31412648178192 0xd6240dc1731033 0xdd240ec3c500fa 0x94426e481f85aa)) (q (w 0x208e16a83789043 0x2096130816b0499 0x209e196844d08c5 0x81a414c3090789) (w 0xc9a415c4a303b2 0xf5c1fb482d8e9a 0xf7c1ed82cc905f 0x111c18d87b087b7))) (q (q (w 0x156439443df887a 0x143415845598066 0xfda3d8c21b0e53 0x9561eb82550fce) (w 0x83410581e903c5 0xe6c1cb82cc8fcf 0xe8c1d082cc9063 0x20ce1b787948743)) (q (w 0xf0241ac499096d 0x1144166481d903a 0x143411484ba906f 0x125410a84b49073) (w 0x9a4277483b8a12 0x78241ec509092a 0x20fe124824d00f6 0x58a420c2090c99)))))) (q (q (q (q (q (w 0x1112288c5110a66 0x75c10645338eee 0x13643c884629087 0x161c392858b0a2e) (w 0x211e10a84b6908b 0x212613381cf0495 0x1262425c1f70931 0x213e213884d826e)) (q (w 0xeb2428c4cf0a0d 0x207a389c3f50e26 0x194423f481f868e 0x123c42346518936) (w 0x1ea41fb48538936 0xc6c18b83c090ab 0xf761ee87dc90af 0xd4c1f788571061))) (q (q (w 0x1c3c1fc48578992 0xe1417486fe90b3 0x21760ec824a90b7 0x14dc33283310065) (w 0x1bcc20a81250b22 0xb541ba85730ac6 0xd4419f830b0cc2 0x19642358429013e)) (q (w 0x49619887fc8067 0xd46418885707b9 0x1f74276826f07d1 0xf7625f848b0a12) (w 0x14de23e85bf08fd 0x1fba2c8c2610561 0x56421345bf83b2 0x215e24284b48ffb)))) (q (q (q (w 0x217e16284930f31 0x23a430c45309d9 0x4441fb408f8722 0x1ea423348638672) (w 0x1552433c3f710cb 0xb141f445318a62 0x6ec0df85148aab 0x10740db84648377)) (q (w 0xaca434c4b50562 0x26c1c3486b8436 0x7f41c5486d86aa 0x2086242882090df) (w 0x93a438c7250ab9 0x2084240487383ba 0xd941ad48218496 0x21de2ba85bc90eb))) (q (q (w 0x11a243cc49f0c99 0xd1c1bb487b8f52 0x21f61a3837486ef 0x12da43fc7010495) (w 0x6442764881892a 0xbac3fe82b69107 0x134414548858962 0x22263e98468910f)) (q (w 0xca417280650389 0x1c6429782d30a7a 0x194c32e84870912 0x118c23481830c66) (w 0x2dc3d540658a2e 0x195c19f837f0f9e 0x1943338011013e 0x194c32e83cd09ba))))) (q (q (q (q (w 0x1d1417582970c66 0x209c2c387250b0a 0x162c28b81250cc6 0x10741c780f507f2) (w 0x98c14540118662 0xcc1a986568307 0x13740328667013e 0x19640c185fd07ae)) (q (w 0x109c128814d0022 0x198c0db82b10cc2 0x145c392812508d2 0x16142c585870e8a) (w 0xa5c332833107f2 0x12c4175841d071e 0xf5c3f4401181ea 0x221400886548067))) (q (q (w 0x172a008c65b0cd2 0x14ca04fc59104be 0x133c19381c585de 0x184c1458059030e) (w 0xd8a169c5d90396 0x79438c83450106 0x17b425a8499090a 0x195c1cf849d072e)) (q (w 0x18cc329865d103e 0x20e333838f0cd2 0x7bc147837f1081 0xbfc25a84990782) (w 0x197c418849d072e 0xd0c2ac428f899a 0xa3c32b82d506ea 0x108420f80830cb2)))) (q (q (q (w 0xe3c329865d0cc2 0x19a42258663089a 0xcc433483d70cce 0xa3e1b684988107) (w 0x193424f82e5896a 0x184c09b83438522 0x11242c2874505a6 0x145c233844b0cc6)) (q (w 0xacc07a83f90b16 0xcc415881b7071e 0x1cda169c6650cd2 0x131c1b1c28b0fc6) (w 0xa44103864c873f 0x544297c6130fc6 0xe7e1cf853d8b96 0xb4c24d84b5091e))) (q (q (w 0x145c233844b0cc6 0x195419883f90b16 0x6dc1c786690cca 0xb4e15980f50562) (w 0x72c30981390685 0x127c28343438562 0xa2c14884cf0c9a 0x21941f645598c26)) (q (w 0xbbc37646338672 0x1e04330865707be 0x12d427d8501093a 0xd0a1efc6650cbe) (w 0xb4c32d4343909a 0x127c42b42d38022 0xf5c326872509ba 0xfe42fe82890b0e)))))))) (q (q (q (q (q (q (q (w 0x27c07a81830c9e 0x21e204fc251056e 0x7dc32784b50512 0x201c04f428984be) (w 0x20c032409f8512 0x1c9426e84df0cc2 0x161c1eb87450e36 0xfe42fe85850b16)) (q (w 0x94414b80f50306 0xcc404f814d0cce 0x11a2032c669071e 0x1d1438d85170106) (w 0x18cc2c2858b0b0e 0x17f41eb811107ea 0x6dc2ec828b04c6 0xe3c1988065056e))) (q (q (w 0x1d141ef40658cd2 0xdac1f984990b0a 0xa241c780650796 0x1722032c6650662) (w 0xfe42fe858707ae 0x20e12880f50306 0x98c31981110bf9 0xadc0db828b0bb2)) (q (w 0x194331844b0106 0xe3c33486650662 0xf5c17e40658caa 0x3d40c185fd0107) (w 0x44417e409f84a2 0x63c29e414d87ae 0x121404f82fd856e 0xa24032849b096a)))) (q (q (q (w 0xe3c32d866905a6 0x86c39640658022 0xd0a032c06505a7 0xd8c406434386da) (w 0x12d41a1848f0a5e 0x4e40e543438562 0x140c1cf4363826e 0xac41b184990562)) (q (w 0xe7e28184b506da 0xa2404f82fd0931 0x12141c78669073e 0xa2628184b506da) (w 0xadc0db87d30b89 0x112c1a18251013e 0x12d424282890cc6 0x13fc1c786690cca))) (q (q (w 0x196c03282d30a06 0x5440e540118022 0x14618c805080cb 0x12f2008c50d0021) (w 0xa2c12f85cb02b2 0x27e15982b7031e 0xa261eb81830bf9 0x1c9426e8485013d)) (q (w 0x176419c83f70b0e 0xa2c13185fd01fa 0xacc14482510c26 0x145c444409f8cca) (w 0x1f4c1fb42898b16 0x12ec20e828905fb 0x184c148864d093e 0xa2615881b701ea))))) (q (q (q (q (w 0x198c28185010ab1 0x137c242844b096e 0x1c3c17e431989ba 0x94407a83190b9e) (w 0x4404f86650512 0x12ea04fc6690cb6 0xbf60ac8289893e 0x193412681870396)) (q (w 0xa2c15882910192 0x17f444381830c26 0x27c1e683d70cb2 0xb4c008865b0cd2) (w 0x7c03c81268023 0x60e0b6824c813f 0x13cc169c16f049d 0x3400586388633))) (q (q (w 0x32412643438cf6 0xf7e1e787ce873f 0x11f21a1c0070685 0x13ba25ec36d06ca) (w 0x3d415a452f83d6 0x15661b285ae8a7b 0xc1a2d7c1d50491 0x1726223843f062e)) (q (w 0xd0a327c747064d 0xe443bf43438cf6 0x754247847e8ca7 0x93403d82488cbb) (w 0x19c42d3861480f7 0x17fa2d3c74505de 0xf341eb86750192 0x169e2d3858507ee)))) (q (q (q (w 0x19340d8801b035d 0x110a32fc1b70372 0x56c01646698636 0x20cc259402d815e) (w 0x1e544278798815f 0x106c2db846c82b7 0x1c6622484668ddb 0x163a2dbc5b708dd)) (q (w 0x7ac13f458f89a2 0x80c127472d831e 0x1e0643a838a8eff 0xb7a3cac0770255) (w 0xe341c382e785ce 0x1f8e1a984828f57 0xe3427782dd07b1 0x11cc237833f090a))) (q (q (w 0x49c0da47e987fe 0xc6c22e48078252 0x20ce2608506901b 0xfee3c687a907f5) (w 0x107424285c308c9 0xb6a2e1c4bb096e 0xe2a15cc2b90a62 0x212a16dc2eb05d2)) (q (w 0x109c25c453189ce 0x10c43b384729083 0xe1c00e82e68ecf 0xc6c222484b871a) (w 0x213626682ff078a 0x932427c19308b9 0xd9c1e2486589a2 0x136a43cc58f06b2)))))) (q (q (q (q (q (w 0x7ac0f148858896 0x131424587d0910f 0x111411981de9113 0x1f2c276831503d6) (w 0x8cc222488b88a2 0xed63e584ed076a 0xf12274c4e90e41 0x141a390c4470a0a)) (q (w 0x1c821ddc4330776 0x13a627484ef046a 0x8cc28383b109dd 0xed41dd84e9086a) (w 0xbac29b84b50e0a 0x1fc44582cd1062 0x1424245847f08fa 0xf721d8c49b097a))) (q (q (w 0x4ec20881df076a 0x1fc44584bd0762 0x122c24d847f08fa 0x9b427641df8a12) (w 0x7a4207854b08a6 0x12dc0ae84b30e0a 0x11f403f81df0a12 0x77e24d848b08fe)) (q (w 0xc5e21f8317088d 0xfe21d8c33508d1 0x177a1dac3310c9e 0xeee3528619020e) (w 0x10d6259840f0f31 0xc1a274c1050775 0xcc41934537808e 0x186408985f88c9f)))) (q (q (q (w 0xefc29b44e989d2 0xefe11f8317088e 0xc5c21f884f0499 0x14e21dfc3bf0a6f) (w 0x14e2289c1630a26 0xc40b1804f0a3a 0x131428586108063 0x1a28ec3cb009f)) (q (w 0x152a308c1c9038e 0x5da382c1c9038e 0x1c31d47218312 0x1852427c6910016) (w 0x102419347118e22 0x49c0d7488b875a 0x223600580070252 0x1ed2447c5050f25))) (q (q (w 0x1ed60d881af007e 0xa44448c28d0cd5 0x213e006884e9127 0x1ed2449c8930e21) (w 0x34446489580f6 0x225644a824c911b 0x225e313888d02ca 0xa0e33682870505)) (q (w 0x19b61db836706b5 0x189c003800b0a89 0x1bd637a83269133 0x226e19a82f50f1a) (w 0x2266313800d1131 0x43c1e887af0f0d 0x15ac3c347af84ae 0x3431f489d85ea))))) (q (q (q (q (w 0x5940b68007113f 0x2c44f48a18d52 0x137244fc6a9000e 0x15ae1e884850ad6) (w 0x228e11482210505 0x1bb2452c3cd1139 0x1632376c2d5068e 0x19222c6c33305ea)) (q (w 0x10fc22183fd05de 0x1aac16a86a08c93 0x22a60f88248914f 0x22ae0ab8153035d) (w 0x116a456c26d107d 0x13bc27688af8636 0x22ce1e7858c9163 0x22d60b287830499))) (q (q (w 0x6b2454c1e91151 0x1b0245bc15702a6 0x183245cc3330672 0x11a245dc3cd079e) (w 0x6e4319485590aa 0x174e19985d2917b 0xe2c012839b0059 0xb619e86f6804b)) (q (w 0xc9237bc5010f55 0x1edc18448bf85ea 0x1db43b347b78792 0x16e423947678eca) (w 0xf0c177833f0862 0x16141fb83cb078a 0x8322dcc3ff0ece 0x17223b3c4a5028e)))) (q (q (q (w 0x1b4a2e4c45f099e 0x181e45d860707ae 0x13b245dc4cf02e9 0x16c38f48c18916) (w 0x11a202dc2d5066a 0x1d142d8832905c6 0xa4034851f0a42 0x9140da4029866a)) (q (w 0x5bc45742458a0e 0x22a428fc4ef09da 0x1434159452183e6 0x171c1b8851a8e3f) (w 0x100c22587870906 0x93c18c81610c56 0x13cc03a807900ee 0xada18cc62909ea))) (q (q (w 0x1c34193451b8a1a 0x22ce08888b28e1b 0x230e31c82910a89 0xd0e44c82910685) (w 0x14b22e4c16f0b91 0x5bc223452d88be 0x17ee24285fa918b 0x16b2463c4490e7d)) (q (w 0xa4433b45ad8c0e 0xa4431646078c46 0x143415a46778d02 0x89c15b46818506) (w 0x97c1a188c98a1a 0x1a06141868104c2 0x18aa463c8c70c55 0x89438f48cb8896))))))) (q (q (q (q (q (q (w 0x71c0e4834304be 0x1a0639882830d02 0x22c2457c8af09dd 0x148415941f383e6) (w 0x148612f84c50a16 0x119a466c59f0f7d 0x6ca463c78d118e 0x1414467c019003e)) (q (w 0x140c10582070f2a 0x1104263877691a3 0x133c44b48d38886 0x64422f81350272) (w 0x15ac31048d58326 0x17e431880cb0902 0x9b405b87b500fa 0x93c128818f04d6))) (q (q (w 0x189c20281d90492 0x12dc17582f68ad7 0xbdc25d48d7896a 0x235c24c836d058a) (w 0xcec161833c91b3 0x1f1c022824a8677 0xcf627f81ef03ee 0x14140c68191035d)) (q (w 0x9b43c3863091b7 0xcc41fb48dd84a2 0x237c0db853c91bf 0x173c28b870f08ce) (w 0x5da29ec3310b9a 0x1dda470c1b30082 0x9bc1cf48e388f2 0x239613282b0873f)))) (q (q (q (w 0x131424a826909d9 0x23a611388e491cf 0x1882475c21f0511 0xbd430e48ed85ea) (w 0x32426883c291df 0x17e4064861691e3 0x1b32129c25704a6 0x1c2c26e48f3899a)) (q (w 0x86c2c8470b87ae 0x1d0625f874091eb 0x224a058c8a30161 0x224a47bc22d093e) (w 0x86c14448f9845a 0x7dc0c7889891f7 0x86c25b82b3056e 0x23e447b828d071e))) (q (q (w 0x72410b82b691fb 0x1c7447c88fd11ff 0x11ec03f81e291fb 0x1b7c203447b83de) (w 0x81a203c3ff068e 0x11ec1ce46df83de 0x26c2a24901870e 0x1e40a380a09207)) (q (w 0x241623d8209040e 0x16ec483c6f3082d 0x81c236813f1213 0xd4c23d862f06e2) (w 0x117c314885b067e 0x242e1f7841d090a 0x10b426e83110581 0x1bc118822f0ad2))))) (q (q (q (q (w 0x167c3b9872508de 0x18a41b884170b2a 0x18bc3158207027e 0x1324266875d0c62) (w 0x26c48585070e86 0xe4c30f83ef1202 0x107431183950722 0x86c3f288fb090a)) (q (w 0xe3c30d86250bd6 0x23e447b828d045a 0x105a037c3a70e3a 0xe442fb422f8e4e) (w 0x1e5c13e42318daa 0x1c1415842c18546 0x7bc0f1848b0582 0x100c24142c18406))) (q (q (w 0x71c13b82b08623 0x122c0f1800d0ad3 0xce442a45f783de 0xac431681b70bae) (w 0x1d0e46f861c8e4f 0x13742e7870f0c5a 0x3d41e6872704a2 0x6ba3cbc41d090a)) (q (w 0x9e408f40418082 0x7240e3889890ab 0x18c424a88550562 0x23ec10d86230f2e) (w 0x1e5e310838f0fca 0x82c103807703c5 0x21540a0889890ab 0x20ce22f88329203)))) (q (q (q (w 0x23f438e806f0f2d 0x23e447b828d0502 0x1e5e286861880df 0xa2c146828100de) (w 0xbb447d406f845a 0x2c405a80950056 0x7240e3889903ea 0xe3c45182b3056e)) (q (w 0x15a438586308057 0x121412881f71132 0x226424a8630816b 0xac439381c707ae) (w 0x122c13e40b5816a 0x4d40e489010562 0x18b419c80b5026e 0x127c3f6841d0fca))) (q (q (w 0x3d408e85d70bf2 0x228c1c786230056 0xa3430c871100de 0xae116828b0502) (w 0x175c2fc8339105d 0xaa037c0f5023a 0xa0414686190a1a 0x22640ac87ec8057)) (q (w 0xacc15b827504e2 0x2d6286849f0432 0x7d613a82711131 0x6ca381c1710e05) (w 0x89444c40418082 0x1d4420b470b844e 0x81c045813f06ee 0x13ec20e84b10412)))))) (q (q (q (q (q (w 0x133c1b844b1871e 0xa0414186170962 0x81a258c46b0c32 0x1c4627d8855046e) (w 0xd1c1bb887708e5 0x5640aa81b28e4f 0x23de24d8482905f 0x12ea3f1c4a10fc5)) (q (w 0x23f624e838505d2 0x1f02460c4bf1181 0x1d441bd490185aa 0x1d461ff83470836) (w 0x92c126816d0f29 0xf2c1e185ac9217 0x8a4131871e921b 0x175c08d86228453))) (q (q (w 0x5bc3e34105820a 0x1034202411b89e6 0x243e1bf8558880b 0x19b2298c36f0a61) (w 0xf4028466d80fa 0x14620782f6807b 0x209217bc49f1075 0x131441e440f899e)) (q (w 0x1cfe22f873e904b 0x23ea1ddc1050775 0x142c472483b8a1a 0x1d0624d8740907b) (w 0x1f8a472c50911cd 0x142446047e38992 0x8a608e82289183 0x166a1a4c49f0691)))) (q (q (q (w 0x133c407459b898a 0x20462678810901f 0x21b240dc4cf1035 0x132c439486d894a) (w 0x2226251888890e7 0x19722a5c00d0a95 0x5f4018465d8996 0x77e25f81de8063)) (q (w 0x15a23f2c49f0fc9 0x13141cf45698a16 0x1d9e04e8766873f 0x1bda2dfc4a30b7d) (w 0x117c38146f78a0a 0x239e1cd88fc8e07 0x18d242fc2cb10bd 0x48c28946358722))) (q (q (w 0x144e09c85208247 0x212a290c76111ad 0x117c447484b8032 0x9624e8024911f) (w 0x18a410c4cb1041 0x1972030c0610006 0x131440a40638936 0x1f9628687e48cbb)) (q (w 0x212a40ac50910bd 0x13f4447485f894a 0x1ebe0e187ae911f 0x116a3f4c3ef0fd1) (w 0x208c33848d7831a 0x1a44427467d8cfa 0x1c8639081ac9047 0xac2427c34707bd))))) (q (q (q (q (w 0xbd405f48fb8422 0xb24208878e817f 0xd2e1a5850e8f1f 0x5260f180050291) (w 0x221a16fc2df0715 0x6410582050946 0x1dc2a24887800a 0x1041058207110e)) (q (w 0x227431548fd8366 0x244e04186229223 0x12140a081f50bf2 0x127c14588fd0a42) (w 0x3d41588251045a 0x143447c821b056e 0x18c4146802b0e3a 0xac447e85210916))) (q (q (w 0xa2c38e850d0436 0x23e424f828d045a 0x245e2e985de922b 0x161c48cc7250f0d) (w 0x247624f85209237 0x226248fc22d0515 0x5040fb88d904ee 0x1d8448f88fd123a)) (q (w 0x1c74286821b0f62 0x127c146822d122a 0xbd438648fd91f2 0xf24225862109b6) (w 0x1214245847b0c62 0x282386c28d045a 0x11f4055891586fe 0x175c19a870d0fca)))) (q (q (q (w 0x78c2a2803f0086 0x7ac316862b0c3a 0x82c103888700ee 0x8b422f82bf0356) (w 0x13f4282849f051a 0x15412888f90436 0x11f2386c22d0516 0x5dc0f18003122a)) (q (w 0x6b403b81eb0312 0x1f9448e80ab040e 0x86c15b87b1093e 0x239c22c802c82ef) (w 0x124245848d01c6 0xb0423d81890076 0xadc10381ad10aa 0x7dc24f821b0ec2))) (q (q (w 0x1882016c09b0f62 0x236422587e3017e 0x22642fc85690c62 0xb40a0820303ea) (w 0x141404d809d0a8a 0x18ac316849f0ec2 0x5dc0fb828d0c3a 0x1c34145845f057e)) (q (w 0x13f427b821b056e 0x23e43d8822d11fa 0x23dc0558904805b 0x106c20e83711076) (w 0x127c09f82030832 0x8b414588f90436 0x22c1bc85730de6 0x2fe015828d0c3e))))))))) (q (q (q (q (q (q (q (q (w 0x1dc160888504f1 0x15bc39280bf040e 0xb430f82d506f2 0xac0458177090a) (w 0x127c3b084fd0502 0xafc316870d04a2 0x187422f862b0c52 0xadc146822d0516)) (q (w 0x23e43d884f70436 0x244c318402d91fa 0x12140fa85f70bf2 0x82c104891d0282) (w 0x94407a828b005a 0x86c3d882b70ec2 0x127c015828d045a 0xb647e84f711f2))) (q (q (w 0x2fe24f891d0415 0x1ed2016c02d0e39 0xcc44804177808a 0x9e6198862283c7) (w 0x102a140c0190141 0xf3c38942bd857a 0x102e14686f08583 0x10662f183350d6d)) (q (w 0x102e146840b0c45 0x148223dc50d0e39 0x17de105820903de 0x7240e388990422) (w 0x247c38e828d005a 0x1cea23dc47b11f2 0x3d42fc863103ea 0xfcc1fc83cf079a)))) (q (q (q (w 0x71c44c82110056 0xa34016891f0392 0x18a235bc71d11f2 0x128c23d46f185aa) (w 0xde443e808b0c5e 0x1adc2c2871b0de2 0x102c47c802b051a 0x23e424f847a8e1b)) (q (w 0x254063854488f7 0x7d404280e90126 0x45c1e585f90bd6 0x1f042b680f50222) (w 0x22642eb88f90056 0x247c38e81c9038e 0x1bc4045828d005a 0x102c386862108f6))) (q (q (w 0xc0c2204085851a 0x81c315819d0346 0x7bc418844b0eee 0x12d441d8631091e) (w 0x11a420e850d05ee 0x162c31985170892 0x15142f586fd022e 0xac04e809b0132)) (q (w 0x175c313840b036e 0x7240e388990422 0x1c74146802d123e 0x12d2074c8f9094a) (w 0x21320fac41d0a1a 0x2c41cc83ef018e 0x4442f586210bf2 0x1bf435b837101ea))))) (q (q (q (q (w 0x164c387841707f2 0x7d423485a90b62 0x51c0ce87770a8a 0x7bc0e881ed027e) (w 0xe74105862903a6 0x189c20581b70056 0x71c44c82110bae 0xa34016891f0392)) (q (w 0x3a447c84a50e3a 0x188c14680850c3e 0x1172015c28d0c3a 0x201a016c43f062e) (w 0x724308800b001a 0x1e343594085838e 0x14e18e80528163 0xeba074c44b0c65))) (q (q (w 0xbd421841d185ea 0xa34015862c83eb 0x133c0b788948057 0x18742c685d68607) (w 0xbd4416431d80aa 0x22ec125440b81e6 0x11060048075048e 0x92a23dc2930a89)) (q (w 0x97c09c875f0a9e 0x11ee23d875a8a9f 0x9222b6c0990739 0x8bc26d458d8996) (w 0x922117c44b07fe 0x6c427e81ad03f6 0x2c006812c8d6f 0x152a386c40d000e)))) (q (q (q (w 0x71c2c84713839e 0x1cee1b484988e3b 0x1d7c3adc19d0561 0x14fc12e480784be) (w 0xa442ff453f825e 0x134440b45ff8bf2 0xd0c1e681ef0c42 0x12740e483f7096e)) (q (w 0x16c430f82b10e1e 0xe3c3cb83910e16 0x175c19c863308ce 0x3d414b87310bd6) (w 0xa0c303811d0cee 0x19c240bc8930d02 0x16cc291806700b2 0xa442ed833908ce))) (q (q (w 0x6142ff8607102e 0x5e40c0844f04b6 0x19dc449868101ea 0x7940f0418184a2) (w 0x92c03f835304ba 0xfbc06488f10a82 0x19cc33a854309a2 0xe4c1e583cd07aa)) (q (w 0x1bf41fb8391072a 0x94434080f50056 0x1fe19c86790cde 0x11c417084890579) (w 0x1a0c19f83db0b72 0x7043c583c9078a 0x10bc3c6846305de 0x5bc0e6867f0896)))))) (q (q (q (q (q (w 0x324126824b02c2 0x18dc34080f507de 0x61619c867b0cf2 0x13640e081e70a7d) (w 0x706015844b0f1a 0x169c32f87190e7d 0x206c03d824d1186 0x70433f816f08be)) (q (w 0x1cc40c28675079a 0x19e431b825101ea 0x16143b687650672 0x161c392858b0a2e) (w 0x176c08e85ef00fe 0x6042ff86810c0e 0x224c14182970cee 0x19d41e681c083cb))) (q (q (w 0x18dc26784d10cfe 0x19f20f3c3390cf2 0x7943398391011a 0x1c6c28b872503ce) (w 0x1fc2c2858b0b0e 0xa5c30a85db0bde 0x181c08e81810cee 0x224c34082830bfe)) (q (w 0x188417783ac80ff 0x6dc05b80c9118e 0x5bc22f8303049a 0x1c940e0862b099e) (w 0x162c2c385770a2e 0xa5c39883f70b0a 0x183c0c0825101ea 0xa442eb83390c4a)))) (q (q (q (w 0x1a042ff860700fe 0x60614186771126 0x1cc04382c70611 0xf601e80eb03da) (w 0x13e4039c70b0561 0x205c0db803d078a 0x92c0b6816f02ca 0x188426880c9049a)) (q (w 0x6041e583cd09ae 0x474303807f0522 0x1a0439882830bfe 0x19d201ec2511126) (w 0x192203fc6210522 0x175c317861d066a 0x7061eb86068303 0x72415841e5807a))) (q (q (w 0x33a0f6c22703cf 0x97603d824d008e 0xaf633882910c39 0x176a170c36f02b5) (w 0x19dc13c83350522 0x18a41b887fe8613 0x59441f43938c3e 0xe5639888930686)) (q (w 0x1124225873f0cfd 0x119c0db872887ab 0x193c17783d507b7 0x47c2ed88a300b2) (w 0xf406882510e62 0x145c2c287450662 0x1a0407a88df0b16 0xa0c33b81e51126))))) (q (q (q (q (w 0x22521eac2910c0e 0x113e267816f08be 0x1c1423781d50c5d 0x10fc18181cd07fa) (w 0x5bc22f824900f6 0x112c26a862b099e 0x1db412887310892 0x1a0407a88df0b0a)) (q (w 0xa0c33b81e51126 0xf6c1ea86270c0e 0x162c28b811f1146 0x1a0407a833111be) (w 0x94414186771126 0x181c0f2803d01a2 0x79619c8866807b 0xf5631582910cfd))) (q (q (w 0x17a01ec03d0579 0x6c40d787030286 0x98412f82a30686 0x133c0b782830d02) (w 0x50e398889308be 0x225438281d50eed 0x10340a1824900f6 0x133c0b7845f087e)) (q (w 0x1cc4224844b07aa 0x50e14186771126 0x7541edc7770059 0x134c0e381c90686) (w 0x924398845f0506 0xc9a1fec893099e 0x1c2446f44d58612 0x17fc30383d709be)))) (q (q (q (w 0x1a0407a889504c6 0x133c0a1803d0cee 0x224c141873108be 0xa8c1fe44d7857a) (w 0x224c340828309ae 0x58c29d855287fb 0x3541d5817d06c2 0xdc15d802b01ae)) (q (w 0xe3c32985c281ab 0xa442ed85ef0c66 0x3d408e88170c0e 0x6dc0a1803d0cee) (w 0xab439881c70552 0xa0c44986810546 0x4c0bd812282fb 0x1354192842f08ce))) (q (q (w 0x2ec3a287650a2e 0x22742e385cd017a 0x1cbc01583d10f0e 0xc240a1803d0cee) (w 0xff41ea82bd05ea 0x1e1c131853c817b 0x2f42ff8607079a 0x224c27984d100fe)) (q (w 0x50c01e82830cee 0x2f615e83fd07aa 0x2dc06488a500fd 0x224c131824d0c0e) (w 0xf5401e82830cee 0x181a0bdc2bd07fa 0x1e1c2e7870f11be 0x19dc449868101ea))))))) (q (q (q (q (q (q (w 0xaf41fe83d5007a 0x12841a9847c8577 0x12841a980208613 0x17fc0e082ba8043) (w 0xaee30d80bd02f6 0x181c1eb891b11bd 0x19bc05e817b0bfe 0xf5415e82bb0522)) (q (w 0x224c34080f507fa 0xaf205ec03d0cee 0x1e1c2e7870f11be 0xf433b868101ea) (w 0x224c05e816f07aa 0xfbc339417b8e62 0xfe41778391078a 0x173c3b2870f085e))) (q (q (w 0x7a41a142bb8b8e 0x194c286815d096e 0x190a0f4c283071e 0xbbc33983c7011a) (w 0x1db428b842f030a 0x162c0de871b0eca 0x7a41fc86330b0a 0xce415d84db090a)) (q (w 0x3242ed85ef0496 0x1fc131811d09a2 0xf2c1eb83cd0bfe 0x19dc34080f502f6) (w 0x5840a1803d0506 0x2f40b783d502ca 0x181c30a87311126 0x1a04037860682f7)))) (q (q (q (w 0xa4414186771126 0xce41fb406f82f6 0x1a0407a85d70c0e 0x5ec14888930cee) (w 0x5f43cb8072830b 0x594141829704c6 0xa444498731017a 0x7040c2407382f6)) (q (w 0x187a039c0730bfe 0xf1419f83ef011e 0x17fc26880c9078e 0x181c1e683d700fe) (w 0x10bc3c382ef0796 0x161c38d87650e4a 0xf433b80730b0a 0x5bc1ea81610286))) (q (q (w 0xa443988893017a 0xf5c48c407382f6 0x1bc30385ff0b0e 0xa4403985eb023a) (w 0x2f40b783d502f6 0x1cc43408677007a 0xa5201ec8930506 0x119c0a781b9025e)) (q (w 0x175c015833908c6 0x1e1c12b825904b6 0x162c2c385170e4a 0x1894307803d03f2) (w 0x218c2eb406f8896 0x1ddc21f406f80de 0x133c286875911aa 0x1ce27b802b0c2e))))) (q (q (q (q (w 0x1fe0ec84cf07b5 0x1fa047c1470ff5 0x23c2a2817300e6 0x127c3b184d309ee) (w 0xac30b81d91146 0x134c46c4073807a 0x127c451807f8c4e 0xac30b81d9039e)) (q (w 0x17ac3158073007a 0xb542ba837a80e7 0xd1c23886290b7a 0x1e141b788110c42) (w 0x185c25b84850932 0x187c317861d0056 0x162c28b88c6817b 0x6d41fb81b70086))) (q (q (w 0x18643ac8113035e 0x5cc05e84f70a1a 0x22c04a80990a8a 0x7640e780730416) (w 0x1d8c1c784d3039a 0x185c451803d093e 0x18ac30e83310056 0x1ce31185eb00de)) (q (w 0x504161811b1081 0x1b343ac845d04fe 0x134c27b850d0886 0x236208dc4cf007a) (w 0x5540fb845f0b7e 0x46c3f684b70a0e 0x93c066804707e2 0x2542a281730492)))) (q (q (q (w 0x1cc10482070ada 0x134c1c7849f0ec6 0x3444518627007a 0x17ac037862b099e) (w 0x1ce01586170c46 0x175a097c14d0bad 0x128c24041118222 0xcfc1a3862f0287)) (q (w 0x42928090829b 0xea401a80bb002a 0x1c6c1ef858906ea 0x61fa85850aee) (w 0x94406781730491 0x128c04187631042 0xd1c0a6862f090a 0x7e41d38001067e))) (q (q (w 0x133c068860f0c36 0x15b430f802b0c2e 0x1c9401e85eb1146 0x81200ac3f50b0e) (w 0x11ec04a81cb028a 0x5ac02280cb0562 0x924125861902de 0x228c01e825104ae)) (q (w 0xd60158617099e 0xd7c240834b0c5d 0x1894307861b067e 0xb5c0178589090a) (w 0x18741bc854505a2 0x1d8c104808b012a 0x4bc019844d093e 0x1c6c00a8621006a)))))) (q (q (q (q (q (w 0x133c08883f50b0a 0xac30b806f0c56 0x17ac451856d0c3e 0x44c3cb4035807a) (w 0x33431080150123 0x2542a28173049e 0xd427a87630412 0x18ac26788a3007a)) (q (w 0xac30b85eb00de 0xd6182858e802b 0xe1c3bb83170731 0xd1c30f80bb8132) (w 0x189c19f80350c42 0x44e0b9862f099e 0x186c0fc80910001 0xefa000c03d0c1e))) (q (q (w 0x430f80bb0eee 0x44c0b984cf0c4e 0x13e427a84f709a6 0x1bc315801503b2) (w 0xf401586170bd6 0x23cc40684428003 0x334182880f049a 0x134c0b980010c42)) (q (w 0x185c037862b099e 0x627b84f90056 0x151404a808f0415 0x17ac45184f50002) (w 0x185c01e801503ae 0x236410540018056 0x1fa047c49f012a 0xac30b81cf03b2)))) (q (q (q (w 0xe8203fc03d093e 0xd405e85050cd2 0x188419f83051022 0x26430f83770b12) (w 0x5cc03f820b0116 0x1c6c24f808f0a8a 0x408883f50b0a 0x7640e781d70c5e)) (q (w 0x133c0398015039a 0xf4269806f0c56 0x188c313802b0c2e 0x1512000c5eb1146) (w 0xf200ac7630df6 0x4316406f893e 0xcc43a488de8003 0x15430f862d0de2))) (q (q (w 0x82c0da80990c3a 0x93413587130282 0x189c27984f7049e 0x185c0b680c51146) (w 0xd0425b40738056 0x187446f85870e4a 0xf424f838f1146 0xf424f80730c5a)) (q (w 0x5b418e81b080ff 0x6d2047c02b0c2e 0x18ac310831d11b2 0x13f426584d1039e) (w 0x94412682471036 0x189c269807300fe 0xf424f80c51146 0x1ce015861702da))))) (q (q (q (q (w 0x1fe3c3859d0f19 0x1cc07a80b50775 0x17e42f58623007a 0x47405a40738002) (w 0x17ac01e80730eb2 0x185a039c0010bf2 0x14da048c02b0452 0x133c3eb845f0eee)) (q (w 0xce40e183fb0c56 0xf426985d70776 0x1d640b686190c46 0x2d6316802b0c2e) (w 0x93c126826b0e25 0x99c0e782468177 0x185c06280b4817b 0x17ac03980910056))) (q (q (w 0x52039c0010bf2 0xac30b803d093e 0x1ce03985eb1146 0x17e403982290eb1) (w 0xac30b85eb0002 0x18840e287cc80e7 0x133c12680b70192 0x1e34233862b0892)) (q (w 0x16142c585770a2e 0x6e419c811707ee 0x1d64131862d0c26 0x2462eb802b0c2e) (w 0x185c01e80b583b2 0x215c26e41138056 0x53612882a500de 0x11a420e851b0e3e)))) (q (q (q (w 0x162c2c385170e4a 0x47c43181b90672 0x188c08985f90bae 0x18b430980730146) (w 0x1d6401e821b0eb2 0x24626580908227 0xac30b82630492 0x1344067414f8eb2)) (q (w 0x81a0bdc2470492 0x1bc0038217028a 0xf40bd825f04c2 0x1514313802b0c2e) (w 0x1cc3118113029e 0x24412641138eb2 0xac30b8263018a 0x11c29940918eb2))) (q (q (w 0x18ac22484cf049a 0x162c28b878d08ce 0x7642eb88630672 0x18b40158617007a) (w 0x47c435417b836e 0xf40bd87b30146 0x17e43ac802b0c2e 0x1cc31181130122)) (q (w 0x161c392814c82f7 0x22640ac85d710c6 0x5ec12f8261053e 0xac30b80910bf2) (w 0x1d6431680730c46 0x47c46440918226 0x97c44c80730146 0x1d64015861704c2)))))))) (q (q (q (q (q (q (q (w 0x16320a6c0910227 0x5343d8417b83b2 0x2460488759007a 0xf404880b5029d) (w 0x1cc311802b0c2e 0x2d606082468123 0x86c104414d84c6 0x91c27d8075029f)) (q (w 0x185c01e81d700f6 0x1d3c2c4417d8056 0x1d430f824f0722 0x85c104808b0136) (w 0x97c130806f1132 0x5342fc810d02fa 0x185c01e809103ae 0x1d6403986230056))) (q (q (w 0x120428688d88123 0x187c1c88083090a 0x824103809b00f2 0x2264086821700de) (w 0x8ec12f82610bf2 0x189c269825104c6 0x185c01e81d70eb2 0x53c01e40838056)) (q (w 0x75c1258075093e 0x5360158617007a 0x133c0ba818711e9 0x24041814d09e6) (w 0x188c0158617007a 0x20e048875900e6 0x824103801f0fb1 0x13ec01e821b0f62)))) (q (q (q (w 0x185c04882410476 0x175a0a6c7590056 0x98c0894117822e 0x1cdc44c81510562) (w 0x185c01e82070a9e 0x5343fd87590056 0x22f41c7883a8227 0x61c38985d702b2)) (q (w 0x185c01e82330562 0x18ac22586270056 0x127c089414d8c5a 0x1d64309803d029a) (w 0x1cc04887fb022e 0x7c10441138c46 0x8220a6c1d91056 0x53e00f81450e26))) (q (q (w 0xce431489010c39 0x27430f83910bae 0x15140a7820b0116 0xf4089817302d6) (w 0x1bc313802b0c2e 0x1cc0488083022e 0x1d6410d86230c5a 0x85444c406f807a)) (q (w 0x59410f803d0107 0x1bc0158617007a 0x44e10f803c8123 0x21140e1838f07f5) (w 0x187419888df0bae 0x22a4225889709ee 0x185c01e821b0c32 0x1ea43c6417d8056))))) (q (q (q (q (w 0x6dc2eb833907ee 0x173c3878742830b 0x22640c2817d11ba 0x5f601586171152) (w 0x6bc04781470a89 0x13f42688621030a 0x18ac048811302fa 0x188c0158617007a)) (q (w 0x15ac3bb408f80de 0x1cfc048c43f05de 0x22ac44c811391aa 0x133c0b7845f1152) (w 0xac30b803d011e 0x133c089408f80de 0x117c015861702de 0xe0c08d85068227))) (q (q (w 0x1ddc023848106fe 0x51c05082670a8a 0x81c1048249049e 0x189c44c87130f8e) (w 0x44c01680730146 0x185c267816f007a 0x134c037845f0056 0x504415877680e7)) (q (w 0x117c089802d00e6 0xf426984cf02de 0x23c037802b0c2e 0x23e28681ec80e7) (w 0xbd42a2858f0c41 0x2741bf838105de 0x164c3b283930856 0x28e214802b0c2e)))) (q (q (q (w 0x119419781bb0aa5 0x81a08dc82708c6 0x189c44c8713042a 0x188402a889a82fb) (w 0x1344122862b0c62 0x13cc27e84cf098a 0x616124824709fe 0x18842d982530edd)) (q (w 0x6e619a889b0f1a 0xe2431084070c3d 0x19b424284ab0766 0x142427884ed0a0e) (w 0x17ac08a81b90c62 0x74105820f1146 0x10fc02f862b0032 0x18bc30c8243007e))) (q (q (w 0x18742eb833502f6 0x226c31041bb80aa 0x1314268862b0c62 0x1540dd824d099e) (w 0x18742eb8185036a 0x131427641bd82ca 0x71617584268383 0xbac3fe41e9896e)) (q (w 0xac424f84b703db 0x1d64130821b0a1a 0xe4a0fcc02b0c2e 0x117c2c984b710de) (w 0x6f42d4850509ee 0x175c3bb83b1030a 0x6dc0c7819102f6 0x185c24f861d02ca)))))) (q (q (q (q (q (w 0x6163f286290056 0x16642b282790651 0xb6c30f839305aa 0x154314841d03fa) (w 0x1d401f8544848b 0x966106824f0032 0xafc25b87d1048a 0x141427e84f708be)) (q (w 0xba40c281af035a 0x59430e842705d6 0xac30b841d03f2 0x61624f81350c5a) (w 0x7e601582590c2d 0x18c43df825311d9 0xa74237848509da 0x16a42a387650eda))) (q (q (w 0xfdc31142458b66 0x121423785bd0e1e 0x18c427884ed0796 0x17ac08a82450f1a) (w 0x73430c820f1146 0x91619a862f07fe 0x16f438783f30c45 0x1214144846f071e)) (q (w 0x107427884ed0796 0x18b43c684690c62 0x12d2129c62b07fe 0x1db42378485030a) (w 0xcd412282530b52 0x18a430e81cd07fe 0x117c124824d0c56 0x6dc27e850109ee)))) (q (q (q (w 0x18bc2eb862d0322 0x5940e3828302f6 0x9660158617031e 0x151424f81470379) (w 0x1344035824d019a 0xbd417c86210246 0xdc402b87bf085a 0x6440db81790c36)) (q (w 0x18641428759066a 0x61c141817b027a 0x1d140158617031e 0x18b4318844b0eca) (w 0x12140e040578c56 0x9240e6850908de 0x18bc1b88057098a 0xa0c3ac816502f6))) (q (q (w 0x6443b6802b0c2e 0x15c267843e80af 0x1d640b2817b0eee 0x64401586170506) (w 0x15c0d1825880af 0x217c30f40578eb2 0xfc194854505aa 0x1adc290406b80aa)) (q (w 0x121419f806b035a 0xdc40e6846f08e6 0x117c124824d00f6 0x141427e850109ee) (w 0xac30b817b0c5e 0x18ac476832680d7 0x225c181805509a2 0x1db402b806b0362))))) (q (q (q (q (w 0xcd409a81390e8a 0x185c3ac81650506 0x91412940578056 0x6ac0fc824d039a) (w 0x127c23384490352 0x222431784f709fa 0x117c315878d0c62 0x70c3ac82bf0506)) (q (w 0xac30b83350c32 0x1dc467854480d7 0x20a0d4c20b040e 0x87c0be42458282) (w 0xa0c129c02b0c2e 0x1d64015861702ca 0x185c0b28283048a 0x7ca122c7590056))) (q (q (w 0x7ce27a84fb0272 0xc0c0f988e9112d 0xf415482a10c62 0x185c14187310d02) (w 0x140427a84fb0056 0x85c455875883e7 0x7ce24f81f284b7 0x94a13cc3f50c45)) (q (w 0xac30b8165034e 0x94e10d875903e6 0x1e3414c83f90c45 0x14541c78553065a) (w 0x107420f84210966 0x1d9438785a90236 0x121c244842d0b4a 0x12143e8862f06e2)))) (q (q (q (w 0x1864312860f0c36 0xac30b862b0896 0x944124411b83e6 0x171c23784db039a) (w 0x10b42d087650ed2 0x70c2eb429587fe 0x17440858547053a 0x94413584db0bf2)) (q (w 0x46c14a862f02f6 0x17ac107802b0c2e 0x13dc27e86191146 0x112c30e8629057e) (w 0x1d64316845f0c56 0x7e40d6411b82f2 0x334400862083f3 0x15dc0fc81470a8a))) (q (q (w 0x1f426d85f90b8e 0x9ac0c780b7067e 0x5ec3d187b904a2 0x13f4015861703b2) (w 0x117c315844b057e 0x2dc06942978c5a 0x1444018824f0102 0x70c01b82f1039a)) (q (w 0xa74215846f037e 0x151c29387650eda 0x17e42e885c70216 0x183c128826b09b6) (w 0x83c01586170c4a 0x112c14288a30bd6 0x1ac2eb403182f2 0x9640d685bb0a2e))))))) (q (q (q (q (w 0x9240e681fb08de 0xa5c31783710062 0x18640f9802b0c2e 0x117c315862d09fa) (w 0x46c3ac861d0c52 0x4540e181b88063 0x9640d680550bae 0x185c124824d03f6)) (q (w 0x228c2f5820f0056 0x18ac31684fd0c32 0x2063ac861d08be 0x12cc1c780330c45) (w 0x112c0f981fb030a 0x228c2f5810b0c5a 0xf4444e40d38c32 0x33406585448237))) (q (q (w 0x2dc0a3811b0c42 0x17e4069824f03f2 0x204128826b031e 0x22a444c8031090a) (w 0x18b4315861d04a6 0x185c27e84f708be 0x86c3ac81f30056 0x151406586208063)) (q (w 0x185c05b803f0236 0x156c46e40818056 0xdc431083d105ea 0x20412784cb09a2) (w 0x185c13585f904a2 0x59430e84290056 0x20601586170eb2 0x64c26780910d99)))) (q (w 0x246015861702ca 0x24431580810c59 0x6bc00d81fb0c52 0x22640b2818f0f06) (w 0x1d64015861703e2 0x40c0310436 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,563000532969693208),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(8,1153060056025382958),(10,609123023399700153238746644510),(16,8966117539351138852999),(18,549710364511257038762930192519),(20,279798327856874156190974746638),(21,59),(22,76171551079744411880751274),(24,8818376933780818468894),(25,37782916796574629366071325),(26,8670969634171383144587),(30,1491069),(32,1071953480082833547),(39,1139540462862344379),(40,15638003879),(41,121507578871949),(43,8377110592109122075416238804418577),(45,279805581965369832402776670225),(48,1425551),(49,133605830910133),(50,97318457409703),(53,61149335777427202778192129767403405329),(55,95665900978206),(56,121508115734677),(57,609137529107321736319574736926),(61,1126003273486385299),(63,37783101309053563100954672),(64,6973702526409863307294),(65,833266547921584158),(66,71939498851661743459262606),(68,529896368500471543287483908110),(71,106115489980585),(75,609135416291447883923727786119),(79,116009685147786),(81,4605433312886774587685091319704668706689376286),(87,633901471517638505319932600536),(88,911200038324734293855363924016),(90,6936818042713054355603),(93,619038935314314707081465405594),(94,6899906541816393212058),(95,1153055657374965910),(97,707150362641645626),(106,258933880825669236251485454218540471619247552109715482),(109,80273610948686),(116,309519165923789311318398599185),(130,532513),(136,53328528785437),(137,1058446529491476510),(139,53328528785433),(141,309519165923762284773637333018),(145,163425616307353245215308726278),(146,111225787599529900205940815),(147,91819019944070),(148,94018043199622),(149,98416089710726),(150,124804368777350),(151,37783211944479808718880797),(152,92918531571846),(153,95117554827398),(158,16242262243),(161,9224471048768611344562),(164,73146875086226835918618791),(165,100066833784966),(166,9076892561791237152903),(167,609135415000036175628993880199),(173,633901471517638503120103964872),(174,1153056760913395881),(177,10994520702001000833034),(179,8781442908839042203787),(186,1053937981860438154),(187,8781442908837834277003),(189,1094478076094898346),(190,74355837812836562701172766),(192,340322580895608821566834525808747683758094),(193,9224218816400803971211),(194,9003060547300363649054),(212,4990062077574350768635548357705758),(221,101210483323803269227679036380206697119891464954681633905100324894),(222,1508153726515222627336964553299644827808151975780807999518),(224,9445872510601272983739),(226,15638143144),(232,12765628834200420999194),(239,1139544312159944886),(240,1089971177462849682),(241,279805582297415733729370046486),(242,34156139337732940059901969),(243,9445602263833815408809),(244,9445840985403680030888),(246,15638143153),(249,16577404958),(250,13355924648408021327914),(270,1107986124989735047),(276,106115422724249),(277,7084382990303103352984),(279,2535588437306359771240771785031718),(280,1053925882802675799),(290,1107991073865949214),(298,37782916796570231252451357),(300,8818340900586088874014),(301,1071958428422062249),(302,75565907420664551783612572),(316,1585317652275134494),(320,963853893275631759),(321,1573046),(324,1153049062452691127),(325,1523886),(327,1135041812513890484),(330,41542168099811900459668097835736031274),(331,40878690087710504039503868972963364894),(348,247614002861602096447494873094),(350,1491022),(351,16040878255),(352,29319808829433623911571482),(361,9224430485583491883162),(365,9076847545038497456278),(367,74357129233564151720362118),(368,5192920854672605361081326394605768),(370,633901471517638505319194099892),(371,14564253830),(379,139103791669429),(381,2028463814962558657141726528421898),(382,9445705844426154582185),(388,9224471048769685381335),(392,9224480055969476919474),(396,42705242608510961402883398166146154526),(411,13577312604388663763017),(413,209),(414,1103504516803109003),(417,100067639132328),(420,1126033511599759541),(423,1153055659455488169),(424,9335147001365508333783),(433,12148154542),(440,1089999759597133854),(443,12618090910408166268950),(457,108207790133600954088022046),(458,9224462011330907766952),(462,968375087236792470),(463,1139531114798727325),(472,13577312602188029493265),(474,34155733468823776722681870),(477,1572897),(492,1139536064883155144),(494,76473524271214491197866171),(501,138553297944732),(502,12987016787981636993041),(512,9445827471305524863159),(513,1917155),(514,16577749175),(516,2842959),(517,2170443156859309796560849382588430),(519,1058452027854921882),(524,7584088145),(529,9445827459208346697895),(531,15638003880),(538,1153056760913395912),(544,56826413405907541311021203),(551,1058449279075877039),(556,138554371817644),(557,130307833036972),(558,138554371571884),(573,95667310641286),(588,1135041812513849524),(600,41709254706513398408321128561155694622),(606,9224480055968940105941),(628,105563586043937),(647,2028448957264014187361744988487686),(649,9334921798841600958624),(651,3481969),(652,3547423),(654,1139540461050355805),(655,5192923331761572614751434994712747),(656,1153056760913133735),(657,3547409),(659,3547421),(662,1058448728514674830),(663,77380587633871626240958643),(664,134706416558269),(665,9224462037722743783594),(666,9445858999252769554615),(673,14942313105852063088706),(674,80273610948638),(676,80273610948720),(677,1026919683100868776),(678,702641815480746012),(680,9224480055968940138709),(682,995415378108162204),(683,9224480055968940073138),(684,981904030141407383),(686,1711502556964683868),(689,3481935),(692,1139516820946280621),(694,968375087236792473),(696,3449175),(698,3514711),(699,3383643),(700,3416411),(703,3514715),(705,104576695564619044209549341),(711,8191340772507713495179),(712,9445602263284059603117),(713,3383655),(715,240188175867049786649616834577),(717,9335160517662149714107),(719,3416427),(721,3481963),(726,138553096110173),(727,9224466514930870689962),(730,1860050425496748082),(731,1616856045618741298),(736,77380587633871626241056955),(738,37783212016548399215509552),(740,8670987648018593210506),(741,810743601982406702),(745,29319698108434585984573454),(763,9445840952414975729814),(765,9224480055965718061139),(771,1491040),(776,8412584591307564245127),(793,34156139337730741036646417),(794,3579060207452397232153),(796,819735405792378934),(797,837749804301860922),(799,864771402066083904),(800,981870487116439579),(802,80273610948704),(803,1153027618216845361),(805,1135006073687965820),(807,12322934001327489499150),(808,619043470225137446817564606614),(814,1139516821147566234),(822,133055739748507),(827,1491056),(832,12550848672),(859,465521978879489530049099808910),(869,16576823382),(879,9076901567341157327014),(886,287236849531992826346637746214),(887,95668988403846),(889,3481959),(890,1661872248267030542),(891,1076478522535624838),(892,9076892561791237152918),(893,9076626847213594812551),(894,12987016787981636935697),(895,9076798002144061571272),(896,1094477525801844870),(897,9224435015571264102539),(898,68915892971992665942253714),(899,851266649557827642),(901,106115288629278),(902,124806650757288),(903,3514721),(904,75869024256231153060970662),(905,8412557571359201657000),(906,1134987379708313724),(907,633901469562031405536086589596),(910,9445602263284059594925),(912,579413066993516285054074077322),(913,2892119),(914,3416445),(915,34760233285634986286137366),(917,1153060609606852796),(918,9298023808193931911324),(920,1491118),(921,8228094636420488282251),(922,1153060609136984248),(923,77380476696670666726195373),(924,1126003273486450827),(925,1135041812513841332),(926,8781708627814328426662),(927,1062978718233223343),(928,139104530219186),(930,3383631),(931,2892111),(933,27808651554922487624187926),(934,2744607),(935,1130506316646342686),(936,284758551601751309140934049814),(937,31435871735624143372337174),(938,12483674158),(939,9261130318940826394688),(940,1573038),(941,77378373745326615828979879),(942,1130538209128112274),(943,9224241334399477915818),(944,140753999012024),(945,9076640358562769608851),(946,3383659),(947,968374537145409671),(948,3449203),(949,986391133537132696),(950,3383667),(952,1126002723596443802),(953,3416435),(954,34760417784597621097512998),(955,1982691),(956,9224444022773874122891),(957,9224444022773874024587),(958,13577312602189237452817),(959,75564763632450092297044119),(960,4990071992580751785762063203352722),(961,1071960626908471438),(962,1103514963975757970),(963,14020088508102268911676),(964,633900866685694715346434359360),(965,1094495120404332698),(966,13577366650333239574576),(967,9224444022774076031194),(968,1153056759033536617),(969,75566497802060897743159500),(970,98416425255046),(972,9445840985403344748744),(973,9445840970007228850345),(974,74355690216367074332295302),(975,1094477526070509718),(976,9224466514380846350490),(978,9224241334398806737050),(979,8818412964777196601498),(981,9076798001593969721478),(982,8966117539351138853014),(983,309519165923762277076787503121),(984,106115490046128),(985,1157528470878044299),(986,8781442908838840983698),(987,75566497802060347382907018),(988,1094498968359362743),(989,9076626847213997441171),(990,34155733486843123370377230),(991,13356005721448725102666),(992,29319698144468883111936022),(993,9445602263833815261337),(994,104576031414278396255133725),(995,1126034609567867050),(996,9445602261634121007264),(997,9445872510601743139036),(999,29319845736440270149648410),(1001,783688464079659054),(1002,13577312604388730871887),(1004,97318457368710),(1005,1107986675685277831),(1006,139104530301148),(1007,9445602263284059447449),(1008,1126035162746568897),(1009,1094498968963571890),(1010,134154915684535),(1011,74357866968201516813566098),(1012,2268284985536906314798103606012702154509054272315121786930),(1013,16980091054),(1014,1153056760107827289),(1015,9076626847213796311208),(1016,9076622340315030012054),(1017,9076748444953826705555),(1018,9224480055968939827381),(1019,37783212016548400826384464),(1020,1855536378965262368),(1022,15638003889),(1025,12765709898993713274909),(1026,3039579),(1027,5192915886892041026120319841460391),(1028,1139536064882999453),(1029,7018322856466159324157264563617863),(1033,77380218572858023919042714),(1034,139104731463893),(1036,9224218816400468451467),(1037,1058449279075721355),(1038,619043167846122103570580537546),(1039,103367400792108542938767439),(1041,837768498281513018),(1042,139102986395829),(1044,619040749994482874311559561354),(1045,1094477526137757862),(1047,1071984816164249742),(1048,125358889951436),(1049,9445872511700717781167),(1050,633901471517638496522765533364),(1051,9335119983616638746824),(1052,1108013066179059865),(1053,127557845917879),(1054,1139516821147680944),(1055,75566792796825545340256426),(1057,9076640358011872919699),(1058,7160324489746061237105747903086672),(1059,9445840985402539172021),(1060,9224214310602556022938),(1061,9076798001593969664135),(1063,284755528844466903997535723546),(1064,9445840982105279676603),(1065,1153055109766635701),(1066,74357866968202067710476454),(1068,1932097572362125344),(1069,9076847545038564679890),(1070,9224466514930870706330),(1072,77380587633871627247648941),(1073,12987016787981905403921),(1074,986391685037899930),(1076,7464560633801869617419095854948460),(1077,1153027620096893088),(1078,8966117537701804040339),(1080,1878135743177392220),(1081,1094477525197996179),(1082,1089990971155439762),(1083,3039575),(1084,41543283761114278759935602358188392587),(1085,1589832797848731696),(1087,75566829690313690879967366),(1088,9445872511699442401461),(1089,77380587633871624093442221),(1092,1139544311555645623),(1093,27808651518889292021841934),(1094,71939498793112749145948328),(1095,8818534579561804955823),(1096,102266795638815),(1097,1523894),(1098,75566645222872955261149354),(1099,5071191717198030861913505083490334),(1100,98967590600734),(1101,309519165923762284772831928334),(1103,864790096045736000),(1104,58035339234529919429312576),(1105,1515673),(1107,963875878675734592),(1108,1126002723596443818),(1109,1071958427885191337),(1110,626473226671194738295756398762),(1111,633901773896676371515338883244),(1112,77380587633871627180540076),(1113,32342344752912628822712334),(1114,75566645218362758362513550),(1115,833262149740863630),(1116,6510223377),(1119,12322906976431257542726),(1120,139104530301116),(1122,75566645434563579969233071),(1123,61149315519776098861420077071406071838),(1124,106114684625056),(1125,1053911039865626654),(1126,15385147569556775780426),(1127,1071953480082710663),(1128,67404403669590202182320266),(1129,1071986469458493610),(1131,130307833036971),(1132,633901471517638503117956219047),(1133,1067475718978773158),(1135,12987016787981905813536),(1136,589330187723269991831885406374),(1137,16443531443),(1138,139104060137653),(1139,9445732883068161171640),(1140,9445872482560438042793),(1141,1153049062452682921),(1143,58829979607070),(1146,9445602263283992494253),(1147,1126033512673722546),(1149,9445602263833748349104),(1151,9445602261084432310432),(1152,255044967790932805512935505942),(1153,7932924193449306013726),(1155,1914087023150120998),(1156,1670892643272114214),(1157,75564800543955386132258950),(1158,76171551007673069249708125),(1159,119861331779735),(1160,4746393366419861239166219151720474),(1163,475398294783694460149395881998),(1166,1153055657374965927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872411,get4 s1872411 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872411 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e406080c50a89 0x7ec12385d70f5e 0x20430c820f028e 0x18ac10d875902ca) (w 0x185c2688621099e 0x6dc0de40918056 0x7cc3168091035e 0x5ec267813d0062)) (q (w 0x20410d875902ca 0x246314802b0c2e 0x10b418782e301a9 0x35c1d684170836) (w 0x149c2bb85930eca 0xf4426f85d10b8e 0x3042fc810b04ae 0x91c05b803f0a8a))) (q (q (w 0x6c409f814703f6 0x2442248191035e 0x17ac312862906e2 0xc430c82851146) (w 0x86c3ac816502f6 0x1884267862b0102 0x246015861709a2 0x6440fd81bd0c59)) (q (w 0x24444b8249036e 0x5940bd86290eee 0x7cc01586170272 0x204018821b0eb2) (w 0x91412440318106 0x18c4262821b03e6 0x20601586170062 0x6dc0c881bb0c59)))) (q (q (q (w 0x9340e78897036a 0x1d64313871302ca 0x2262041c02b0c2e 0x16a2048c1f104da) (w 0x1adc2eb806b00ae 0x1ddc04182590c5a 0x1c4c0b2861d0c52 0x7cc31381d903f6)) (q (w 0x244262821b0eb2 0xac30b80310c62 0xc431880910102 0x240a018c02b0c2e) (w 0x87c018406b8ece 0x20645781c08063 0xa0c39881650e15 0x20e01586170062))) (q (q (w 0x11f42a883b706ad 0x225c24582bf09de 0x1ec0f08227098a 0x20c454824d0492) (w 0xaa4155873103e6 0x131414186810542 0x185c018803d0c62 0x131404040838056)) (q (w 0xfc06c80ce8103 0x1ec0d684ef0612 0x5943d3848b057e 0x8943858395112e) (w 0xaa41558731044e 0x131414186810542 0x185c018803d0c62 0x33a048c0830056))))) (q (q (q (q (w 0xc240a580d90006 0x122c15f807b09de 0xe5444b81650f4e 0xaac39882250e16) (w 0xa0c34082a10552 0xc401e8631098a 0x54c041802b0c2e 0xee412e40318122)) (q (w 0xf2c0f286068107 0x175c47288250892 0x15a40db81c90686 0x19dc07a8631107a) (w 0xa0c3988681007a 0x246018802b0c2e 0x1424249836b096d 0xeb4191861c81a7))) (q (q (w 0x1c3c2bf841507ee 0x11bc2dd85bd0de6 0xa2420e862906e2 0x734048817b0c5e) (w 0xac30b80310222 0x35e47782c081ab 0x14cc31580d5071e 0xc6c08884ed090a)) (q (w 0xb342fc80830c42 0x1424313880907b2 0x5ec1e580b70492 0xac30b84c5049a) (w 0xc4048849f01a6 0x16141b885b481ab 0x44404183f50a66 0x5ec317824d01a2)))) (q (q (q (w 0x185c12481cd0122 0x1f3a068c3cb0056 0xacc1a386190232 0x17e41f080d90c42) (w 0x17ac24284e301a2 0xe6c1d184b50c3e 0x127c018838f05d6 0x2440bd862f0a12)) (q (w 0x185c262824d016e 0x4f606a83cb0056 0x6dc0a382590379 0x151415981970eb2) (w 0x185c06280d901ba 0x37604880310056 0xe442f580950165 0xecc2a283850c3e))) (q (q (w 0x17e41f480d1019a 0x138c316871301ba 0x109417482ed090a 0x1ddc09e8289096e) (w 0x1ec28486270c52 0x73c038817b0cda 0x185c262824d0492 0x24424f80d30056)) (q (w 0x188c06a82c30062 0x145c3ea861c80e3 0x2ce1b8846f0b76 0x73431784510c5a) (w 0x2ca068c41d0892 0x1094316871308a6 0x107431180d1059a 0x18bc01886270512)))))) (q (q (q (q (q (w 0x9240e6809102f6 0x11242778493090a 0x185c262807109e2 0x2ce31485090056) (w 0xef40c8844708b5 0x1d644478507112a 0x3460158617049a 0x1884068811f0565)) (q (w 0xe8c30f8785109e 0x1ec24f82c30736 0x2dc048817b0c5e 0x1c427884ef049a) (w 0x1424088838f098a 0xac30b85f90062 0xf3c1e982fa81a3 0xfe41fa80370662))) (q (q (w 0x1c3c19b842b085a 0x16ec2de85170b46 0x18b4315837108de 0x344166830b08a2) (w 0x189430d86270222 0x121412481cd0c5e 0x13c422484ef0926 0x18a428484c500e2)) (q (w 0x185c048817b0eee 0x2cc1c785f90056 0xb541bd40378c46 0x187c2ba83470c3a) (w 0x11bc045809d0b7a 0x11440a783710416 0xac30b862708ae 0x2ce31780910062)))) (q (q (q (w 0x6e00d80190415 0x16a447a80570bad 0x1c4c31187d50322 0xa2420e84250c5a) (w 0x151405982cd0892 0xe7c310824d018a 0x13c42428629006e 0x189c0bd8249039a)) (q (w 0x1c4277849300f6 0x14240158617098a 0x15e0188091093e 0xd1c40f887708e1) (w 0x15c1c788310c3e 0x1514059862f0c4e 0x188403d824d018a 0x12143148037073e))) (q (q (w 0x142403884f109de 0x5ec2628249039a 0x24424f802b0c2e 0xcec19040378c3a) (w 0x642a280430072 0x139427382cd035a 0x12dc40a842502b2 0x1dc28486270512)) (q (w 0x1fac0a082070416 0xdc134826d1132 0x24424f802b0c2e 0xfb431140398062) (w 0xec42d880578e1e 0x18742eb81c3021e 0x17e41328619083a 0x185c01b862d04de))))) (q (q (q (q (w 0x1c601c838f0056 0x43c23780570b79 0x1cfc02bc5d706e2 0x18bc01586170086) (w 0x14b402b40b3871e 0x99430c85450166 0x18bc316826f0bf2 0x73410580771056)) (q (w 0x22643f58141040e 0xac30b826904da 0x121401c838f0c52 0xc403884b509ca) (w 0xdc2848091093e 0x1c9c1e1862080af 0x187c3c2850506e2 0x6c04e81b50a5a))) (q (q (w 0xac30b882b0c5e 0x73410580770116 0x15c0188091040e 0xe3c03884b509ce) (w 0x81c11a86290072 0x9b43f588990282 0x1314284803704d2 0x127c018802b0c2e)) (q (w 0x41442c40378122 0x10c19888c70b62 0x187402081b5036e 0x188c2a2802b0c2e) (w 0x143431686190eb2 0x73c14784b509ee 0xac30b882b040e 0x18c4048849f0062)))) (q (q (q (w 0x219201cc38f006e 0x17e43108263018a 0x188c03783d7079a 0x15e3ac802b0c2e) (w 0x1c62a280370c62 0x2ce0ec81cf0931 0x346127803f0f05 0x2264265817b052e)) (q (w 0x1214318849f051e 0x24401b836d0166 0x35a06ac02b0c2e 0x2dc06285f90222) (w 0x1344123862b0c42 0x3543e381f7099e 0x127c25a836d0166 0x1c40a08545071e))) (q (q (w 0x24401b86230072 0x35601586170062 0x43403988cb0065 0x3142fc85ad0002) (w 0x1ecc1278251019a 0x24424f802b0c2e 0x13cc31180370c62 0x70c07440018c5a)) (q (w 0x44c2eb81050c56 0x18b430c80010e26 0x50431180d50a1a 0x189c2a2803900e2) (w 0x18c4048802b0c2e 0x6d2000c38f006e 0x14343ac8039828e 0x53c103407189ee))))))) (q (q (q (q (q (q (w 0xdb414780b30272 0x53400d8071096a 0xac30b86270002 0xdc048849f0062) (w 0x188c1eb806e8003 0x56415882630bf2 0x73c3ac81851132 0x12a4256891d040e)) (q (w 0x185c0488031093e 0x1ff40d640718056 0xc400d891d00e2 0xdc3188091093e) (w 0x425682eb0952 0x118c05185a880e3 0xdc42eb844b066a 0x5640d7845f0c56))) (q (q (w 0xbac20e8629084e 0x185c04880311056 0x18c430e862d0056 0x127c1058001006e) (w 0x18c402b80910062 0x15e0388545006e 0x15a038c0c50179 0x425484ad123a)) (q (w 0x105a000c0910062 0x76431783710b6e 0x9640da4057839a 0x6c0a381ad02fa) (w 0x127c018802b0c2e 0xa5c24c40738122 0x12143e382c51132 0x13dc14484b7084e)))) (q (q (q (w 0xc4015861709fa 0xdc3188091093e 0x2f606882488147 0x109a068c18f0081) (w 0x35e05980d5858a 0x35424c40dd817a 0xac30b80dd0996 0x28c0398545006e)) (q (w 0x35604881390002 0x1efc26c830d0a85 0x145c2d185c7066e 0x58c2dd876d0a72) (w 0x18a41b8829508de 0x764059862f06ba 0x13cc05e8623039a 0x189430d80d50976))) (q (q (w 0x66424f802b0c2e 0x28c0398545005e 0x18ac22581790002 0x18c404880310226) (w 0x18a206ac62d006e 0x107409f80bd00ae 0x12dc25c818509e6 0x127c015861701aa)) (q (w 0x405180730a8a 0x15e04880310226 0x175c2d481c30ef9 0x7641b884170b26) (w 0x4fc05e86230c52 0x6142798619083a 0x121425b87e50972 0xac30b811300ae))))) (q (q (q (q (w 0x18b4048849f0062 0x405180730a8a 0x110c488861c80af 0x11c1eb845d0c42) (w 0x94416180b7019a 0x1ecc213824f0c46 0xc425b84b909e6 0x18b401b8631093e)) (q (w 0x1c42fc86270e26 0xac30b80911132 0x187c376861c81ab 0xdc41ad862111ce) (w 0x133c268862f02b6 0x125c247833d09e6 0x18a406a84850f8e 0x15c44c817d027e))) (q (q (w 0x189c03985450146 0x127c018802b0c2e 0x15e00080370122 0x11742e281811195) (w 0xcd412682c704a2 0xfc27984850932 0x151425d84b90bae 0x640db81590c3a)) (q (w 0x18c40da81af00aa 0x20ac09a8001006e 0x734105802b0c2e 0x18b4018849f040e) (w 0x15c09b80910282 0x16ec379839280e7 0xdc41b4846f10b6 0x187420e84850932)))) (q (q (q (w 0x117c14484b70c52 0x734039850509ee 0x50441582070c5e 0xac30b8057026e) (w 0xdc048849f0062 0xf4403740578002 0xa52037c3c30c42 0x18ac225822f0336)) (q (w 0x17e40378505005a 0x8d4131853106d2 0x12643bb82510e22 0x20ac10387b10c5e) (w 0x4d40aa81590c52 0xc40158617026e 0x184c01b8631093e 0x10743f284850c5a))) (q (q (w 0x24402b87591076 0x35c103406f8002 0xdc3f28031093e 0x24441d802b0c2e) (w 0x1bc02b87590002 0x189c09c88d880e7 0x143401b849f0062 0x28e04880570eb2)) (q (w 0x2264389825f048d 0xac30b86270146 0x1bc02b87590122 0x17e41e884d88147) (w 0x15142d580c50e4a 0x8240db801f08ca 0x28c11e82430562 0x134431586210896)))))) (q (q (q (q (q (w 0x185c28388510802 0x18c424f80310056 0x1214316850d006e 0x1d6441d841d0fca) (w 0x1cc000809100ae 0x9840bd88d88147 0x28c27f875f1132 0xac30b862700e6)) (q (w 0x143401b849f0062 0x1bc02b87590122 0x226406b873680e7 0x1bc03984fd0ebe) (w 0x1d643f2850d1076 0xac30b800100ae 0x601b80910062 0x185c313825f11b1))) (q (q (w 0x24424f80310056 0x12dc25884b480af 0x185c268862109e6 0x24424f86290056) (w 0x1074483406f8062 0xa3c23682890b76 0xdc4037848503ee 0x133c31780570c52)) (q (w 0x21cc123874f09e6 0x26c03a861f049e 0x75c1038209027e 0x185c24f80370002) (w 0x604880310056 0x91c27d80750411 0x111a01bc1d70492 0x117c3bd407388be)))) (q (q (q (w 0x1d42a240a38a5a 0x8fc1038209003e 0xc40158617008a 0x188a06ac0010122) (w 0x121406bc38f025e 0x100c02b847f0846 0x7c27b854502e6 0x1fac31882510412)) (q (w 0x69c3ac82630bf2 0xac30b824b0312 0x81c00084fd01aa 0x37601880910a02) (w 0x5d421c87b900ad 0x1fac06e800900f2 0x92c0d381890eb2 0xac30b82070412))) (q (q (w 0x13f400080910062 0x37628080d509ee 0x1d64158818700c9 0x3a611984f7034e) (w 0x20c408f83e501d5 0x2ac001803b0142 0x16e02d861c8077 0x151404e861f0c52)) (q (w 0x2ac14780870076 0x12ec25a838f06da 0x72c30985d702b2 0xacc31681870e0a) (w 0x76406a84f70562 0x22c0eb8233039e 0x406e80e90416 0x244313802b0c2e))))) (q (q (q (q (w 0x188201dc5010062 0xcfc1a382ef0792 0x15d42cf837b0862 0x107420a85990b2a) (w 0xdc430f815f05aa 0x18a430e809d002e 0x67c48587130c56 0xec3ac816502de)) (q (w 0x18bc074820b0116 0x35406e81d90466 0x189c28284fd0a02 0x244018802b0c2e) (w 0x1c4a00bc00102c2 0x51c00d8207105e 0x1214484846c8077 0x18a4037874f06e2))) (q (q (w 0x92c035813f0c3e 0x15140eb82070412 0xc4313841d0076 0x5b40b280170122) (w 0xac30b875902de 0xee06a862f0002 0x1d44037c2d50c39 0x22c268861f0c42)) (q (w 0x824125806b027e 0x24401881d7040e 0x185c0b7862b02da 0x1ae06a80010056) (w 0x12ec1e5838f04f1 0x112c318850909e2 0x168c387842d0892 0x58401885bb0b7a)))) (q (q (q (w 0x13e43db40878002 0xcfc1a384b50c42 0x21c2378473090a 0x5bc315816d0062) (w 0x354000802b0c2e 0x187c2eb81150c5a 0x82c0e68241013a 0x1ac2a28147040e)) (q (w 0x17ac01d862906e2 0x18640488031002a 0x1d640b7862f02da 0x56000802b0c2e) (w 0x5201dc49f0121 0x81a00ac091093e 0xc40a3806b893e 0x5411987590122))) (q (q (w 0x21e01586170002 0x141c316890d0631 0x8e411d8251002e 0x5b404f80870a8a) (w 0x9a431882670412 0xec10381411132 0x59404880310466 0x185c00a80010eb2)) (q (w 0x1bc3a940dd8056 0x12d425b841d071e 0x7dc06e84f90062 0x4fc0a0808b1132) (w 0xc401d82070412 0x5411981650122 0x401586170eb2 0x37604d839c80df)))))))) (q (q (q (q (q (q (q (w 0x37430f806f0c51 0x5411980870a8a 0x1d640b680910062 0x5601586170002) (w 0x20ac104809f0621 0x540ec84cb0946 0x185c3ac816d02de 0x404880310056)) (q (w 0x13e406b8422802b 0x185c04880311056 0x18c43f0806f8056 0x98c13284850bf2) (w 0x92c24082510312 0x20ac06a8209013e 0xac30b84cb0946 0x5c00080910062))) (q (q (w 0x99402b4087802a 0x54286802b0c2e 0x61c0ce817481af 0x35c12582b1099e) (w 0x185c24f850d01aa 0x404880310056 0xc40358087002a 0x61c3d840878122)) (q (w 0x8cc00a86270e26 0x185c04880870002 0xec0d440d58056 0x5c01886270e0a) (w 0x3540a281cf002a 0x24404381d70a8a 0x5201dc02b0c2e 0x24404382330f62)))) (q (q (q (w 0x35e000802b0c2e 0x18a441d838f00b5 0x82c045809d0c3e 0x15140a2862d0062) (w 0x56401d861303ae 0x5406b85d701aa 0x2440158617010e 0x1ec201dc091093e)) (q (w 0x90411d820700ca 0xec0b4816d0062 0x127c01586170002 0x28202dc0150122) (w 0x20ec10580ab0702 0xacc389815902a2 0x143424f824b0f62 0x1bc242852080cb))) (q (q (w 0x81c2fc863100ae 0x944119826304ca 0x143402d850700ca 0x240b48045093e) (w 0x5c00a803b0006 0x185c01880910002 0x1372000c6270056 0x20ea00ac3ab0bf6)) (q (w 0xfbc283401785ca 0x87c38640318942 0x9a4125403b842a 0x131c29a4057898a) (w 0x142426184ee80b7 0x21e0b2807a80df 0x35600680070251 0x34005800701b5))))) (q (q (q (q (w 0x131412440d78d76 0x126c24584b481d3 0x3a613280e8820b 0x11ca087c2650381) (w 0x40c2f14111900a 0x5ac0bd411381fe 0x4be18f845c822b 0x209ec21b040d)) (q (w 0xa4c0004145850e 0xb5417a86e08297 0x6ba0a7c329064e 0x50a0a9c24903f6) (w 0x142c087414383b2 0x56e27a86f8821f 0x2f20afc2d50651 0x1fcc47b40bd82da))) (q (q (w 0xf341fb416383b6 0x6c0a381b282f3 0x22520bec4f709ea 0x13dc27982a7055a) (w 0xce08680328303 0x436241855706ad 0x5639285790029 0x61613882230f85)) (q (w 0x65e2478225096d 0x13ba0bcc33902f1 0x1fd20ccc4bf0916 0x644221419b893e) (w 0x7bc46c419f830e 0x10446841a78a42 0x1cd40f681048353 0x66417588088363)))) (q (q (q (w 0x7a20dcc735020a 0x6ee24f82f7092a 0x7c410341bd826e 0x50442a41bf83d6) (w 0x124c219881c8387 0x7a6021819e83cb 0x6a20f5c1650e25 0x50405d41ed828e)) (q (w 0x18fc0b680c50082 0x1d640a286a903da 0x5b440c41ed89fe 0x7e628186fa83e7) (w 0x832107c3310bc9 0x34003800b024e 0x3aa111c5030e26 0x9ac27f80bb0316))) (q (q (w 0x93c0c4827e81d7 0x1c4a0c4c4ff0496 0x2b4105815501d6 0x1d8425b84b50156) (w 0x2b628184f90442 0x62e0b584550885 0x31419e80eb113d 0xa2425b863f02aa)) (q (w 0x81c05580a5012a 0x1d8c35484f90412 0xbf2052c5030442 0x5b405680bb051e) (w 0x1d640fc863f018a 0x1aa427f84f903da 0x76428182210ec6 0xa0c09080a5039e)))))) (q (q (q (q (q (w 0x8cc0d740a5828a 0x22e410785e0815b 0x244148868481d7 0x61c3d2403d807a) (w 0xcf400540918b22 0x13fc27c8090841f 0x23c0e480ac8123 0x140c3b087130282)) (q (w 0x1ed2056c4f90e3a 0x5b4124824f0546 0x7e40568207024e 0x8643b1814b0022) (w 0x140c27f84f9007a 0x13fc39c40a5814a 0x38c06c824a815b 0x2ca117c12109fe))) (q (q (w 0x61c0f640b386de 0x2ac10581550e26 0x8843b084b7096a 0x2cc0eb850309f2) (w 0x364071824d0506 0x8bc09084ff014a 0x1441054121814a 0x12dc25a80ab0746)) (q (w 0x2cc10c850309f2 0x2ce090803d014a 0x13e42118531096d 0x81c12580ab0a06) (w 0xecc04880b30412 0x47401e83eb0432 0x29428184ff0242 0xdac17583a4814b)))) (q (q (q (w 0x6ca059c4b7096a 0x48628181410fe2 0x3520f6c5030fb5 0x10440e040d58016) (w 0x2c06741c18826 0xc142214221801a 0x81a117c50509fe 0x1c0058239824e)) (q (w 0xcc443d88de8477 0x354110824e847b 0x5a4126422189fe 0x90e27f826d0483) (w 0x33a122c4ff1091 0x15a067c003000a 0x882129c00b0e26 0x9ac12042218a96))) (q (q (w 0x152c11d424189fe 0x4ac11c423b8a06 0x2b40f681288473 0x1b0212bc4ff0492) (w 0x152212cc6bf0896 0x99e0058007001a 0x1dd213cc8e30a41 0x227a13fc2d507fe)) (q (w 0x123c25a428584da 0xa56066824e851f 0x35214bc0c50c7d 0x13e43ef4299830e) (w 0x8ee006823a853b 0x1e54066824300c9 0x13e40e084ff012a 0x8643b1826504ae))))) (q (q (q (q (w 0xecc027429f8a06 0x42150c0910322 0x13e441e82a58296 0xa842e542a79146) (w 0x196414f820b02a2 0x441b180591166 0x195433185fd0bb2 0xa9c000814b0cb6)) (q (w 0x228c398828b053a 0xa7e3ac850309f2 0x141427f878f0441 0x8cc3f742218e1a) (w 0x8ec3868411087e 0x140c27f825f04c2 0x9740cf42a18a0a 0x15b40e7822102d6))) (q (q (w 0x88628284ff07e2 0x9760f680ad08f5 0x13e438981c10149 0xef40cf40a58a0a) (w 0x88412e80a5081e 0xa7415082b30562 0x13fc27c828b0ec6 0x86414f85050a06)) (q (w 0x4c2052c7590e62 0x2ac41c419f860a 0xac40ac81510416 0x8cc01642218566) (w 0x5443bb883d0562 0x2642b6820b03b2 0x141428184ff09f2 0x12a12ec219026a)))) (q (q (q (w 0x3340b9822f025e 0x67c09a82650262 0x8643b1825d07e2 0xa2c1108503043a) (w 0x1cc410c80a500c2 0x1d6428184f9053e 0x4be05984ee814b 0x4c608481030be5)) (q (w 0x42608481190bd5 0x40e08381030ba9 0xa2208cc6db04cd 0x854440419f871e) (w 0x88606a80e8843b 0x40e08181170bd5 0x5a08bc1910395 0x4dc0a881591056))) (q (q (w 0x14343b041cb842e 0x1434435422f8a96 0xe3401187aa84bb 0x27409642678416) (w 0x1d840d3412d8136 0x20d214ec20b034f 0x5c21382c505d6 0xa7e10d87ef039e)) (q (w 0x22c2150c263023d 0x243c23e42a79106 0xaa625f848b0e6a 0xaee285827710c1) (w 0x81c3f781510561 0x82c0a8871285a3 0x9940e0883d0412 0x94443442d78a16))))))) (q (q (q (q (q (q (w 0x1c9426c8787090a 0xb8e2c585870a2e 0x2152174c0930f75 0xbb624f876111b2) (w 0x5263f7814910a9 0x1b22178c1730471 0xe4434542318462 0x112c01942f78be2)) (q (w 0x861f780208067 0x50a09ec49f0279 0x142408241438996 0x6662848198820b) (w 0x90217cc5090e69 0x130415d4241818a 0xbee28488e88577 0x28a17ec50d11e9))) (q (q (w 0x132401840a3899e 0x83e209820e8063 0x4820c5c4cf0315 0x1dc22041218a0a) (w 0x6c628481b08607 0x6e20d4c5050351 0x126c15441b98a12 0x5e10d80168553)) (q (w 0x99a0e5c50d0395 0x20c1264267894a 0xc263b088d88107 0x532032c4ff00c9) (w 0x1424154414d8946 0xc2e10888068553 0x72a00bc50d002d 0x24403241cb893e)))) (q (q (q (w 0xc3626187e880cb 0x21e2187c333064d 0xb1c41443118086 0xb1e3db835906ce) (w 0xc5e425801d0f01 0x8820c6c18d01a9 0x61c0ba42218a96 0xc7622586d48633)) (q (w 0x2c00681270279 0x72c006c22f000e 0x86c24f876104be 0x1b3a0e5c18f0a1a) (w 0xcd40af422f85aa 0x50422f873c863f 0xc960eb812a8647 0x102a196c45f00b5))) (q (q (w 0x117c428432f8172 0x70e09b81c2866f 0x9d613a81c70561 0xd061a984c90781) (w 0x11fa0e1c2170385 0x13b438684110a96 0x23ea15dc4bf0576 0x23840d7434384e6)) (q (w 0xd7610b888c8697 0x8e21b0c1d701b9 0x5f427a818102da 0x9220c0c2ad0556) (w 0x352155c207033a 0x1d411c42ad82ca 0x13d4279824b0f66 0xaae38982aa86c7))))) (q (q (q (q (w 0x8221b6c1c70392 0x5f40c081d706c6 0x13d4279836d055e 0x6060ed80dc82fb) (w 0x42609881090c31 0x1e7a098c26b048d 0xabe0ec84a30f3a 0x1314126826d04a5)) (q (w 0x93c02b88a086c7 0x5a41294057898a 0x30414b416986c6 0x94e30c80fd0c06) (w 0x93412581d70251 0xd8e280820a852f 0x93a1b6c09b1085 0x1a7a1b8c16f03ae))) (q (q (w 0x74635686a303a2 0xb7a1bac4cb0f41 0xb7e1ad82c506ca 0xdc40b7812b049d) (w 0xb7c3d54365899e 0x124004887885bf 0x60e0c182968093 0x134414b80490499)) (q (w 0xa5e0f7852e8093 0x1a1a1bcc8a70d3d 0xab21c4c02b028a 0xe4e0d981b502ae) (w 0xc5a011c0230715 0x10944754317800a 0x2140b3800a8733 0x76c1aa848282cf)))) (q (q (q (w 0xc041e041db8946 0xd560d0804a8603 0x1e62180c3010f25 0x8ac23f42e185c2) (w 0x8ae24d84b702ba 0xe2a1cec1730251 0x22fa00ec01d0032 0x13fc3a285771016)) (q (w 0x44c311438b85ea 0x1fe2081c1030bea 0x191c3c341138716 0x13cc2d485c708ce) (w 0xa6c343439f8896 0x171c1cf878d0f0e 0x44c1c580f50b52 0x1a5434d86970662))) (q (q (w 0xac347868d0d12 0x131c25f84a10796 0x3dc30c41138996 0x17a207bc6030be6) (w 0x1642ee41018202 0x185c34b868f0f7a 0x1a34344869505ea 0xf2c089838f0056)) (q (w 0xf9a089c4cb098e 0x141a14dc2c3058a 0x1e6c46442c588be 0x4021c5c50d044e) (w 0xc7436b410181f6 0x52c1968754863b 0xe8617a87be873f 0x86c10582790411)))))) (q (q (q (q (q (w 0x25e16e809684f3 0x1a9430480fb0c45 0xb0c2aa40fb89d2 0x42c2fc42c3886a) (w 0x3de07b81010bd6 0x12843cf8023055d 0x40612c84d88047 0x42e0ea81650a95)) (q (w 0x21fa0eac3330b2d 0x42c125425983e6 0x304094410b849a 0xabe0bd885d008a) (w 0xe8216ec90f0ca1 0x9221d1c57d0b46 0x96438080c10252 0x30406d41f383e6))) (q (q (w 0xb743dc40db818a 0x41c0ea425983b2 0x75628682a4820f 0x208c04780e311fd) (w 0x66c0a5875504ea 0xe2428688930436 0x5b4094419b8806 0x1d9c15780df049e)) (q (w 0xa0c0ed875903b2 0x100c01583eb0336 0x36415a41db8226 0x23c308810b055f) (w 0x754286826303e6 0x18c1f382c903b6 0x15441f5802b0336 0x18e08984a10806)))) (q (q (q (w 0x42e18d83150e7d 0x66e1b3836b0dfd 0x76e16482cb07cd 0x7ce1b3836f0285) (w 0x128437f84770869 0x20c41b78434856b 0x76e0ed829b07ce 0x21b404e839d0889)) (q (w 0x204a011c023056a 0x96421c817b01be 0xa6c1f588510046 0xf9c08583150636) (w 0x18c250803d03e6 0xd8417840238226 0x234c0c5803b029a 0xc540118505087a))) (q (q (w 0xe240f983e70636 0xf4250811300c6 0xec096815a81bf 0x234c1c4818b02e6) (w 0xf9c18d8315087a 0x37c27c84f70336 0x128408980630536 0x5c409640df807a)) (q (w 0xc5421e88d304f2 0x1d5422f81db0636 0x8a085c50d0296 0x42c0ec826304ae) (w 0x37c286821b0302 0xfac08984a1007a 0x55c0d8402380c6 0xc6c41882c280c7))))) (q (q (q (q (w 0xa0c132810f0e56 0x142444981130942 0x39a06fc0230916 0x29c054812b018a) (w 0x29204bc2db012e 0x77404b8505112a 0x100c0ca87410456 0x6e404082a711ae)) (q (w 0x9bc39588310966 0x25e284848b0942 0x114c21b88a90e19 0x6e41a7809703be) (w 0x1cac404848b07ca 0x197204bc50904de 0xaec0c682a7055e 0x6e41a78097044a))) (q (q (w 0x9bc1ee872b1012 0x122c06f83e507c6 0x44c25088930a12 0x1140bd40978046) (w 0x9b408a40a790ba 0xbe448782088153 0x50c20180a90076 0x122c250888903b2)) (q (w 0x4b438184028077 0x208c05f81c90552 0x52c13982770eaa 0x1f94418831b1182) (w 0xec34883890436 0x8c04b85090916 0x4a2011c02b0226 0x129410687670136)))) (q (q (q (w 0x1c4c45482088077 0x82a04bc4ff0446 0x141404b81411156 0x83c423800a812f) (w 0x56402040a989f2 0x13e4054814111d6 0x640da40a98a0a 0x2fe0eb82030256)) (q (w 0x1cca01cc0190071 0x572068c50501a2 0x126c0cb40df891a 0x89c112888c81cf) (w 0xbd40a786c88217 0x994112883e821f 0xab2089c83d098a 0xbec08982250e56))) (q (q (w 0x22b2089c83d04ca 0x1b7c25b4115898a 0x87c0f5412d842a 0x1d9c10587e7035a) (w 0x53e002809d028e 0x6b20abc0ab0541 0x56e0b680cd0efe 0x2d20c0c2db084d)) (q (w 0x32405d40b583ae 0xc00480a08193 0x6562688506831b 0x5da0cbc50909e1) (w 0x142c2e041778012 0x81c05f820a8337 0x6e622f816f0282 0xcaa0edc0830a65))))))))) (q (q (q (q (q (q (q (q (w 0x3b407881d10812 0xcac07781d083bb 0x15cc2b785630af2 0x1864077c1dd06f6) (w 0xe9c16a842905ea 0x77e1bc891683bb 0x158c355831f0d5d 0x7ae02c80f30a56)) (q (w 0xa0a0f9c6a10c32 0x1d3418f4223842a 0x2dc07f805901e6 0x1abc0c7824d0bbe) (w 0x228427e869f035a 0x85410f8393113e 0xac34386a9011a 0x17cc14187590c32))) (q (q (w 0xdb2113c6ab1146 0x17c3c1422b894a 0x1bdc27f808704af 0x13f412b4087870e) (w 0x21c03e824f048e 0x228444f81d7094a 0x51c0938361042a 0x1d640a0802b0d0e)) (q (w 0x95e1c780878506 0x1abc30180330d59 0x1a94128826b099e 0x227c4508247049e) (w 0x50402b86b30446 0xd8445185f303ae 0xa0c3ac8147024e 0xce12b802b0d0e)))) (q (q (q (w 0x15dc35687c50d3d 0xfd417785850316 0x20c435283cf0582 0x95c30c86a9010e) (w 0x180c06586a3016e 0xd8445180c101ee 0x1f437b802b0d0e 0xa0c0a381270066)) (q (w 0x85444f40338eb2 0x1a1c09383610066 0x1d640a081470056 0x5ec3bb40338506) (w 0x1cfc04b84470326 0xbbc17a86ad02de 0x15e28284ff0d52 0x5b4094809b0065))) (q (q (w 0xa0c0a3802b0d0e 0xe0425b40878eb2 0x21c04b88a90f8e 0x1a1c3548141113e) (w 0x13e414187590056 0x18fa043c50309fe 0x6d400c83810152 0x140c3ac86a9012e)) (q (w 0xa0c043822b0a0a 0x82a04bc02b0d0e 0x2740e7854b043e 0x25c0b681290076) (w 0x1a1c35480870456 0x140c14187590056 0xf2c1e687888077 0x2742ef8057020e))))) (q (q (q (q (w 0x3440d7863f031e 0xa0c30c822b11b6 0x141428184ff09f2 0x1d6401d81650d3e) (w 0x177a043c02b0d0e 0x90430183cf020e 0xac34380570066 0x140c14187590c32)) (q (w 0x15e043803b0d3e 0x26c10180bd0265 0xec043814700ae 0xa0c3ac802b0d0e) (w 0x11ca01dc50509fe 0x15e2c283ff0eda 0x1a94351803b07e1 0x1dc405b81f28077))) (q (q (w 0x228c1c981090bbe 0x13fc14186a9040e 0x1a7c1f786a50a06 0x1a1c3ac85050076) (w 0x174a043c08b0056 0x177c3f6837900b2 0x152c0fc882f0212 0x21c0fe8795039e)) (q (w 0x13e414186190d52 0x1a7c1f786a50a06 0x6d40b681650076 0x1d6401586870a0a) (w 0x8340908712810f 0x1aa40da8165010e 0xa0c3ac802b0d0e 0x1a7a043c5050a06)))) (q (q (q (w 0x3ca04bc05503be 0xe4404b40c18a32 0x82c45185f30212 0x1a8435285030506) (w 0x25e043803b07de 0x2fc03a826d0311 0x34409980c900f6 0x1aa409c813502ca)) (q (w 0xa0c3ac802b0d0e 0x93a03dc50509fe 0x2a205fc1d700ea 0xccc45387c1071e) (w 0x2fc31f85df0776 0x1d6401586870d52 0x1a9428184ff0506 0x22c34f83ef0d42))) (q (q (w 0x25c043801900f6 0xe440ef407b8076 0x4a404985f30212 0x25c00c807b02da) (w 0xac343808700aa 0x1a8435282830eb2 0x1ee01d869f07de 0x1a9430c80f1122d)) (q (w 0xec1f783790d3e 0x21c0f186ae810f 0x1aac34f86a10d4a 0xf1a043c03b07de) (w 0x76429880430e76 0x93c0c188b50486 0xcf40b680cd041e 0x228c3b184b70c7e)))))) (q (q (q (q (q (w 0x1a1c1c783910be6 0x140c27f84f90056 0xfbc35086a50a0a 0x1ec0a081470076) (w 0x322049c2830eb2 0x94c12280979142 0x504049808701f6 0x1a9401d807b028e)) (q (w 0x1d6401586870d52 0x177a01dc4ff0506 0xca4357807b866a 0x101405185c8810f) (w 0x22c076820b03a2 0x15842bc857106f6 0xe9c30c80870abe 0x50441586b1068e))) (q (q (w 0xac34382830eb2 0x1ab417a80ee810f 0x229c04380550a5a 0x1a841a383a70c32) (w 0x1d640a0882b0d62 0x1a7c01586870506 0x75c11f82c6810f 0x1e43db409389a2)) (q (w 0x1aa054c4d10196 0x20ac01d816d0126 0x1a1c14187590282 0x34604386a30056) (w 0xcd40ac819f0111 0x177c27b81ad00b2 0x186401c80190113 0x1a7c45386af0282)))) (q (q (q (w 0x3b604587590506 0x33418880890369 0x22c05f80ed0c7e 0x504415803b0c32) (w 0x1a1c04386a309a2 0x1a7c45386af0056 0x2263ac828301a2 0x224068c49f0415)) (q (w 0x22614187590282 0x10fc18284050371 0x16a423384490e7e 0x177c19a83290e8a) (w 0x6dc357869f114e 0x117c296832300aa 0x1a8c268808902de 0x5040158687010e))) (q (q (w 0x1dea043c2830eb2 0x133c22f852d0eee 0x1d6401586870282 0xd7c28740898506) (w 0x119c189802700da 0x19c034847308de 0x148c3b985a901e6 0x159c2af87450a32)) (q (w 0x1fc359402781fe 0x60c1e584e104a2 0x1a8c26883c5032a 0xa4013832705ea) (w 0x1aac19a80ff07fe 0x15401f80430bbe 0x1a9c0d781b5036e 0xec30c869d0c7a))))) (q (q (q (q (w 0x1abc34f802f0282 0x1d64015868702da 0x39402940698506 0x3341e281830096) (w 0xc9c17782f50d46 0xcd407f8029004e 0x6dc0d285df00b2 0x186434e863d0d4e)) (q (w 0x1a7c01781350076 0xac343816d0d5e 0x1aac1ff84fd0506 0xdfc25b40278eb2) (w 0xa61e2858f0a62 0x10c27b803b0d46 0x9c0d6803f0306 0x1ab403484fd02da))) (q (q (w 0x18fc04c85f30112 0x81c0e6808b06c2 0xac343882b0d62 0x504252820b013a) (w 0x12e14180870eb2 0x180c2af88cd0e0d 0x12c17a832f064e 0x60c2ef833501fe)) (q (w 0x9c0d68055007e 0x1a427e86ab07fe 0x1a7c35780890d5a 0x26431f85f302da) (w 0x82c0e6808b013a 0x21c2528361040e 0x1a1c0a0882b0d62 0xa0c3ac86190056)))) (q (q (q (w 0x12e08d86ae804f 0x1acc30182510172 0x1aa40b480bb0306 0x5b400182830c32) (w 0x14e3ac802b0d0e 0x1acc034c2690509 0xac34382510096 0x16419a832e8097)) (q (w 0x180c07b86af0bbe 0x1a1c30c8053018a 0xa2029c08b0056 0x1040d684f70086) (w 0x5a40c182030e5a 0x1a8c06680c9049e 0x1aa4252809900a6 0xc013803b0506))) (q (q (w 0x1d64015868702da 0xc44396815a8053 0x124064824f02d2 0x5b40048003019a) (w 0xd1c0ee86aa8093 0x1a8402486a300db 0xec14186a90052 0x1d640158687004e)) (q (w 0xd3409140298d62 0x10ac23982d902fe 0x168c3b4841b03ea 0x160c2be857b0de6) (w 0x6d430186ab027e 0x186434e803f018a 0x1a1c0b6802f0296 0xbe17a87590056))))))) (q (q (q (q (q (q (w 0x1c430180b90095 0x80c1238783113e 0x5b41418619036a 0x1263ac802b0d0e) (w 0x160c07c80c10b01 0x226c357404b8172 0x91c10181af036e 0x180c038889f04d6)) (q (w 0x12402a85df0096 0x134435986a3005e 0x186401484fd098a 0x1a1c0b680270506) (w 0x22c35887590056 0x314098889e8053 0xbe015868700e2 0x15f42d183a10d5d))) (q (q (w 0x1a412440498b06 0x1a60158687098a 0x1a8c03fc4d10529 0x180c03486b30092) (w 0x186401481cd005e 0x1a1c0b680270506 0x1aaa014c7590056 0xa6358802907fe)) (q (w 0x1c4c0d781e90369 0x117c267816d0406 0x93c3bb87788093 0x1ab4267845f0092) (w 0x9c14186a90052 0x1d64015868702da 0x12624f82088053 0x1a82043c3a30b05)))) (q (q (q (w 0x22619f834704ce 0x2242398805075d 0x1cc35683ff05ea 0x2dc06680470d46) (w 0x7343bb86ab0076 0x5b435880290092 0xa0c3ac802b0d0e 0x224088858280e7)) (q (w 0x1aac1ff803b0c32 0x1e1c35740c18506 0x1acc01d83c50796 0x64c38186ad04a2) (w 0xc0c1872d0e26 0x5a40b680bb0092 0x1a1c01386a90506 0x1aba072c7590056))) (q (q (w 0x171c07282ef0f7e 0x1acc2dd876d0b46 0x64c38186ad07fe 0xc0c1872d0e26) (w 0x5a40b680bb0092 0xac34380270d52 0x1ac414187590d56 0x6b427b891c81cb)) (q (w 0x121413383110f06 0x394239846f067e 0x1ab41ff80c10d46 0x180c39681930e06) (w 0x5a405d81830d66 0x24001803b00e6 0x12438981cd0d56 0x1d640b686b10052))))) (q (q (q (q (w 0x1a1c01386a90506 0x22413f40738056 0x1a8c356813f0d42 0x1344267820b05be) (w 0x1240e6807309f6 0xa0c35880290d56 0x1a1c00480030076 0x26408640298056)) (q (w 0x2421480530806 0x93c06686a30946 0x5b414181d90996 0x1ce01586870eb2) (w 0x6dc357807b08cd 0x117c39f81770892 0x542d580730d5a 0x180c35986a307a2))) (q (q (w 0x1a405b80cd008e 0x93c1288209005e 0x132c05384a303b2 0xac343816d0052) (w 0x5601382830eb2 0x1d43dc83710805 0x534415863f013e 0xd1c0ee40298996)) (q (w 0x172435086ad00e7 0x18fc355877706c2 0x1d640158687028e 0x1ac41d380150506) (w 0xd8404e863e80f7 0x1ab2044c02b0d0e 0x1a1c00c852d00da 0x1b635887590056)))) (q (q (q (w 0x1aac03983650d59 0x1a84036863f00ea 0xa4358807b0112 0xa0c3ac802b0d0e) (w 0x128c03d406d802a 0x1b414182050412 0x129403986a08133 0x1ddc10585c90d5a)) (q (w 0x2640ec86b100f6 0x1a1c1d3806d0d56 0x5414187590056 0x1ce068828280db) (w 0x51c31f81d70091 0xac343801500e6 0x2a2039c2830eb2 0x1ee26880cb06e2))) (q (q (w 0x9342ef80b703d5 0x3240d680f7031e 0x186435487130126 0x254350808b09a2) (w 0x18fc0a380190a5a 0x1d64141803b00f6 0x51c035802b0d0e 0xa4044807b0c7e)) (q (w 0x5403686a300e6 0xa0c3ac802b0d0e 0x49a00ac0270076 0x82c104814703ae) (w 0x5600a869e804f 0x2282014c49f0505 0xac343806b842a 0xa0c3ac8141002a)))))) (q (q (q (q (q (w 0x105c3c8846c80db 0x15ec1c786f30ed2 0xf44401874b0afa 0x1a8c3ab84f30172) (w 0x132c35883ff09a2 0xac34384cf0d5a 0x22613580b480e7 0x2343a583910d49)) (q (w 0x5445185f30d42 0x214204cc3d10c32 0x50c20182bf094e 0x2641a386b10906) (w 0x2dc065807d0d46 0x2243018073049e 0x1a43598215113e 0x1aac350808d00da))) (q (q (w 0x51c0a08033024e 0x1a1c014820d027e 0xa0c3ac86190056 0x5445185f30076) (w 0x2e41a380988053 0x1a1c14181d90d62 0x180c30c83730056 0x1a9419a86348067)) (q (w 0x228c2f986190d5e 0x1a7c1bc85df002a 0x774356406d86e6 0x134426787570d46) (w 0x1ab2039c02b0d0e 0xe9c1a381dd0b92 0x22634f802b0d0e 0x23626886a9012d)))) (q (q (q (w 0x4ac18b8097843e 0x7640e781ff03ae 0xa0c01d80150052 0x1a8401586870eb2) (w 0x73c04b409980da 0xa0c0148759002a 0x65a04bc02b0d0e 0x226c44586b30796)) (q (w 0x177c05b8059066a 0x6dc0c781910176 0x87c0a780071142 0x1abc04b86a305ea) (w 0x14b427e869f0d5a 0x186435480990726 0x7fc0e781d90eb2 0x75c095801503f6))) (q (q (w 0xac34382830052 0x2c204bc06d0d42 0x1d143b985a9061a 0xcd416783290abe) (w 0x177c01280cf00b2 0x22840db818f049a 0x87c0a786af000e 0x13f427b869f0d5a)) (q (w 0x73430c83930a5a 0x75c09586ab0d62 0x7640e781ff03f6 0xa0c01d80150052) (w 0x1aa401586870eb2 0x1e04b806d0d42 0x1ab435780570df9 0x1a1c25783370d4a))))) (q (q (q (q (w 0x17cc01d87590056 0x961c780151146 0x7442585df067e 0x1aac03686a1000e) (w 0x75c0ff812b0d62 0x1a1c01481cd03b2 0x5401d82830056 0x13ec0ff824e800f)) (q (w 0xcfc01280ae803b 0xc441e483c50302 0x1aac1ff80870d46 0x1c0c27b86af0d5a) (w 0x1cb40c986030082 0x60c05d81cd03f6 0xc01d8619049e 0x177c34f80430012))) (q (q (w 0x85444f86b1003a 0xdd410f81690d66 0xa0c00a875902da 0x1a1c003803f0d52) (w 0x1cc35040258056 0x9426886ab05be 0xfc34f801d06ea 0xc00a803b0506)) (q (w 0x1a1c003816d0012 0x1a7a00ec7590056 0x5ec35883ff010e 0x1aac30c87830d5e) (w 0x1a4359802f0c06 0x22dc14181b503f6 0x1c0b68015003a 0x963ac802b0d0e)))) (q (q (q (w 0x1a8c01282150015 0x7445b82830d52 0x1a1c003816d002a 0x7ec03f87590056) (w 0x5b400a8283036a 0x1d640158687000e 0x1cb40d6400b803a 0x5a4127818303f6)) (q (w 0xa0c35480cd011a 0x22a400e88b70006 0x543ac800702da 0x1a82012c02b0d0e) (w 0x2ec16f86b30066 0x1aa41ba8169049e 0xa0c00480030076 0x5b400a801d116e))) (q (q (w 0x14040158687000e 0x13f401286a30eb2 0xb7c11386a08053 0x5401d81d903f6) (w 0xa0c00e80090006 0x14040158687000e 0x46a019c4fd004a 0x1a412486b304a2)) (q (w 0x2dc06286030066 0x1abc01286a30052 0x22dc00584fd0d3e 0x1c0b68015003a) (w 0x2e3ac802b0d0e 0x22a40fd80bd113d 0x1ab4267845f0a5a 0x5b400e88b70016)))))))) (q (q (q (q (w 0x1d640158687000e 0x227a003c0150506 0x96c0d7800b831e 0x133c0b788a90492) (w 0x8043ac802b0d0e 0x54141800703fa 0x93c01f863e803b 0x7f40158687017e)) (q (w 0x9600a8283000e 0x180c34f804b0bbd 0x1540458619005e 0x1c0fe80690d66) (w 0x2a014c0150506 0x18fc03a824703e2 0x9426886a30052 0xe412d81b5035e))) (q (q (w 0x8043ac802b0d0e 0x54141800703fa 0x52005c01d0d5a 0xac343828300d6) (w 0xa0c00a821f0eb2 0xa04113400b8016 0x1c10088a306e6 0x22da00ec0150506)) (q (w 0x1a8c0b68053004a 0x1a8404e87e30c7e 0x1a1c3dc8079003a 0x1c0fe88a30056) (w 0xafc27e80150506 0x2c22f86ad0d3e 0x14c35140298eb2 0x93c01280cd116e)))) (q (q (w 0x8ac04e863f02da 0x804451802b0d0e 0x54141800703fa 0x117c356869f09fa) (w 0x1a8a012c7590016 0x634044801d00f6 0xa435880250d42 0x1c00582bf0d56)) (w 0xa0c01d80151146 0x1e01586870eb2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,30),(3,1572928),(6,609135415221397104514045411496),(7,1053922586415644778),(8,1153060056025382958),(11,76171403523804569231876276),(13,1107986675684991111),(16,1094495120471548039),(17,133605495619799),(19,74355837817346210112127114),(21,59),(22,76171551079744411880751274),(24,1153055111243325655),(26,8670969634171383144587),(27,6936818046012461760659),(30,2064566),(36,101167352135830),(39,1139540462862344379),(40,15638003879),(45,9445827471306397565111),(48,1425551),(49,139104529817769),(50,37887521335113398277852761651758121094),(55,1139544860909068476),(56,6899906541816393212043),(64,77380587606844528771162284),(65,75566018101128994040922268),(66,71939498851661743459262606),(71,106115489980585),(72,8228117154419229171866),(73,40213893506052533673600847528141873290),(79,116009685147786),(81,8670987630975357599883),(82,14966702233),(86,1004406083547447435),(89,77380329352420351756664984),(97,707150362641645626),(105,1139545960487755960),(106,1026919682631098536),(107,98967590600782),(109,842259452384034894),(110,968375087236792467),(111,9445840984852783603881),(115,1153055109766717621),(116,1139516821147631786),(117,794705),(128,14020579407059326042190),(129,1245217),(130,139104530268344),(131,3579082724901046706193),(133,71939498851664492171223212),(135,827014676298697814538881425422),(137,5192923331761498850293138763153583),(138,76473487157030168680571050),(139,130304007585960),(140,98967590600816),(146,111225787599529900205940815),(147,91819019944070),(150,9445840970007161774246),(151,5192923331761646653944153245155480),(158,106115154460838),(162,65),(164,609139646203511338684223176872),(165,47),(169,5071191717198030884435351578206378),(171,8006756226634427408535),(174,1153056760913395881),(175,12322888959833724805134),(177,75566940618497555133030547),(179,589328374592813001318297878667),(186,1053937981860438154),(188,106390084321065885076029457),(189,1094478076094898346),(190,636370096085693487159627407535),(193,75564800543959785588080774),(194,1153027619626918041),(202,9445840982104407236795),(204,139104530170044),(205,9335178535359059861691),(211,77380550722367978384810151),(212,8228076619823022727334),(216,139104529875121),(221,9445872477612367323304),(222,1153060605177290933),(223,1107989424464371878),(224,1153060608197230779),(225,74357866999728364613656745),(226,15638143144),(229,9298028311794096201905),(234,16913014958),(237,5071201635227226052416513087193244),(240,1089971177462849682),(241,279805582297415733729370046486),(242,344407298668647591761699261744715436613846),(243,9445602263833815408809),(246,1004403884255756423),(263,9039909001650465210507),(270,9445872511699442393269),(272,76472970675220451356410024),(276,106115422724249),(279,981834202629136455),(280,1053959970750283865),(284,9076626847211648532614),(285,68916999794653686249390248),(286,34155991763780352463994912),(298,37782916796570231252451357),(302,106115490046112),(314,9445602261634188157085),(324,1153049062452691127),(325,1523886),(327,9445840984853857108149),(331,9445872513898734067891),(332,1026919682966642856),(334,633901471517638478928633290902),(335,5192920854672494459917959857291432),(336,869298644482007192),(338,140754401370286),(340,9335147000265929326743),(341,340323245306663761237889852201296561799336),(348,247614002861602096447494873094),(350,1491022),(351,16040878255),(354,9445859000901835669679),(360,633899656173310990791780745390),(361,9224430485583491883162),(363,626472015937594205542758580374),(368,633901471517638503120439541960),(369,58657378219992784507677349347440025692),(370,633901471517638505319194099892),(371,14564253830),(372,9076626847213997465747),(374,77380550704322793549783220),(379,7896044216647773003834),(380,139104530137272),(382,869297544702066861),(384,75566497802060897743159435),(385,6936818040514165268627),(388,77380550722367978384818343),(389,633900865099126101271438024871),(391,12322861933837510909966),(396,1053939631262097546),(398,128651249950816),(402,842273747645841542),(406,9445827469656257388719),(407,2170443156859309796560849583915022),(411,9445840980455139532975),(413,209),(416,8966117539901095993546),(417,9445872482560169648304),(420,1126033511599759541),(421,71939720181063231424790694),(423,1153055659455488169),(424,9335147001365508333783),(426,500181277295937707954779816075),(430,4827778044664508610275629688283308),(433,1076461478293586070),(443,12618090910408166268950),(453,1108004268542337184),(458,9224462011330907766952),(460,1153040265353027753),(463,9445827469656257413303),(474,34155733468823776722681870),(492,1139536064883155144),(513,1917155),(524,7584088145),(551,1058449279075877039),(556,138554371817644),(573,95667310641286),(606,9224480055968940105941),(649,9334921798841600958624),(651,3481969),(652,3547423),(654,1139540461050355805),(655,5192923331761572614751434994712747),(656,1153056760913133735),(657,3547409),(662,1058448728514674830),(664,134706416558269),(665,9224462037722743783594),(676,80273610948720),(677,1026919683100868776),(678,702641815480746012),(684,981904030141407383),(686,1711502556964683868),(692,1139516820946280621),(699,3383643),(700,3416411),(703,3514715),(705,104576695564619044209549341),(712,9445602263284059603117),(713,3383655),(717,9335160517662149714107),(726,138553096110173),(727,9224466514930870689962),(763,9445840952414975729814),(776,8412584591307564245127),(793,34156139337730741036646417),(796,819735405792378934),(797,837749804301860922),(800,981870487116439579),(802,80273610948704),(805,1135006073687965820),(807,12322934001327489499150),(814,1139516821147566234),(869,16576823382),(887,95668988403846),(890,1661872248267030542),(896,1094477525801844870),(898,68915892971992665942253714),(899,851266649557827642),(902,124806650757288),(903,3514721),(905,8412557571359201657000),(906,1134987379708313724),(907,633901469562031405536086589596),(910,9445602263284059594925),(912,579413066993516285054074077322),(913,2892119),(914,3416445),(920,1491118),(923,77380476696670666726195373),(925,1135041812513841332),(928,139104530219186),(930,3383631),(931,2892111),(940,1573038),(941,77378373745326615828979879),(942,1130538209128112274),(944,140753999012024),(946,3383659),(949,986391133537132696),(955,1982691),(961,1071960626908471438),(962,1103514963975757970),(965,1094495120404332698),(966,13577366650333239574576),(970,98416425255046),(979,8818412964777196601498),(982,8966117539351138853014),(984,106115490046128),(988,1094498968359362743),(995,1126034609567867050),(996,9445602261634121007264),(997,9445872510601743139036),(1001,783688464079659054),(1004,97318457368710),(1006,139104530301148),(1010,134154915684535),(1019,37783212016548400826384464),(1025,12765709898993713274909),(1037,1058449279075721355),(1045,1094477526137757862),(1048,125358889951436),(1049,9445872511700717781167),(1051,9335119983616638746824),(1053,127557845917879),(1054,1139516821147680944),(1055,75566792796825545340256426),(1058,7160324489746061237105747903086672),(1065,1153055109766635701),(1066,74357866968202067710476454),(1070,9224466514930870706330),(1073,12987016787981905403921),(1080,1878135743177392220),(1082,1089990971155439762),(1084,41543283761114278759935602358188392587),(1088,9445872511699442401461),(1094,71939498793112749145948328),(1096,102266795638815),(1097,1523894),(1098,75566645222872955261149354),(1112,77380587633871627180540076),(1122,75566645434563579969233071),(1124,106114684625056),(1127,1071953480082710663),(1129,1071986469458493610),(1135,12987016787981905813536),(1138,139104060137653),(1151,9445602261084432310432),(1152,255044967790932805512935505942),(1158,76171551007673069249708125),(1166,1153055657374965927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872411 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc3a005c4cf05a5 0x5619983f70e8e 0x76154835105f1 0xfd42c585170249) (w 0x12dc25a838f083a 0xa618a8306804b 0xbe24d84bf08f9 0x872003c145000d)) (q (w 0xb32019c49f0a12 0x5040d440398732 0x2140d9403b843e 0x43c19340418a0a) (w 0x13e410b81e68097 0x14c15582b080a7 0x13e438e850309fe 0x2172029c13b04be))) (q (q (w 0x131427840578996 0x1ae17a810680d3 0x2252036c38f1089 0x1ce0b28261038e) (w 0x37a03cc225051d 0x1254458407b897a 0x1f41ab407f8272 0xdda03ec367076e)) (q (w 0x21e1c883f90e46 0x226265828d0d2d 0x7ec3898569000d 0x13140a086db0492) (w 0x59403f80d4811b 0x50436d808d02de 0x462046c509098a 0x504046826904da)))) (q (q (q (w 0x4640f88048811b 0x1260a086db0e26 0x12404bc261000d 0x46410a82088093) (w 0x69a04cc6db0e26 0x2640b2824703f6 0x60c02b84f309f6 0x12404681470282)) (q (w 0x9e24f802680af 0xde01b817d0eb5 0x82204cc6db0436 0x86c0be849f034e) (w 0x2642a4804502f6 0x2340248057000e 0x1a022c6db028e 0x6bc0e780498e0a))) (q (q (w 0x11436d8363040a 0x1a02bc16d0012 0x15e02b808d8436 0x7c410b82610231) (w 0x9e02b8027000e 0x75c0e787050f61 0x1b6c0138007027a 0x1cc1ae4027808a)) (q (w 0x11627f85050352 0x1b6c01f80490359 0x1ee202bc24d0492 0x5bc415809f0806) (w 0xb94144409982da 0xdc0fb8118813f 0x15241038141123a 0x127c01386db0f2a))))) (q (q (q (q (w 0x29e046850d0e3a 0x1c1404782330359 0x6410381cf0e26 0x1c740538005003e) (w 0x23401386db0a1a 0x1b42002c007093e 0x6a430583010b06 0x1c1413186eb0e76)) (q (w 0x16f42bf80070cba 0x28c37283ff08de 0x2436d86e30eee 0x1ba4316800502da) (w 0x8d411b81cf039a 0x1214360849f040e 0x28e046882b0a62 0x98c46480ab023d))) (q (q (w 0x12dc25a8159000e 0x23424f80270146 0x1c4c38e80068147 0x127c10386db0146) (w 0x1240d740a3811a 0x2436d805709fa 0x73c00280a302da 0x126046849f040e)) (q (w 0x12428682870d5d 0x160c36040498c5a 0x1b0202bc5290af2 0x179402b80f300b2) (w 0x1b9405b80f50da2 0x91c12e84d10c16 0x97c3e38071066e 0x24743758119041e)))) (q (q (q (w 0x1c28680e90e3a 0x18b402482030282 0x23424f800502da 0x1482002c0270116) (w 0x9e27d84f30422 0x126002802b0d2d 0x86c12e81cb056d 0x14e108805280af)) (q (w 0x71c0b2826102a5 0x141427f84f90e3a 0x13cc17183f4811b 0x712051c44b09f6) (w 0x13cc17684b5026e 0xa4400040a789f6 0x2be37a84668153 0xc640ba82fd03c1))) (q (q (w 0x9f2058c24d0496 0x23fc0a0811d1056 0x2d610c850d0c96 0x10c19088310071) (w 0x116403d833b0142 0x13f415f801900be 0xec0d781ad065a 0x1c1405a80e101c6)) (q (w 0x9f413d885511fe 0x152c0a0820b00ee 0xb8201cc49f0ec2 0x21e41e283c906fe) (w 0x109407a832f0da6 0x1c1c00b88ff0c1a 0x179c19a82870d66 0x643ca86310086)))))) (q (q (q (q (q (w 0x1dc045849f00aa 0x8d40ec822d0dd6 0x117c3738505046e 0x127c04f40178d8a) (w 0x6bc00b81ac8077 0xe40ec803b02b2 0x1d842a581410416 0x55c47f4017893e)) (q (w 0xec0aa820b000e 0x3ac1fb4039893e 0x146438780f30c82 0x243426e85d10b9e) (w 0x94402a80450002 0x5c02183c704c6 0x8d411b879503aa 0xac4170873b0466))) (q (q (w 0x56421280f5107a 0x73c0ec81350716 0x1d8400c82030116 0x20ec0fe849f0a1a) (w 0x18200bc7e5090a 0x73c00b854b0e3a 0x7f424f850d0ec2 0xfc32e829e802f)) (q (w 0x164438e818700ba 0x640e781d90a96 0x7f424f850d0ec2 0x17401f865c8077) (w 0x6600c81d50dde 0x724047883d0071 0x143400b803b0032 0x5e0fe81cf03b2)))) (q (q (q (w 0x117c4624019800e 0x73c02080068073 0x1d84192801b0406 0xee0fe849f09f2) (w 0x45c08f80d900d1 0x13e4048883d0f92 0x1dac12e403f84da 0x75c0ec82650162)) (q (w 0x78c3324041839e 0x196c2f686570722 0xec045814b0cc2 0xc9404e80950206) (w 0x19943e980868087 0x52c32a40458cb2 0xee01d804300bb 0xf143c2843309d5))) (q (q (w 0x10ec1e440438786 0x2cc2738359049a 0x10e268804301a6 0x2cc27183b90a65) (w 0x1a40f2806e80bf 0x10c11a823f00be 0x75c0ec804109a2 0x127c286819509a2)) (q (w 0x1c1404981ac8083 0x73c0eb81d90a5a 0x10c02080108087 0x6c101850d0ec2) (w 0x27404a849f03fa 0x1c0a5803b064a 0x6b411982b08077 0x11432b40418e0a))))) (q (q (q (q (w 0x52c32d85ed0cce 0x14343b081030082 0x75c0ec803b000e 0x6c101808b039e) (w 0x27404a849f03fa 0x104003403b864a 0x1d8410181cf03ae 0x6600c81fd093e)) (q (w 0x1d62021c36906b5 0x206c08f40458022 0x31408f405f84ca 0x17c230859b00ca) (w 0x1d64022826504ba 0xec00181d70032 0x660fe849f0ec2 0x56411e81170a39))) (q (q (w 0x6dc05584bb083a 0x99441e80fd04ba 0x17f433286550c26 0x8a4020865b0022) (w 0x80c0e781d7002e 0x640fe849f0ec2 0x5cc0ed4017800e 0x5e0a580168033)) (q (w 0xee43a8043096d 0x5e00b850d000d 0x127c2a5821f0539 0x10600b81cf03b2) (w 0x76428184f9053d 0xfa021c08d026a 0x23405281350436 0x5c16b403f8086)))) (q (q (q (w 0x9940e0854b042e 0xfc0e7850309f2 0x86c3b080408087 0x140c27c803f0086) (w 0x14c0a0823a807f 0x15c15082d08083 0x13fc39b8041014a 0x4f427c85030ec2)) (q (w 0x11ea021c21b007e 0x10c13280ad0606 0x1cdc10481ed0082 0x13e410d813d0ec2) (w 0xfe01f850309fe 0x141427c80310045 0x50410b81a88063 0x218c2ee40438392))) (q (q (w 0x121426e85cf0e1e 0x18041eb891d0d2e 0x9d40d482510d36 0xac10d87b10ad2) (w 0x1160e3803f09f2 0x114029c02b0d1d 0xfc0294045807e 0x6fc0fb852080bf)) (q (w 0x13e42fb40618566 0x1a2a032c2110a06 0xac34b868903c6 0x1be01582f680d3) (w 0x1a2430083d70479 0x107401586970d36 0xe3c037883b030a 0xfc27c83ef00d2))))))) (q (q (q (q (q (q (w 0x19404581b700be 0x200c300406981ea 0x16142f88577030a 0xd1c19c8179010e) (w 0x1a342ee86170d16 0x13e434b86990d36 0x1564429406f8056 0x13fc27c806f0692)) (q (w 0x194045805f007e 0xf34035406f81ea 0x177430b86890d2a 0xb4015869b0d1a) (w 0xd240968777033a 0x1a403783830702 0x141428184ff09f2 0x19402f8045007e))) (q (q (w 0xe04055812e805b 0x13fc27c8033092a 0xac34940338a06 0xfc1518033005a) (w 0x6fa016c0650422 0xac40fb85030a42 0x18427c8211005a 0xb628184f90422)) (q (w 0x86c3b080430475 0xb4022850309f2 0xb401f828a805b 0x54403188548067) (w 0x97413280568087 0x107c15c40458a1a 0x4c1a3834505e6 0xeac1d684170836)))) (q (q (q (w 0x14642bb859301e6 0xf4408085d10b8e 0x2dc06d83ff0c0a 0x121407a86c30d6a) (w 0x1afc26584d1048e 0xc2c12f802704ba 0x1af402080d7066e 0x1b0436281410e3a)) (q (w 0xa4c35c86bb0caa 0x1c074813f0a1a 0x7c10182010002 0x26418440138116) (w 0x1434132825f00ba 0x9e0098201000e 0x9c158819d0fb1 0x143400f82010026))) (q (q (w 0x4f40034013800e 0x1a22009c0170026 0x19c424f80130056 0x20a009c0010522) (w 0x3a432e829701b2 0x7e132850b098a 0x82438e81410e25 0x86c013c50d0416)) (q (w 0xaf424f80130d76 0x41498655000e 0x12d2000c02b0d12 0x4e09681ef038a) (w 0x10644681410695 0x14202bc0890c59 0x39c03c813d05d6 0x14624f850d03a6))))) (q (q (q (q (w 0x143410881bf0565 0x143410881bc80bb 0x5e00b820a80bf 0x18610d849f027a) (w 0x81a031c1390229 0xd0a00bc49f002e 0xfbc1a040658a16 0x1be262819a80d3)) (q (w 0xe2017c48b005d 0x84c1744039899e 0x1ee284888080f3 0x4b2041c50d0615) (w 0x540004089893e 0x1fe284807e802b 0xe7a046c5090375 0x143408940918a1a))) (q (q (w 0x6640d80188127 0x24a046c2150119 0x8c44804093898a 0x1f2a04ac6bf0dc2) (w 0x104c20886dd0046 0xca411786c68133 0x704110404b8096 0x127c021409d84ca)) (q (w 0x32021c1370436 0x143424f821b0ec2 0xbac00e83a4801b 0x41425e820b0156) (w 0x50420184bf05f2 0x15a4419800d0386 0x143424f821b0ec2 0x1ec412f800c803b)))) (q (q (q (w 0x15a40a4409f85fa 0x127c021808d001a 0xa2a021c21b0362 0xcc00e821b107a) (w 0x143415b8065107a 0x10e021801d8436 0x14cc00c83b90051 0x5ec0c8804f08c2)) (q (w 0x17c14c800d0cba 0xfc0a885070346 0x10c00b8265098a 0x127c10d8761003a) (w 0x143415280198a1a 0x1d740538088803b 0x16c16288cf010a 0x64286876108be))) (q (q (w 0x1dc030801d005a 0x127c00d813d0416 0x70c00940298436 0x86c24f850d05da) (w 0x18409e801d0032 0x184439087b08027 0x86c3b0801b0052 0x144030850d093e)) (q (w 0x1dc11c801d0026 0x86c24f813d0416 0x16143a2804a8027 0x26c02988df0662) (w 0x16b4104823900ae 0xc2413a84750992 0x27c0fb80f50082 0x68428387b1056e)))))) (q (q (q (q (q (w 0x643b080550356 0x14840a381410002 0x86c286849f0026 0x58a00dc01d005a) (w 0x952014c21b093e 0x18ec2a683310896 0x191438a8549001e 0x3d43c184fd0052)) (q (w 0x71c38e87170f62 0x1434028800d04ea 0x50400c821b0002 0x742018013028e) (w 0xbdc319400f8036 0x6e225802b0bba 0x1a6a014c0950d91 0x12400e40418056))) (q (q (w 0xa400d80408087 0x1e4021805301d6 0x6dc093803701ba 0x974158808b01ea) (w 0xc240d381f70412 0x148400c8761001e 0x51c10d850d093e 0x1a32007c01d0026)) (q (w 0x17c434c868b010e 0x22c06e80790056 0x97402980eb01ea 0xb1426681a70412) (w 0x6419b82ed03ee 0x1484007845f00b6 0x1434016849f0026 0x18ea00dc01d0436)))) (q (q (q (w 0xcdc0a3801b0056 0xb424f8013001e 0xb12007c01d0a1a 0x15740534013899a) (w 0xec46983850892 0x117c0b8868b059e 0x57c1948091058a 0x1d1439282ef0d2a)) (q (w 0x16142c3801500d6 0x127c3468179079a 0x4400780090436 0x1a6c34b850d0296) (w 0x402c86930032 0x1b405140158c2e 0xd5200dc44b07ee 0xbbc044804d02c2))) (q (q (w 0x2bc1c78067085a 0x16cc2d485230eca 0xac40db878d0c66 0xf5c30080c704e2) (w 0xbb434c83ff0036 0x3c10d849f0992 0x14340a580110002 0x6434d844b0d26)) (q (w 0x1074092401b8d2e 0xe3c3a282890b52 0x428683b50c9e 0x30c30040298436) (w 0xe9c1e583d7078a 0x944388586805b 0xa4177802d07ee 0x4c34a844b0036))))) (q (q (q (q (w 0x177430b8059002a 0x4401586970d36 0x1434029814b01d6 0x6410d849f0002) (w 0x46019800f0006 0x1b6420c831d0fed 0x2ac144841d047a 0x6dc268811f0b5a)) (q (w 0x3404f808300e2 0x9c38e83370282 0x1d8400e816d000a 0x114000800f0032) (w 0x5c2908485007e 0x86c286849f0022 0x5440fb81668003 0x14843ec81a30342))) (q (q (w 0xa92001c0030ec2 0xc09e805d0e0a 0x407a825d056e 0x143424f821b0ec2) (w 0x600780090032 0x4449806f0079 0x40034003800e 0x64c2a54005807a)) (q (w 0x263a081990fba 0xbc004837d02b9 0x26401884a10916 0x13e41f7846b000a) (w 0x2423c80028013 0x25c124400d8062 0x1c3400684ff02d6 0x3600484030012)))) (q (q (q (w 0x1c007c0011125 0x37a006c00d0023 0x20da009c4a1072e 0x122c3ee8013069e) (w 0x24206803109f2 0xf40048403001a 0xa004c0070002 0xe0048031091e)) (q (w 0x16ba004c7010015 0xdcc365400b84be 0x40548682801b 0x7c2894013800e) (w 0x40b78039107e 0x1314039810a802b 0x142c13282b10382 0x142c2458080802f))) (q (q (w 0xba00cc265089e 0x5943d3819900fa 0x5c13282bf0032 0x2c248851e802f) (w 0x5c0e481c7013a 0x2e13284c50a16 0x1ddc13284c50029 0x2c13284c51162)) (q (w 0x72404e84950a16 0x2c00080930a16 0x540b28062802b 0x1cc2005c0010016) (w 0x1fa005c00b0002 0x20c403d401584e6 0x23940058451093a 0x89409d84c5002a)))))))) (q (q (q (q (w 0x5e1a98012802b 0x4a00cc4c90025 0x84009401b8f16 0x7e2358394803b) (w 0x4a010c1990025 0x1a400940238046 0x9e0178012804b 0x4a001c0030025)) (q (w 0x1eb400940098012 0x2e00580068027 0x1c132808f003d 0x2c01e401f898a) (w 0x5c013400b8022 0xbfc2014011800a 0x19ec41880250022 0xb9c0094027803a))) (q (q (w 0x9c31c8075071a 0x6401283c3008e 0x3600b8003001a 0x19ec00683d90009) (w 0xa3430a400d8736 0x1d431c80350cd6 0xc0068013003a 0x244484003802e)) (q (w 0xc1430a82930c9a 0x3400e80030036 0x7a001c0110806 0x40078005002a) (w 0x82004c0010e62 0x2c13280030046 0x2400080050152 0x380011126)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h72 h79 h97 h103 h112 h115 h120 h124
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1375,Z2513,Z3945⟩,⟨Z471,(R u63 (R u31 Z1557 31) 63),Z2961,(R Z4046 u120 120)⟩,⟨Z783,Z1887,(R u127 Z3257 127),Z783⟩,⟨(R u18 Z1087 18),Z2203,Z3741,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z129 65),(R u124 Z1430 124),Z2654,(R Z3971 u79 79)⟩,⟨(R Z560 u79 79),Z1644,(R u127 Z3056 127),Z4068⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),Z1955,Z3397,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨Z1161,(R u124 Z2265 124),Z3805,Z1161⟩⟩,⟨⟨(R u65 Z232 65),Z1491,Z2749,(R Z3994 u103 103)⟩,⟨Z650,(R u34 (R Z1729 u2 2) 34),(R u127 Z3152 127),(R (R Z4110 u103 103) u120 120)⟩,⟨Z948,Z2065,Z3603,Z948⟩,⟨Z1201,Z2323,Z3861,Z1201⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1528,(R (R (R Z2855 u103 103) u115 115) u120 120),(R Z4028 u115 115)⟩,⟨Z711,Z1799,Z3219,(R Z4153 u115 115)⟩,⟨Z1023,(R u34 Z2126 34),Z3683,Z1023⟩,⟨Z1285,Z2365,(R (R Z3906 u72 72) u103 103),Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1390 u95 95),(R u34 (R u18 Z2551 18) 34),(R Z3952 u112 112)⟩,⟨(R Z510 u66 66),(R u63 (R u31 Z1566 31) 63),Z2972,(R Z4053 u103 103)⟩,⟨Z787,(R (R Z1901 u97 97) u103 103),(R u127 (R u124 Z3291 124) 127),Z787⟩,⟨(R u82 Z1107 82),Z2220,Z3760,(R u82 Z1107 82)⟩⟩,⟨⟨Z159,(R u124 Z1439 124),Z2700,(R (R Z3975 u79 79) u115 115)⟩,⟨Z597,Z1649,(R u124 Z3111 124),Z4072⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1983 u47 47) u55 55),Z3462,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1171,(R (R Z2297 u47 47) u61 61),Z3826,Z1171⟩⟩,⟨⟨(R u65 Z239 65),(R Z1495 u95 95),Z2753,(R Z4010 u120 120)⟩,⟨Z654,(R u98 Z1740 98),(R u127 Z3162 127),Z4119⟩,⟨(R Z966 u115 115),Z2077,Z3620,(R Z966 u115 115)⟩,⟨Z1213,Z2328,Z3874,Z1213⟩⟩,⟨⟨Z378,Z1533,(R (R Z2884 u55 55) u64 64),Z4033⟩,⟨Z720,(R u98 Z1828 98),Z3223,(R Z4162 u120 120)⟩,⟨Z1057,(R u98 Z2151 98),Z3703,Z1057⟩,⟨(R u82 Z1316 82),(R Z2377 u112 112),Z3918,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1421,(R u98 (R u82 Z2586 82) 98),(R Z3962 u79 79)⟩,⟨Z533,(R u63 (R u31 Z1572 31) 63),Z2998,Z4058⟩,⟨Z792,(R u34 Z1922 34),Z3319,Z792⟩,⟨(R u82 Z1115 82),Z2230,Z3773,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z200 1),(R u31 Z1458 31),(R (R Z2726 u55 55) u61 61),(R Z3980 u79 79)⟩,⟨Z614,(R Z1654 u95 95),(R u124 Z3117 124),Z4076⟩,⟨(R u82 Z901 82),Z2019,Z3489,(R u82 Z901 82)⟩,⟨(R Z1179 u95 95),Z2303,Z3831,(R Z1179 u95 95)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1500,Z2787,Z4019⟩,⟨Z671,Z1751,(R u127 Z3166 127),(R Z4129 u120 120)⟩,⟨(R u82 Z997 82),Z2096,Z3639,(R u82 Z997 82)⟩,⟨Z1264,Z2339,Z3879,Z1264⟩⟩,⟨⟨(R u65 Z437 65),Z1538,(R (R Z2935 u59 59) u61 61),(R Z4038 u103 103)⟩,⟨(R u31 Z741 31),Z1855,Z3227,(R u31 Z741 31)⟩,⟨Z1065,(R u98 Z2161 98),Z3719,Z1065⟩,⟨(R u82 Z1325 82),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3924,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1426,(R (R Z2619 u55 55) u59 59),(R Z3966 u79 79)⟩,⟨Z548,(R u31 Z1614 31),Z3016,Z4062⟩,⟨Z796,(R u98 Z1938 98),Z3339,Z796⟩,⟨Z1129,Z2253,Z3791,Z1129⟩⟩,⟨⟨(R u65 Z221 65),Z1481,Z2739,Z3984⟩,⟨Z622,(R u34 (R u1 Z1663 1) 34),(R u124 Z3121 124),(R Z4106 u103 103)⟩,⟨(R u82 Z910 82),Z2031,Z3524,(R u82 Z910 82)⟩,⟨Z1192,Z2311,Z3837,Z1192⟩⟩,⟨⟨Z309,Z1519,(R Z2801 u120 120),Z4024⟩,⟨Z701,Z1765,(R (R Z3198 u61 61) u64 64),(R Z4140 u112 112)⟩,⟨(R u82 Z1009 82),(R Z2114 u97 97),Z3661,(R u82 Z1009 82)⟩,⟨Z1274,Z2361,(R Z3900 u72 72),Z1274⟩⟩,⟨⟨(R u65 Z447 65),Z1542,Z2947,Z4042⟩,⟨Z779,Z1868,(R u127 Z3251 127),Z779⟩,⟨Z1076,(R (R Z2195 u47 47) u59 59),Z3735,Z1076⟩,⟨Z1341,(R (R Z2460 u47 47) u64 64),(R Z3940 u79 79),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,(R (R Z2537 u97 97) u115 115),Z3946⟩,⟨Z472,(R u63 (R u31 Z1560 31) 63),Z2964,Z4047⟩,⟨Z784,Z1888,(R u127 Z3258 127),Z784⟩,⟨(R u18 Z1089 18),Z2209,Z3756,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1432,(R Z2671 u60 60),(R (R Z3972 u79 79) u112 112)⟩,⟨Z565,Z1646,(R u127 Z3057 127),Z4069⟩,⟨(R u18 (R u1 Z836 1) 18),Z1959,Z3399,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1162,(R u124 Z2269 124),Z3806,Z1162⟩⟩,⟨⟨(R u65 Z233 65),Z1492,Z2750,Z3998⟩,⟨Z651,(R u98 Z1735 98),(R u127 Z3153 127),(R Z4111 u103 103)⟩,⟨Z949,Z2067,Z3609,Z949⟩,⟨Z1202,Z2325,Z3866,Z1202⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1529,(R (R Z2880 u55 55) u64 64),Z4029⟩,⟨Z713,(R u34 Z1802 34),Z3220,(R (R Z4154 u115 115) u120 120)⟩,⟨Z1044,Z2140,Z3684,Z1044⟩,⟨Z1286,Z2374,(R (R Z3909 u72 72) u112 112),Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1392 u95 95),(R u34 (R u18 Z2557 18) 34),(R Z3957 u120 120)⟩,⟨Z512,(R u63 (R u31 Z1568 31) 63),(R u124 Z2992 124),Z4054⟩,⟨Z789,Z1905,(R u127 Z3294 127),Z789⟩,⟨(R u82 Z1108 82),Z2221,Z3761,(R u82 Z1108 82)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1441,(R (R Z2721 u55 55) u61 61),(R Z3976 u79 79)⟩,⟨Z598,Z1651,(R u124 Z3113 124),(R Z4073 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1984 u47 47) u55 55),Z3464,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1174,(R (R Z2299 u47 47) u61 61),Z3827,Z1174⟩⟩,⟨⟨Z244,(R Z1496 u95 95),Z2755,Z4016⟩,⟨Z663,(R u98 Z1742 98),(R u127 Z3163 127),Z4121⟩,⟨(R Z967 u115 115),Z2080,Z3632,(R Z967 u115 115)⟩,⟨(R (R Z1231 u72 72) u120 120),Z2329,Z3875,(R (R Z1231 u72 72) u120 120)⟩⟩,⟨⟨Z406,Z1534,Z2912,Z4034⟩,⟨Z722,(R u98 Z1839 98),Z3224,(R Z4164 u120 120)⟩,⟨Z1058,(R u98 Z2154 98),Z3708,Z1058⟩,⟨(R u82 Z1319 82),(R Z2378 u112 112),(R Z3919 u79 79),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1423,(R u98 (R u82 Z2587 82) 98),(R Z3963 u79 79)⟩,⟨Z541,(R u63 (R u31 Z1573 31) 63),(R u124 Z3003 124),(R Z4059 u115 115)⟩,⟨Z793,(R u34 Z1924 34),Z3325,Z793⟩,⟨(R u82 Z1120 82),Z2236,Z3784,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1478,Z2729,Z3981⟩,⟨Z615,(R Z1655 u95 95),(R u124 Z3118 124),Z4078⟩,⟨(R u82 Z902 82),Z2020,Z3491,(R u82 Z902 82)⟩,⟨(R Z1180 u95 95),Z2306,Z3832,(R Z1180 u95 95)⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1504,Z2788,Z4020⟩,⟨Z692,Z1752,Z3177,Z4132⟩,⟨(R u82 Z998 82),Z2102,Z3641,(R u82 Z998 82)⟩,⟨Z1265,Z2342,Z3881,Z1265⟩⟩,⟨⟨(R u65 Z440 65),Z1539,(R (R Z2938 u59 59) u61 61),Z4039⟩,⟨(R Z746 u47 47),Z1860,(R u127 Z3248 127),(R Z746 u47 47)⟩,⟨Z1069,Z2170,Z3721,Z1069⟩,⟨(R u82 Z1329 82),(R (R Z2456 u47 47) u64 64),Z3925,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u124 Z1427 124),(R (R Z2620 u55 55) u59 59),(R Z3967 u79 79)⟩,⟨Z554,Z1620,(R u127 (R u124 Z3045 124) 127),Z4064⟩,⟨Z797,(R u98 Z1948 98),Z3341,Z797⟩,⟨(R u31 Z1140 31),(R u124 Z2257 124),Z3800,(R u31 Z1140 31)⟩⟩,⟨⟨(R u65 Z226 65),Z1482,Z2742,Z3986⟩,⟨Z625,(R u34 (R u1 Z1666 1) 34),(R u124 Z3122 124),(R Z4107 u103 103)⟩,⟨(R u82 Z914 82),(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z3525,(R u82 Z914 82)⟩,⟨Z1197,Z2313,Z3839,Z1197⟩⟩,⟨⟨Z310,Z1520,(R Z2802 u120 120),(R Z4025 u112 112)⟩,⟨Z704,Z1768,(R (R Z3199 u61 61) u64 64),(R Z4146 u120 120)⟩,⟨(R u82 Z1010 82),(R Z2115 u97 97),Z3668,(R u82 Z1010 82)⟩,⟨Z1277,Z2362,(R Z3901 u72 72),Z1277⟩⟩,⟨⟨(R u65 Z449 65),Z1548,Z2948,Z4043⟩,⟨Z780,Z1874,(R u127 Z3253 127),Z780⟩,⟨(R u18 Z1077 18),(R (R Z2196 u47 47) u59 59),Z3737,(R u18 Z1077 18)⟩,⟨Z1369,(R Z2461 u64 64),Z3942,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1388 u95 95),(R (R Z2538 u97 97) u115 115),(R Z3949 u103 103)⟩,⟨Z497,(R u63 (R u31 Z1562 31) 63),Z2965,Z4049⟩,⟨Z785,Z1898,(R u127 Z3260 127),Z785⟩,⟨(R u18 Z1093 18),Z2217,Z3758,(R u18 Z1093 18)⟩⟩,⟨⟨Z139,(R u124 Z1433 124),(R u124 Z2693 124),(R Z3973 u79 79)⟩,⟨Z592,Z1647,(R u127 Z3063 127),(R Z4070 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1979 u47 47) u55 55),Z3424,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1165,(R Z2271 u112 112),Z3808,Z1165⟩⟩,⟨⟨(R u65 Z237 65),Z1493,Z2751,(R Z4000 u112 112)⟩,⟨Z652,(R u98 Z1736 98),(R u127 Z3154 127),(R Z4113 u103 103)⟩,⟨Z951,Z2070,Z3613,Z951⟩,⟨Z1203,Z2326,Z3868,Z1203⟩⟩,⟨⟨Z359,Z1530,(R (R Z2881 u55 55) u64 64),(R Z4030 u120 120)⟩,⟨Z717,Z1824,Z3221,(R Z4158 u120 120)⟩,⟨Z1051,(R u98 Z2145 98),Z3686,Z1051⟩,⟨Z1288,Z2375,(R (R Z3914 u72 72) u120 120),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1393 u95 95),(R u98 (R u82 Z2577 82) 98),Z3960⟩,⟨Z519,(R u63 (R u31 Z1569 31) 63),(R u124 Z2994 124),Z4055⟩,⟨Z790,(R u34 Z1910 34),(R u127 (R u124 Z3297 124) 127),Z790⟩,⟨(R u82 Z1109 82),Z2222,Z3762,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),Z1447,(R (R Z2722 u55 55) u61 61),(R (R Z3977 u79 79) u120 120)⟩,⟨Z604,Z1652,(R u124 Z3114 124),Z4074⟩,⟨(R u82 (R u65 Z866 65) 82),Z2014,Z3467,(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2300 u47 47) u61 61),Z3829,(R Z1176 u95 95)⟩⟩,⟨⟨Z247,(R Z1497 u95 95),Z2767,Z4017⟩,⟨Z664,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 Z3164 127),(R Z4124 u112 112)⟩,⟨Z970,Z2083,Z3633,Z970⟩,⟨Z1235,Z2332,Z3877,Z1235⟩⟩,⟨⟨(R u1 Z424 1),Z1535,(R (R Z2933 u59 59) u61 61),Z4035⟩,⟨(R u31 Z736 31),(R u98 Z1841 98),Z3225,(R u31 Z736 31)⟩,⟨Z1063,(R u98 Z2157 98),Z3716,Z1063⟩,⟨(R u82 Z1322 82),(R Z2379 u112 112),Z3922,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u124 Z1424 124),(R (R Z2615 u55 55) u59 59),(R Z3964 u79 79)⟩,⟨Z546,(R u31 Z1574 31),(R u124 Z3004 124),Z4060⟩,⟨Z794,(R u98 Z1936 98),Z3328,Z794⟩,⟨(R u82 Z1121 82),Z2241,Z3786,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1479,Z2730,Z3982⟩,⟨Z617,(R Z1656 u95 95),(R u124 Z3119 124),(R Z4104 u103 103)⟩,⟨(R u82 Z906 82),Z2021,Z3496,(R u82 Z906 82)⟩,⟨(R Z1181 u95 95),Z2307,Z3833,(R Z1181 u95 95)⟩⟩,⟨⟨Z300,Z1510,Z2789,(R Z4022 u103 103)⟩,⟨Z694,Z1763,Z3195,(R Z4136 u112 112)⟩,⟨(R u82 Z1000 82),Z2106,Z3644,(R u82 Z1000 82)⟩,⟨Z1268,Z2343,(R Z3895 u72 72),Z1268⟩⟩,⟨⟨(R u65 Z443 65),Z1540,Z2945,Z4040⟩,⟨Z777,Z1866,(R u127 Z3249 127),Z777⟩,⟨Z1072,(R (R Z2191 u47 47) u59 59),Z3722,Z1072⟩,⟨(R u82 Z1331 82),(R (R Z2458 u47 47) u64 64),(R Z3931 u112 112),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1428,Z2647,(R (R Z3969 u79 79) u103 103)⟩,⟨Z558,(R Z1632 u64 64),(R u127 (R u124 Z3050 124) 127),Z4065⟩,⟨Z815,(R u98 Z1949 98),Z3378,Z815⟩,⟨Z1156,Z2258,Z3801,Z1156⟩⟩,⟨⟨(R u65 Z227 65),Z1483,Z2747,Z3987⟩,⟨Z627,(R u34 (R u1 Z1668 1) 34),(R u124 Z3123 124),(R (R Z4108 u103 103) u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z3546,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1198,Z2317,Z3840,Z1198⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1521,(R Z2805 u120 120),Z4026⟩,⟨Z706,Z1781,(R (R Z3200 u61 61) u64 64),Z4148⟩,⟨(R u82 Z1011 82),Z2117,Z3680,(R u82 Z1011 82)⟩,⟨Z1280,Z2363,(R Z3902 u72 72),Z1280⟩⟩,⟨⟨(R u65 Z450 65),Z1551,Z2959,(R Z4044 u115 115)⟩,⟨Z781,Z1877,(R u127 Z3254 127),Z781⟩,⟨(R u18 Z1082 18),Z2197,Z3738,(R u18 Z1082 18)⟩,⟨Z1370,Z2488,Z3943,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1389 u95 95),(R Z2539 u97 97),Z3951⟩,⟨(R Z509 u66 66),(R u63 (R u31 Z1563 31) 63),Z2971,Z4050⟩,⟨Z786,(R (R Z1900 u97 97) u103 103),(R u127 (R Z3263 u95 95) 127),Z786⟩,⟨(R u82 Z1103 82),Z2219,Z3759,(R u82 Z1103 82)⟩⟩,⟨⟨Z146,(R u124 Z1438 124),(R (R Z2696 u115 115) u120 120),(R Z3974 u79 79)⟩,⟨Z594,Z1648,(R u124 Z3110 124),Z4071⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1982 u47 47) u55 55),Z3458,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1168,Z2276,Z3823,Z1168⟩⟩,⟨⟨(R u65 Z238 65),(R Z1494 u95 95),Z2752,Z4008⟩,⟨Z653,(R u98 Z1739 98),(R u127 Z3161 127),Z4114⟩,⟨Z960,Z2076,Z3619,Z960⟩,⟨Z1210,Z2327,Z3873,Z1210⟩⟩,⟨⟨Z377,Z1532,(R (R Z2883 u55 55) u64 64),Z4031⟩,⟨Z718,(R u98 Z1827 98),Z3222,Z4161⟩,⟨Z1052,(R u98 Z2148 98),Z3688,Z1052⟩,⟨(R u18 Z1306 18),(R Z2376 u112 112),(R Z3917 u72 72),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1394,(R u98 (R u82 Z2583 82) 98),(R Z3961 u79 79)⟩,⟨Z522,(R u63 (R u31 Z1571 31) 63),(R u124 Z2995 124),(R Z4056 u112 112)⟩,⟨Z791,(R u34 Z1912 34),Z3317,Z791⟩,⟨(R u82 Z1113 82),Z2223,Z3763,(R u82 Z1113 82)⟩⟩,⟨⟨Z194,(R u31 Z1448 31),(R (R Z2724 u55 55) u61 61),(R Z3978 u79 79)⟩,⟨Z611,(R Z1653 u95 95),(R u124 Z3116 124),(R Z4075 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2017,Z3488,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1177 u95 95),(R (R Z2302 u47 47) u61 61),Z3830,(R Z1177 u95 95)⟩⟩,⟨⟨(R Z270 u2 2),(R Z1499 u95 95),Z2768,Z4018⟩,⟨(R Z666 u79 79),Z1746,(R u127 Z3165 127),(R Z4127 u115 115)⟩,⟨(R u18 Z983 18),Z2086,Z3637,(R u18 Z983 18)⟩,⟨Z1262,Z2333,Z3878,Z1262⟩⟩,⟨⟨(R u1 Z426 1),Z1536,(R (R Z2934 u59 59) u61 61),Z4036⟩,⟨(R u31 Z738 31),Z1852,Z3226,(R u31 Z738 31)⟩,⟨Z1064,(R u98 Z2160 98),Z3718,Z1064⟩,⟨(R u82 Z1323 82),(R u127 Z2420 127),Z3923,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1425,(R (R Z2616 u55 55) u59 59),(R Z3965 u79 79)⟩,⟨Z547,Z1606,(R u124 Z3007 124),(R Z4061 u120 120)⟩,⟨Z795,(R u98 Z1937 98),Z3335,Z795⟩,⟨Z1126,(R u124 Z2252 124),Z3789,Z1126⟩⟩,⟨⟨(R u1 Z213 1),Z1480,Z2733,Z3983⟩,⟨Z618,(R Z1657 u95 95),(R u124 Z3120 124),(R (R Z4105 u103 103) u112 112)⟩,⟨(R u82 Z907 82),Z2028,Z3517,(R u82 Z907 82)⟩,⟨Z1182,Z2309,Z3835,Z1182⟩⟩,⟨⟨Z307,Z1516,Z2799,Z4023⟩,⟨Z695,Z1764,Z3197,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z1007 82),(R Z2112 u97 97),Z3656,(R u82 Z1007 82)⟩,⟨Z1273,Z2345,(R (R Z3897 u72 72) u79 79),Z1273⟩⟩,⟨⟨(R u65 Z446 65),Z1541,Z2946,(R Z4041 u112 112)⟩,⟨Z778,Z1867,(R u127 Z3250 127),Z778⟩,⟨Z1074,(R (R Z2193 u47 47) u59 59),Z3733,Z1074⟩,⟨(R u82 Z1332 82),(R (R Z2459 u47 47) u64 64),Z3935,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u124 Z1429 124),Z2653,(R Z3970 u79 79)⟩,⟨(R Z559 u79 79),Z1643,(R u127 (R u124 Z3051 124) 127),(R Z4067 u103 103)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),(R u98 Z1950 98),Z3392,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨Z1159,(R u124 Z2259 124),Z3803,Z1159⟩⟩,⟨⟨(R u65 Z231 65),Z1490,Z2748,Z3988⟩,⟨Z628,(R u34 (R u1 Z1669 1) 34),(R u127 Z3151 127),(R Z4109 u103 103)⟩,⟨Z917,Z2064,Z3601,Z917⟩,⟨Z1200,Z2320,Z3854,Z1200⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1527,(R u127 Z2847 127),Z4027⟩,⟨Z707,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z3201 u61 61) u64 64),Z4152⟩,⟨Z1021,(R u34 Z2125 34),Z3682,Z1021⟩,⟨Z1282,Z2364,(R Z3903 u72 72),Z1282⟩⟩,⟨⟨(R u65 Z452 65),Z1552,Z2960,Z4045⟩,⟨Z782,Z1886,(R u127 Z3255 127),Z782⟩,⟨(R u18 Z1083 18),Z2200,Z3739,(R u18 Z1083 18)⟩,⟨Z1371,Z2499,Z3944,Z1371⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
