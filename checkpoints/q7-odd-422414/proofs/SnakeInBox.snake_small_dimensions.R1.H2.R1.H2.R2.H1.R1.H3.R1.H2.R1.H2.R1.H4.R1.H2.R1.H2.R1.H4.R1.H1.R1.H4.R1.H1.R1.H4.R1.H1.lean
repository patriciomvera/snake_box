import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2576210 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1441187618913386528) (lf 3318163) (lf 141838208024582)) (node (lf 51131384569883) (lf 136354476007576) (lf 117658348077086) (lf 51131384569883)) (node (lf 15637749927) (lf 1958063) (lf 15637749927) (lf 15637749927)) (node (lf 12685090997) (lf 17248821441) (lf 12685090997) (lf 12685090997))) (node (node (lf 96217938927759) (lf 6241755149) (lf 3539313) (lf 96217938927759)) (node (lf 35736342749213) (lf 15101321431) (lf 131953610063926) (lf 35736342749213)) (node (lf 11879686285) (lf 16510779570) (lf 11879686285) (lf 11879686285)) (node (lf 35737953558581) (lf 3359007) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 12080873621) (lf 53331750363153) (lf 105562780467216) (lf 12080873621)) (node (lf 106113677910173) (lf 9445746397715736690848) (lf 123159127523406) (lf 106113677910173)) (node (lf 35737416622097) (lf 1693419988130267192) (lf 35737416622097) (lf 35737416622097)) (node (lf 136902151184537) (lf 3326259) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 84628054252200188107210760) (lf 135254427492502) (lf 126454038577176) (lf 84628054252200188107210760)) (node (lf 160532187676712) (lf 16040960171) (lf 160532187676712) (lf 160532187676712)) (node (lf 7084346957107568115856) (lf 140753327849660) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12953559197) (lf 3195205) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 11275468937) (lf 9445602264933595480224) (lf 3490145) (lf 11275468937)) (node (lf 10551681742394114621454) (lf 761883) (lf 136350046027806) (lf 10551681742394114621454)) (node (lf 15637749897) (lf 1974385) (lf 15637749897) (lf 15637749897)) (node (lf 1499191) (lf 3326211) (lf 1499191) (lf 1499191))) (node (node (lf 1187857) (lf 1504245711217672206) (lf 3424633) (lf 1187857)) (node (lf 53328528793625) (lf 14967038111) (lf 117660629778496) (lf 53328528793625)) (node (lf 11142049619144025096206) (lf 204517015191604) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 66524279136281) (lf 3522847) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 47832447000599) (lf 132506252353681) (lf 123154966773776) (lf 47832447000599)) (node (lf 106113677910161) (lf 1612345848116068390) (lf 123159664394326) (lf 106113677910161)) (node (lf 35737416572945) (lf 9445854497302812360920) (lf 35737416572945) (lf 35737416572945)) (node (lf 12685041835) (lf 3506487) (lf 12685041835) (lf 12685041835))) (node (node (lf 7969822190145161576596) (lf 66526426882133) (lf 100066027552796) (lf 7969822190145161576596)) (node (lf 12081004712) (lf 1933482) (lf 12081004712) (lf 12081004712)) (node (lf 1466419) (lf 2023647) (lf 1466419) (lf 1466419)) (node (lf 1548445) (lf 3211591) (lf 1548445) (lf 1548445)))) (node (node (node (lf 25840603766799) (lf 56630687948871) (lf 3359079) (lf 25840603766799)) (node (lf 1288046537603203086) (lf 1810525) (lf 123156980039726) (lf 1288046537603203086)) (node (lf 1433771) (lf 1657386792259289136) (lf 1433771) (lf 1433771)) (node (lf 1396146674501828630) (lf 3514795) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 7674638256168252850316) (lf 1712209) (lf 3187075) (lf 7674638256168252850316)) (node (lf 35736342732825) (lf 1585320401323098192) (lf 136352327729216) (lf 35736342732825)) (node (lf 1360112928808026126) (lf 2040055) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 94300641405253634983526424) (lf 3309861) (lf 94300641405253634983526424) (lf 94300641405253634983526424))) (node (node (lf 30238650327047) (lf 7852433429) (lf 85772107743256) (lf 30238650327047)) (node (lf 106113677893785) (lf 1108016365787996326) (lf 126458870415456) (lf 106113677893785)) (node (lf 106114751783081) (lf 17248985309) (lf 106114751783081) (lf 106114751783081)) (node (lf 104466222497946) (lf 3350935) (lf 104466222497946) (lf 104466222497946))) (node (node (lf 17044376608787) (lf 66526426882121) (lf 117658213859356) (lf 17044376608787)) (node (lf 100067236446375) (lf 1941677) (lf 100067236446375) (lf 100067236446375)) (node (lf 4094074931) (lf 1153056760510791870) (lf 4094074931) (lf 4094074931)) (node (lf 1581247) (lf 3490127) (lf 1581247) (lf 1581247)))) (node (node (node (lf 43433863536651) (lf 7047159881) (lf 3285391) (lf 43433863536651)) (node (lf 8191210140627843104910) (lf 53332555767837) (lf 113261912113206) (lf 8191210140627843104910)) (node (lf 11879686315) (lf 9445818464106941382832) (lf 11879686315) (lf 11879686315)) (node (lf 9076653869361651925142) (lf 3178773) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 3422773267) (lf 53331750412305) (lf 85771570872336) (lf 3422773267)) (node (lf 53330676293661) (lf 123710025212121) (lf 1884262) (lf 53330676293661)) (node (lf 8781505959783715618958) (lf 16577650871) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115288703129) (lf 3457327) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 100066162573463) (lf 1540279456911474710) (lf 1245208) (lf 100066162573463)) (node (lf 123708011454617) (lf 66527500755017) (lf 136354877866086) (lf 123708011454617)) (node (lf 106114751733905) (lf 15906611389) (lf 106114751733905) (lf 106114751733905)) (node (lf 35738221912093) (lf 3506497) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 2080595979) (lf 66526963769369) (lf 100066161770526) (lf 2080595979)) (node (lf 3825541129) (lf 16175194319) (lf 3825541129) (lf 3825541129)) (node (lf 7852236853) (lf 2105537) (lf 7852236853) (lf 7852236853)) (node (lf 1564831) (lf 3473751) (lf 1564831) (lf 1564831))))) (node (node (node (node (lf 4764803079) (lf 1441187618644951072) (lf 3375457) (lf 4764803079)) (node (lf 121506840682651) (lf 761939) (lf 123155906297886) (lf 121506840682651)) (node (lf 12416589993) (lf 16040911055) (lf 12416589993) (lf 12416589993)) (node (lf 12416622741) (lf 3162371) (lf 12416622741) (lf 12416622741))) (node (node (lf 113811198828687) (lf 1695823) (lf 3309941) (lf 113811198828687)) (node (lf 53328528793629) (lf 15101321423) (lf 136351656640566) (lf 53328528793629)) (node (lf 15906250925) (lf 1999026) (lf 15906250925) (lf 15906250925)) (node (lf 35737953558569) (lf 3440927) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 1237015) (lf 62128917192721) (lf 1179664) (lf 1237015)) (node (lf 123705863954589) (lf 9445746396616225063072) (lf 126457662455886) (lf 123705863954589)) (node (lf 62126769446959) (lf 1693419988130136120) (lf 62126769446959) (lf 62126769446959)) (node (lf 136901614182553) (lf 3359031) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 119309428007063) (lf 135254830145686) (lf 131951596797976) (lf 119309428007063)) (node (lf 1417385) (lf 1949932) (lf 1417385) (lf 1417385)) (node (lf 8855234388183685070992) (lf 2105583) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1581245) (lf 3293509) (lf 1581245) (lf 1581245)))) (node (node (node (lf 2885804043) (lf 9445602264933327044768) (lf 3514795) (lf 2885804043)) (node (lf 1288047087694594070) (lf 680011) (lf 100067235512366) (lf 1288047087694594070)) (node (lf 1400875) (lf 1657386792527921232) (lf 1400875) (lf 1400875)) (node (lf 31339772796967) (lf 3350935) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 82209907429036952849072140) (lf 130856783577295) (lf 3449251) (lf 82209907429036952849072140)) (node (lf 35736342749201) (lf 14966972575) (lf 123158187999296) (lf 35736342749201)) (node (lf 1360113478899417126) (lf 2040053) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 66524816023605) (lf 3178789) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 30238650327059) (lf 5839167571) (lf 126453501706256) (lf 30238650327059)) (node (lf 123705863954577) (lf 1612345298024710182) (lf 126458199326806) (lf 123705863954577)) (node (lf 62126769446953) (lf 9445854497302812360888) (lf 62126769446953) (lf 62126769446953)) (node (lf 12013887643) (lf 3522871) (lf 12013887643) (lf 12013887643))) (node (node (lf 7969822190145161576584) (lf 53332287348809) (lf 105563585773596) (lf 7969822190145161576584)) (node (lf 1368103) (lf 1949866) (lf 1368103) (lf 1368103)) (node (lf 168228769128466) (lf 1958111) (lf 168228769128466) (lf 168228769128466)) (node (lf 12953559221) (lf 3359055) (lf 12953559221) (lf 12953559221)))) (node (node (node (lf 43432789811215) (lf 12027736546106405347334) (lf 3457383) (lf 43432789811215)) (node (lf 88521357615247) (lf 6510321749) (lf 131953073193006) (lf 88521357615247)) (node (lf 4094009387) (lf 9445818464107210014928) (lf 4094009387) (lf 4094009387)) (node (lf 1396146674501730326) (lf 3547567) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 7674638256168252850312) (lf 53331750412365) (lf 3219847) (lf 7674638256168252850312)) (node (lf 53328528777241) (lf 1585320401323098144) (lf 1687630) (lf 53328528777241)) (node (lf 97318524477583) (lf 2023655) (lf 97318524477583) (lf 97318524477583)) (node (lf 101717107974297) (lf 3326245) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 47832447049751) (lf 1761367) (lf 86871619387416) (lf 47832447049751)) (node (lf 106113677893777) (lf 135255904018598) (lf 131956428636256) (lf 106113677893777)) (node (lf 106114751766673) (lf 16443613405) (lf 106114751766673) (lf 106114751766673)) (node (lf 104465551409306) (lf 3375425) (lf 104465551409306) (lf 104465551409306))) (node (node (lf 17044376608779) (lf 66526426882073) (lf 123155772080156) (lf 17044376608779)) (node (lf 3288670247) (lf 16175177901) (lf 3288670247) (lf 3288670247)) (node (lf 3557187605) (lf 2105593) (lf 3557187605) (lf 3557187605)) (node (lf 12953575583) (lf 3539279) (lf 12953575583) (lf 12953575583)))) (node (node (node (lf 25840603750407) (lf 5973286921) (lf 3375473) (lf 25840603750407)) (node (lf 1318945) (lf 53332555702301) (lf 117659958689846) (lf 1318945)) (node (lf 12684992683) (lf 16577896627) (lf 12684992683) (lf 12684992683)) (node (lf 9076653869361651826838) (lf 3375385) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 5570453523) (lf 62127843434513) (lf 86871082516496) (lf 5570453523)) (node (lf 53330676293657) (lf 123710025212113) (lf 1966192) (lf 53330676293657)) (node (lf 1450033) (lf 2039929) (lf 1450033) (lf 1450033)) (node (lf 136901614280857) (lf 3506479) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 117659959279767) (lf 1540279456911376406) (lf 113259898847256) (lf 117659959279767)) (node (lf 123708011454609) (lf 13282160193960348811304) (lf 136355548954736) (lf 123708011454609)) (node (lf 132504104607913) (lf 140753864851676) (lf 132504104607913) (lf 132504104607913)) (node (lf 1423171020843745308) (lf 3522881) (lf 1423171020843745308) (lf 1423171020843745308))) (node (node (lf 10671595675) (lf 103972048106303450790821912) (lf 105563719991326) (lf 10671595675)) (node (lf 11879653543) (lf 16175194287) (lf 11879653543) (lf 11879653543)) (node (lf 7852171285) (lf 17249018081) (lf 7852171285) (lf 7852171285)) (node (lf 35738222010417) (lf 3490135) (lf 35738222010417) (lf 35738222010417))))) (node (node (node (node (lf 40133852274697) (lf 9445602264933595545776) (lf 3440993) (lf 40133852274697)) (node (lf 8117414157133615939732) (lf 761931) (lf 126454441230366) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 16040911023) (lf 15637815465) (lf 15637815465)) (node (lf 16443187381) (lf 3187075) (lf 16443187381) (lf 16443187381))) (node (node (lf 113260302041231) (lf 1504246261309063182) (lf 3342709) (lf 113260302041231)) (node (lf 18144022437905) (lf 15101321375) (lf 1572928) (lf 18144022437905)) (node (lf 15906218125) (lf 2015410) (lf 15906218125) (lf 15906218125)) (node (lf 35737953558553) (lf 3473695) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 30238650343447) (lf 132506252353743) (lf 113259361976336) (lf 30238650343447)) (node (lf 88521357598865) (lf 2900067) (lf 131955220676686) (lf 88521357598865)) (node (lf 62125695688721) (lf 13872496542763149099064) (lf 62125695688721) (lf 62125695688721)) (node (lf 9150449853405433594024) (lf 3424567) (lf 9150449853405433594024) (lf 9150449853405433594024))) (node (node (lf 6789122479188201341064) (lf 1777753) (lf 136349643374616) (lf 6789122479188201341064)) (node (lf 1482921) (lf 15973843114) (lf 1482921) (lf 1482921)) (node (lf 8855301943827497320592) (lf 2105567) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1548469) (lf 3342661) (lf 1548469) (lf 1548469)))) (node (node (node (lf 11544002701) (lf 178126521466952) (lf 3539297) (lf 11544002701)) (node (lf 1288047087694594062) (lf 679963) (lf 105564793733166) (lf 1288047087694594062)) (node (lf 11745468587) (lf 1657386792527921200) (lf 11745468587) (lf 11745468587)) (node (lf 31339772698647) (lf 3449251) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 82209907429036952849072136) (lf 1071978771065200782) (lf 3506553) (lf 82209907429036952849072136)) (node (lf 53328528793617) (lf 1008928926440472734) (lf 126456722931776) (lf 53328528793617)) (node (lf 1360113478899417102) (lf 2007221) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 66524816023593) (lf 3195173) (lf 66524816023593) (lf 66524816023593))) (node (node (lf 47830836371475) (lf 5839151123) (lf 131951059927056) (lf 47830836371475)) (node (lf 123708011454623) (lf 135255904026855) (lf 131955757547606) (lf 123708011454623)) (node (lf 62126769446929) (lf 9445854497302812229816) (lf 62126769446929) (lf 62126769446929)) (node (lf 104466222563498) (lf 3211577) (lf 104466222563498) (lf 104466222563498))) (node (node (lf 7969822190145161560200) (lf 66526963769431) (lf 1277980) (lf 7969822190145161560200)) (node (lf 30239724199943) (lf 1941613) (lf 30239724199943) (lf 30239724199943)) (node (lf 1482931) (lf 1958079) (lf 1482931) (lf 1482931)) (node (lf 12953559213) (lf 3440975) (lf 12953559213) (lf 12953559213)))) (node (node (node (lf 43433863553039) (lf 5973286983) (lf 3539303) (lf 43433863553039)) (node (lf 122606352326811) (lf 6510321741) (lf 105565330604086) (lf 122606352326811)) (node (lf 4094042157) (lf 9445818464107210014896) (lf 4094042157) (lf 4094042157)) (node (lf 1396146124410372118) (lf 3383707) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 7674638256168252833928) (lf 53331750412361) (lf 3383707) (lf 7674638256168252833928)) (node (lf 35736342732817) (lf 1585320401323032608) (lf 1753174) (lf 35736342732817)) (node (lf 8781505959783715651750) (lf 2023639) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101717107875993) (lf 3359023) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 100615985504407) (lf 47834326425623) (lf 100065759117336) (lf 100615985504407)) (node (lf 123708011454621) (lf 1908841) (lf 136354475212896) (lf 123708011454621)) (node (lf 132504104607917) (lf 16443613373) (lf 132504104607917) (lf 132504104607917)) (node (lf 1548349) (lf 3440961) (lf 1548349) (lf 1548349))) (node (node (lf 2080612379) (lf 66526963769429) (lf 131951865233436) (lf 2080612379)) (node (lf 3825541159) (lf 1974511) (lf 3825541159) (lf 3825541159)) (node (lf 7852171315) (lf 2105585) (lf 7852171315) (lf 7852171315)) (node (lf 1564855) (lf 3359063) (lf 1564855) (lf 1564855)))) (node (node (node (lf 43433863536647) (lf 5436448843) (lf 3457393) (lf 43433863536647)) (node (lf 18144022470681) (lf 15101304989) (lf 123157516910646) (lf 18144022470681)) (node (lf 15906218155) (lf 2015476) (lf 15906218155) (lf 15906218155)) (node (lf 9076653868811560468630) (lf 3424537) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 10182981059645553156114) (lf 62128917192781) (lf 95667175669776) (lf 10182981059645553156114)) (node (lf 53330676293649) (lf 123710025212065) (lf 2031736) (lf 53330676293649)) (node (lf 35737416622125) (lf 66527500640313) (lf 35737416622125) (lf 35737416622125)) (node (lf 106115288604825) (lf 3522863) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1253401) (lf 1540278906820018198) (lf 117657945423896) (lf 1253401)) (node (lf 8264866511433774596240) (lf 136905372803241) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 132503030800529) (lf 140753864851644) (lf 132503030800529) (lf 132503030800529)) (node (lf 12953559221) (lf 3547567) (lf 12953559221) (lf 12953559221))) (node (node (lf 10604478619) (lf 123709622509721) (lf 1294366) (lf 10604478619)) (node (lf 12416524455) (lf 1958119) (lf 12416524455) (lf 12416524455)) (node (lf 12416622771) (lf 17249018049) (lf 12416622771) (lf 12416622771)) (node (lf 1441187618913452080) (lf 3539287) (lf 1441187618913452080) (lf 1441187618913452080))))) (node (node (node (node (lf 92919001391241) (lf 9445602264933595545760) (lf 3473761) (lf 92919001391241)) (node (lf 1302559) (lf 6241738779) (lf 131951999451166) (lf 1302559)) (node (lf 15637881001) (lf 16040714415) (lf 15637881001) (lf 15637881001)) (node (lf 12685058197) (lf 3293443) (lf 12685058197) (lf 12685058197))) (node (node (lf 113261375897743) (lf 1504246261309030414) (lf 3375481) (lf 113261375897743)) (node (lf 35736342749209) (lf 14967038159) (lf 113262583201856) (lf 35736342749209)) (node (lf 1433647) (lf 2007157) (lf 1433647) (lf 1433647)) (node (lf 66524816023607) (lf 3490079) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 47830836387863) (lf 132505178595473) (lf 117657408552976) (lf 47830836387863)) (node (lf 106113677910169) (lf 57731273252903) (lf 136353267253326) (lf 106113677910169)) (node (lf 62126769446957) (lf 1693419987324829752) (lf 62126769446957) (lf 62126769446957)) (node (lf 9150418326558640242840) (lf 3473719) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 7969714099905612644488) (lf 53332287348821) (lf 86871887822876) (lf 7969714099905612644488)) (node (lf 1482925) (lf 15973843114) (lf 1482925) (lf 1482925)) (node (lf 8855301943827497287824) (lf 2023663) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1548461) (lf 3162439) (lf 1548461) (lf 1548461)))) (node (node (node (lf 1171471) (lf 47834058006599) (lf 3309923) (lf 1171471)) (node (lf 1288047087694561294) (lf 614427) (lf 1425454) (lf 1288047087694561294)) (node (lf 1417387) (lf 1657386792527724592) (lf 1417387) (lf 1417387)) (node (lf 1396146674501828646) (lf 3482023) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 7674566190327676371080) (lf 130856783569038) (lf 3539321) (lf 7674566190327676371080)) (node (lf 53330676293663) (lf 53332287299617) (lf 131954281152576) (lf 53330676293663)) (node (lf 1360113478899384334) (lf 16712114357) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 66524816023577) (lf 3260709) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 47832446984211) (lf 5704933397) (lf 136349106503696) (lf 47832446984211)) (node (lf 88521223381137) (lf 1108016365787996326) (lf 136353804124246) (lf 88521223381137)) (node (lf 106114751783085) (lf 9445854497302006923448) (lf 106114751783085) (lf 106114751783085)) (node (lf 104466222563482) (lf 3277117) (lf 104466222563482) (lf 104466222563482))) (node (node (lf 1269787) (lf 53332287348761) (lf 113260167282716) (lf 1269787)) (node (lf 56628540203047) (lf 1974509) (lf 56628540203047) (lf 56628540203047)) (node (lf 1499315) (lf 1827007) (lf 1499315) (lf 1499315)) (node (lf 12953559197) (lf 3457359) (lf 12953559197) (lf 12953559197)))) (node (node (node (lf 25840603750411) (lf 5436416009) (lf 3211625) (lf 25840603750411)) (node (lf 122606352326807) (lf 6510321693) (lf 1490998) (lf 122606352326807)) (node (lf 4094009357) (lf 9445818464107209818288) (lf 4094009357) (lf 4094009357)) (node (lf 9076653869361651925158) (lf 3457297) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 3422724115) (lf 62128917192783) (lf 83572547584016) (lf 3422724115)) (node (lf 53328528777233) (lf 1585320401054597152) (lf 1835104) (lf 53328528777233)) (node (lf 8781505959783715651726) (lf 2023607) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 136901614297241) (lf 3440943) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 118209782161559) (lf 1540279456911474758) (lf 105563317338136) (lf 118209782161559)) (node (lf 106113677861009) (lf 66528037642343) (lf 131956831289446) (lf 106113677861009)) (node (lf 132503030833297) (lf 16443482301) (lf 132503030833297) (lf 132503030833297)) (node (lf 35738221977629) (lf 3473729) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 2080595987) (lf 66526963769417) (lf 136349911810076) (lf 2080595987)) (node (lf 7046832169) (lf 16175194343) (lf 7046832169) (lf 7046832169)) (node (lf 4094107701) (lf 2105569) (lf 4094107701) (lf 4094107701)) (node (lf 1564847) (lf 3424599) (lf 1564847) (lf 1564847)))) (node (node (node (lf 43433863667727) (lf 6241755211) (lf 3482023) (lf 43433863667727)) (node (lf 18144022470673) (lf 15034196124) (lf 126456051843126) (lf 18144022470673)) (node (lf 12685025453) (lf 16510779570) (lf 12685025453) (lf 12685025453)) (node (lf 1515577) (lf 3522841) (lf 1515577) (lf 1515577))) (node (node (lf 12080840853) (lf 53331750395921) (lf 100065222246416) (lf 12080840853)) (node (lf 88521357631641) (lf 123709890961569) (lf 117661569302606) (lf 88521357631641)) (node (lf 35737416622121) (lf 1693419988130267224) (lf 35737416622121) (lf 35737416622121)) (node (lf 136902151184553) (lf 3309875) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 84628054252200188107210772) (lf 135254830153943) (lf 123155503644696) (lf 84628054252200188107210772)) (node (lf 8265006124671624773776) (lf 136355549880488) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 132504104607889) (lf 140753864720572) (lf 132504104607889) (lf 132504104607889)) (node (lf 12953559213) (lf 3178821) (lf 12953559213) (lf 12953559213))) (node (node (lf 1286173) (lf 136903762043033) (lf 113260301500446) (lf 1286173)) (node (lf 11342766217) (lf 1958095) (lf 11342766217) (lf 11342766217)) (node (lf 12148170901) (lf 17248952513) (lf 12148170901) (lf 12148170901)) (node (lf 1441187618913452064) (lf 3211609) (lf 1441187618913452064) (lf 1441187618913452064))))))
set_option maxRecDepth 65536 in
private def p2576210 : Prog := (q (q (q (q (q (q (q (q (q (w 0x124622481450921 0x5360a2814d0919 0x53421e81430881 0x10f6008812c829b) (w 0xe82208c4350821 0x13761e9848d886a 0x135226fc42b076d 0xf6a270c4d105ae)) (q (w 0xe441ec43db8726 0x73a271c3a70406 0x10ac21444e580de 0xed2274c3d509cf) (w 0x10ac20244eb886a 0xd0c15b84298852 0x13be05782b689db 0x100a278c2d7067d))) (q (q (w 0x13d604784f3891a 0x100a27bc435084d 0x90c21d44f9886a 0x13dc1e144fb890e) (w 0xb7e08082de89ef 0xea227ec4290685 0x3bc09543a98726 0x140608581d089ff)) (q (w 0xed4046812d00de 0x106a1d0c3950742 0x50c101450389d6 0x141e14b84748a0b) (w 0x14261dc841f0749 0x117414b80bf08e1 0xadc15a826d04f2 0xcf4188450b8136)))) (q (q (q (w 0x100c20d8203056e 0x69c0c7433d87a6 0x1436284808c831f 0x7fc04681d509c9) (w 0xe541c783d3074a 0x23a1cac3b50772 0xd721dac0a9008a 0xc4a272c11b023a)) (q (w 0x9fc1a7450f85de 0x144e17782e28a23 0x137610084dd011d 0x102228ac1b901d1) (w 0x14661ec85178816 0x107c1f7451b856a 0xfc620583f087df 0xad21c6c38d0789))) (q (q (w 0xe2c1f2451d89e6 0x82228fc3b3041a 0x14860f683610246 0xee228ac1bd0a29) (w 0x10d41e143b9871e 0xce619c81988a47 0xe9c0c983910791 0xfde21583f68a4b)) (q (w 0x14a612d85278746 0xe8a1fac43507e9 0xe4c1de452b871a 0x126c0d384ce8727) (w 0x9b425143bd8952 0x100a296c49d0936 0xe441d3452f87ea 0x14c608080e8874f))))) (q (q (q (q (w 0x127425581a709a9 0xf3421983ac8a67 0x102415a43cd81c2 0xf7c10643918722) (w 0x3841c583b28813 0xece195834c8717 0x100a29ac1e3039d 0xad4097853789d6)) (q (w 0x14ee28c82008a73 0xfaa29ec11105cd 0x137c1e243eb886a 0x7b40aa8208878b) (w 0x137e294808e886b 0x23a29fc2d70591 0xf340d844e389c6 0x5fe0bf80408363))) (q (q (w 0x23a1e6c07508e5 0x10722a0c12f0a12 0x39c0e34543871e 0x504101454581c6) (w 0x1526281830c8a8f 0x152e08581690399 0x153619a83330995 0x153e0be8181039d)) (q (w 0xe0a2a8c3c50261 0x41d585538862 0xb541a043ab81c2 0xe141c180008aab) (w 0x64c27b83468707 0x6940d38464870b 0x14060ea8500834b 0xb2a2abc1a90685)))) (q (q (q (w 0xe3c1e342cb81de 0x15660d38202878f 0xf5a2adc2ef05c9 0xe3e101841d071e) (w 0x129420ec1a70979 0x15262a4812c8abb 0x157e148832706bd 0xd821e3c3c70825)) (q (w 0x140c096441385da 0x1586024845e8a07 0x11322b1c1e306bd 0x49c0a184930282) (w 0x124e0d484b0824f 0xd0a2b2c3c50255 0x38c0b2456784e6 0x148c20d416582ce))) (q (q (w 0xb241e3819282cf 0x15a6082834e878f 0x8aa281c503061d 0xf7a2b5c2f9048a) (w 0xf7e10680010aa6 0x8241038103038d 0x15b60b7819c8aa7 0x3820e9c16f03a5)) (q (w 0x15940ca451f8a3e 0x14ee29d82b28acb 0xeca2b7c243056d 0x41c1a643b38662) (w 0x4421f43498692 0x149c12c448b8916 0x13cc15945718116 0x15d60b783248ae7)))))) (q (q (q (q (q (w 0x15de0c8852b011d 0xada2b5c2a30ad5 0x81a2bcc25b0a5e 0x14ac0c840d181a2) (w 0x964293808e8af7 0x15fe11b830a8afb 0x14c294c5290115 0x8d611a82b68b03)) (q (w 0x3420f7c1ef040d 0xf94106458383c2 0xacc27c83c287cb 0x13e60f881d08787) (w 0xf2a1fdc40b07f5 0x36410343cb87ba 0x161611b830e8817 0x108a2c3c0530115))) (q (q (w 0x83419483e30802 0xb3416f82d28847 0x15b60fa856c85bf 0x14be12d852f0561) (w 0x8921f1c3e30419 0x14c0c84285850a 0x162e1ba83608b13 0x15d22c6c0130119)) (q (w 0xcdc2b6458f866e 0x14861bc85208adb 0x21c3c3870001 0xeb407040018712) (w 0xeb61d780e08713 0x832070c3b101c1 0x10ac1ce420d87c2 0xe5e20f8396873b)))) (q (q (q (w 0xf9a1cfc3dd073d 0x10cc1c443af8862 0x836219820c8713 0xe1a1d6c4190759) (w 0x10041f143878802 0xf061e883c08763 0xec2000c3d10001 0xb12134c27104d2)) (q (w 0x1f40e74271881e 0xefe1c383be858b 0xdc21e8c0750b0d 0x1ec0e742f785ee) (w 0xf862a1830e87bb 0xb5410184e9068d 0xf8e18b83130276 0x9621f3c1e306c1))) (q (q (w 0x2942be44018092 0xb6a052c273008e 0xb3a16dc389082e 0xb321c4c2d501d6) (w 0xbf4171440f85fa 0x1066196831e882f 0x107e1ba82f50a1d 0x10ae0ff85190565)) (q (w 0x10c60f881e303a1 0xd6e19382ed06b5 0xbda219c51d0115 0xccc20742f78666) (w 0x143e08781d0881f 0xd822bec04100d9 0xd3a2c8c2f103ce 0xbd416e83150206))))) (q (q (q (q (w 0xe421a7c37305de 0x8c418c43918462 0x5bc0fa81ce8b27 0x165e178835c8b2b) (w 0xaca200c26f0801 0x8341f444298852 0x51c0a5838a87d3 0x52e037808c828f)) (q (w 0x73a2ccc053011d 0xa34045459b82de 0x9b415b459d84b2 0x168602285768b3f) (w 0xdc22d1c2ff06e1 0x6bc25145a58666 0x169e20682b4835f 0xc5a2d4c2750a3d))) (q (q (w 0x4440e845ab86ea 0x137e02384de8b5b 0xa9403d80c30131 0x30e0b681cc8133) (w 0x82a2d7c36705d5 0x2322d8c159037a 0x2dc23345b380ea 0x16d6176830e816f)) (q (w 0xb4c16a80eb0709 0x44c1d545b7859a 0xb4c08080f08757 0xdd41b840f1859a) (w 0x16e614f835e8203 0xc722ddc0ef09a1 0x16fe19885bd8656 0x10ea2a4c1430a91)))) (q (q (q (w 0x11122e0c015003e 0x17062e0847f0022 0x12722e1c23b0621 0x14c12c45bb8b76) (w 0x171e02985768b8b 0x11ea2e4c2370449 0xf9a2e5c4a7003e 0xbb414883e786f2)) (q (w 0x10a621483428b9b 0x173e25682110951 0x4d608180fd0269 0xb922e8c3690641) (w 0x90c26242e585e2 0xbbc18a45d38472 0x175e19a83708bab 0xbaa010c0210885))) (q (q (w 0xcac1ae45d98602 0x177610884988bb7 0x82a2ecc1110bb1 0x822105c37d037e) (w 0x8dc15a45df83c6 0x178e16b830c8bc3 0x78c10245e58286 0xbbc1ae45e783e2)) (q (w 0x17ae14883608bd3 0x13e22f6c2f90631 0x9cc22a44f983be 0x9cc25e45ef8946) (w 0x9cc22f45f188b2 0x9bc26a45f384da 0x11722f9c5f308ca 0x17cc26784c904f2))))))) (q (q (q (q (q (q (w 0x91412485c084f3 0x104e209830e848b 0xc0429e45f38522 0x2660fc80988a7b) (w 0x176a2f3c3790bcd 0xdfc21a45db86e6 0x40617a8100886b 0x10d22eac2f50ba9)) (q (w 0xdd42ea443583e2 0x8e400a82268bab 0xbbc25045f58422 0x10e411c846e8bef) (w 0xb2610882c88bf3 0x7ba059c0b308d5 0x13020f7c3790182 0xf9a2fdc4490476))) (q (q (w 0x15c19c45fd85de 0x17fe08e81cc8673 0x21d6c3ad079d 0xc82000c07300e2) (w 0x5bc0e64071866e 0x11fa190c10f00e7 0x1241c243cf8422 0x147a1c2c1a904e6)) (q (w 0x45c07c821b04ce 0x80c27782b50442 0x100c015802d0402 0xe94246839707a6) (w 0x130c07784988057 0xd2c1aa8314805b 0x45e1ba85e881f3 0xcac1a5421b8656)))) (q (q (q (w 0x78c1ae42218662 0x14c022845c862b 0xe5e07783c68697 0xf1e2368297096d) (w 0xd2c22a80470935 0x117629b812c8697 0x13be25180ef09b1 0x13d228fc2470bd9)) (q (w 0x64a27ac5e1003e 0x2c1d5453780a6 0x822005c12f0256 0x17921d5c1f30192) (w 0x10621c7c143071e 0x43c172441982da 0x17a60a1820085cb 0x17b60a0801109c5))) (q (q (w 0x12ba1e0c3c10849 0x1c20a6c127029a 0xde418a407182de 0x18060a98208862b) (w 0xe6a301c211044d 0x1234045439b891a 0x181e1e5818e8c0b 0x18261a384e903f9)) (q (w 0x8d20a3c1470849 0x1441c1423584ee 0xad417685ea8707 0xf642a18517061e) (w 0xc9c2aa442587ae 0xb5c2a6831e8aab 0x1536195835e863f 0x147a0dcc1b90815))))) (q (q (q (q (w 0x634047440b85aa 0x147e0af851e8bd7 0x63a1c1c04b0705 0x59e07785e502ce) (w 0x179600d8017070d 0x16aa0f7c1f303dd 0x1202305c2ef05ea 0x1424096460d8696)) (q (w 0xd1c193831e8c1f 0xffc13d431f8686 0x48c173420d841a 0x55c074427b8232) (w 0x6041ae43ff82ba 0xcb40744181830a 0x55e0ab815d0c23 0x11a2309c1a70941))) (q (q (w 0xefc0b54615834e 0x15660a08558877f 0xe4c10085010259 0x4a2280c40d07b6) (w 0x7440cd810b01d6 0x23c0ea806f0086 0xe4c1d48201011a 0x4a61b7836907b6)) (q (w 0xad41368239098d 0x142409846178566 0xe41df4509811e 0x99c11f83e48073) (w 0x52410143bf84d6 0x15ec2c341498346 0xeb40ed457b80a6 0xeb61f4821283b7)))) (q (q (q (w 0x13721f4c2830ae1 0x84416544dd8022 0x13760a084dc8597 0x11d4136857307a1) (w 0x4421c461989b6 0x16ca30dc3d10b32 0x11a424582b309e6 0x9b422744f38a5a)) (q (w 0x167a30bc6170566 0x11322cfc4770bf2 0x174e2e98445046e 0x142a2fcc23f07bd) (w 0x6bc22a450b8a32 0x124c22b41af834a 0x12422941a5834a 0x23a249c2530696))) (q (q (w 0x70c1d9461d803e 0xcbc0dd834c8767 0x15320ddc36906ca 0xd941d9432f86ca) (w 0x16f61b485bc869b 0xd360dd834d01d1 0x187e1b2829f0a99 0x15ca310c2ab08f9)) (q (w 0xb121e8c3d1052e 0xdac17242c586de 0x15ce15384b485cb 0xf0a311c10f0399) (w 0x69c2bd81910512 0x4b21e1c05304da 0xe940ed83b90226 0x171c2cc81a30342)))))) (q (q (q (q (q (w 0x113c0a0801109ba 0x125c312c0530786 0x1fc0b4848f0136 0x8fc12083ac8c4f) (w 0xadc07680ef0496 0x100c0ca825904b6 0xe8c246838d07ee 0x9b400880530b32)) (q (w 0x189c2588441092a 0x5a424782230136 0xd0c2af82b281db 0xf541ec84e70a2e) (w 0x9b40d385590497 0x11ec23c84890876 0xd9406781e901da 0xaac24785bd0136))) (q (q (w 0x5a41e184bc81db 0x6ac0ec80e0875b 0x14142afc201035a 0xffc30546278286) (w 0x5b431384a1048e 0x16cc045804d0bca 0xacc20683db0752 0x128c234829700ea)) (q (w 0xeb615383ad0a5a 0x1254314c26d07a1 0xeb61d684b108d6 0xd1c09d840b090d) (w 0xf6c27382030a0a 0xa5c159840d080a 0x1224233826d034e 0x37c1d6847b08f2)))) (q (q (q (w 0x123c04d836501da 0x151a076c5bd0556 0x5041ed8129033e 0xeb617784da8253) (w 0x3b2315c2ef0899 0xda419240ed82de 0xf8e12383e28c5b 0x11d425082970c31)) (q (w 0xdac1b283e28c33 0x18be30c848687c7 0x161c1a181750071 0xf5400b848d09ce) (w 0x50c28284e307a6 0xe2a01cc1a700a6 0x68c0d083e503b2 0x50c282823d0402))) (q (q (w 0xf0c00d80388c63 0x69c136814309c6 0xbbc317403980a6 0x179431343c38072) (w 0x16cc04584a1009a 0x10341ed83a905de 0x11a414b80750566 0x11d21e1c26d0786)) (q (w 0x69c1e883e30072 0x4ec2af463384da 0x18bc123860b07c6 0x22c02685e50c4e) (w 0x10341ed83a90b66 0x11a414b80750566 0x9b415583c30c66 0x4ec205862e809b))))) (q (q (q (q (w 0x139c1018505068e 0xacc206840507b6 0x11e423381a7052e 0xd9425e826d009a) (w 0x18b2026c48f0556 0x6cc07440ed81da 0x79c2ff43c3836a 0xf0c0cc440b86de)) (q (w 0x10a21e1c36f06d2 0xd842afc3270522 0x12da2f2c36506ba 0x9dc2fc40ed81da) (w 0xacc15a807904ea 0x12c2468517011a 0x17b41e983d900a2 0xc322fcc0110ab2))) (q (q (w 0x148c2a1818f0712 0x141426583d307ae 0xbbc2668143071e 0xe261b5836905da) (w 0x9d413b823d07bd 0xacc15a80170096 0x123428b85b30116 0xa5c28283d307b2)) (q (w 0x144302438f80ea 0x1d4282838f07a6 0x3b60768572871f 0x132e1b781e70a1d) (w 0xad2287c0ed0559 0xa44085845d88ba 0xdbc1b2836103a2 0x185c14b859e8bff)))) (q (q (q (w 0xc3c30983ac8b3f 0x101c1ed85430406 0x174c0a6859f081a 0xeb624782ed05de) (w 0x181622781a7087d 0xd94309c29f06c1 0x7fc0a086048c2f 0xf6c30b81d50402)) (q (w 0x123c1d6859f081a 0xb3420c8530875b 0xfac2fa84ad05a6 0x129c220859f0806) (w 0xdac1b484cb075a 0x42c17543ad891e 0xf4c27584cb825a 0x11242a38141002a))) (q (q (w 0xeb425584c10a66 0xab405f8095018a 0xdac12980ed0136 0xe921d6c5bf091e) (w 0x109428243e187c2 0x167e1b28143046e 0x16122c9c2d50b25 0x5bc0cc45858286)) (q (w 0x79c1b7859a8c0b 0x18140da81b301d2 0xda41568095012e 0xeb412980ed06de) (w 0x94e1b582ea8367 0x123c2e9814d08b9 0xeb611c851a829b 0x141222ec07508e9)))))))) (q (q (q (q (q (q (q (w 0x4ba28dc5e10a32 0xe4c1d485470bd6 0x17e22f5c14107b6 0xea40a545f9834e) (w 0xad4085840d03a2 0x52e1b785d3029a 0x5360eb82330b51 0x11c414b85010569)) (q (w 0x50415680bf012a 0x12fc2238239002a 0x3b404d836f0952 0x52a04ac48f0366) (w 0x86c2e984c50be6 0x11140a085eb0842 0xd9423f8499094e 0x123c15485c10136))) (q (q (w 0x17ac2d3421b83d2 0x18ac2ed45018472 0x76a2d3c3090a02 0x4bc0bb811301ea) (w 0xe4c2a38201025a 0x50415a840d07b6 0x52a0bbc43f0472 0x76a2d3c48f0b4e)) (q (w 0x4b40d081138226 0xe4c2a381490402 0x50415a840d07b6 0x5dc2d3843b0472) (w 0x526252848f0b82 0x52414881e9065d 0x37c03f81e90436 0x3b404d80950552)))) (q (q (q (w 0x526144808c812b 0x17e42ac83d3091a 0x126425384c7088a 0xd7210dc5c108fe) (w 0x8c4315841f0aaa 0xc24206842f056a 0x3bc169844a8613 0x76c0b8818f01d6)) (q (w 0x80c0ff813d027e 0x69c18483db0796 0xda40bb8501089e 0xd940f4807f06d6) (w 0x234147822482ef 0x103420183a907d6 0x5dc2208239056a 0x52e24781e90296))) (q (q (w 0x122421d83ad0ab1 0x17040a5847b08f2 0xa120a5c48f0436 0x8e42f5817787e6) (w 0x69c2cf862a850b 0xa441b08285089e 0x16142fb428586ca 0x44a184c2ed0842)) (q (w 0x80409681ad0356 0x44e1ed83930a8e 0x10fc25181410612 0xd941488361050a) (w 0x5dc1d481488357 0x5260d584410472 0x156411c83db02ed 0x11ec23c84890876))))) (q (q (q (q (w 0x7a410d814b0292 0x26c06f85c100fe 0x142c2ac4149891e 0x126c22384cf0472) (w 0x52415484a9097e 0x6cc076809b012a 0xf4a04ac4b7091e 0xe4c00541498742)) (q (w 0x10340258051031a 0x2e11b82b509ea 0xd8404682ed07c1 0x80400582910102) (w 0x167c21281a10346 0x50c11b801f06ca 0xb9413f834c8017 0x80a025c0c5055a))) (q (q (w 0xf92028c36f0292 0x184a040c29b0532 0x11da0a4c36505de 0x2e2cf81a70016) (w 0x128c2d9848d0679 0x8dc0a1800b08d2 0x534159400b803e 0x4fc0ff8235056a)) (q (w 0x1441e98403027a 0x23414b81a7091a 0x11d4250845d09b6 0xf140c7414b803e) (w 0x5240a5414d8262 0x121a005c48f0016 0x12240d3859f0292 0x2e247800b08f2)))) (q (q (q (w 0x100c2f08149095d 0x172c14b85b3091a 0x123c005846b08f6 0x172414385e08017) (w 0x12341f58517011a 0x50c10083d307b2 0x9d4204414b803e 0xe0c15a82b30466)) (q (w 0x23c11a80790512 0xf642468517011a 0x1e60d381ff07a6 0x11f400f84bd092e) (w 0x123c00581d5094a 0x7540a484d28017 0x12341e981ff0a0a 0x14cc03a801f011a))) (q (q (w 0x2c25584730906 0x33c062804b0966 0x3b404d848f012a 0x25607684b28097) (w 0x14e205fc0bf0559 0x25c0cd829701d6 0x50405f80df08e2 0x12a42238239002a)) (q (w 0x6dc04d836f0992 0x5bc19c409786d2 0x123c04a8097017f 0x6dc0d980ed06de) (w 0x31428740958096 0xdbc0db80bf012a 0x6cc25a40958096 0x42c0758130812f)))))) (q (q (q (q (q (w 0x5bc039856d072a 0x67c05f407386de 0x111423f814100a2 0x123c15485c106de) (w 0x87c149820c817f 0x89415a82b7042a 0x4a41f9840d044e 0x135422784890472)) (q (w 0x1cc0cf8338818b 0x1ce02b836f02de 0x123c0f482a90b82 0x44e0a081128253) (w 0x52620681770569 0x4a421d82390226 0x2fc03f82a90b82 0x31425b848f03d2))) (q (q (w 0x26c02e81e9017e 0x170406f80950096 0x123c07680970552 0x1bc2cd40958366) (w 0xdbc20683a9011a 0x31620583c2817f 0xad4148836102de 0x11ec11c81e9017e)) (q (w 0x25425584a70882 0x26c1b280df0b82 0x15c154848f01da 0x184a04ac04b012e) (w 0x5bc06283c303ce 0x2fe067805706ca 0x5bc03981e70785 0x2fc04b405780ae)))) (q (q (q (w 0x1372025c0950096 0x69c215407383aa 0x3d40d8409584da 0x80c09781d703b2) (w 0x25e1dd83d90402 0x156a05fc10502c1 0xda42ba40c586d6 0x37e148858a819f)) (q (w 0x37a03bc07707bd 0x14b425082b305de 0x15040c5862481bf 0x440a080af00a6) (w 0x10342b780de81db 0x3b429684a30226 0x1fc05781e900a2 0x14206fc0110282))) (q (q (w 0x4406f83bd03d2 0x18aa06fc0af0282 0x69c0f485e50072 0x111c21f844f04da) (w 0x16f406780af01be 0x12342d94039891e 0x151c02983d308d2 0x37e00880af0bda)) (q (w 0x2041d882670565 0xe2c070823f0482 0x75c0ec81a30056 0x42c03e81d081c3) (w 0x16641d283b9025a 0x504057808706de 0xe9c2d940ed8022 0x25e0578469012e))))) (q (q (q (q (w 0x25c029807301d9 0x123c02e81410022 0x17619d8039015e 0x6ec172834f01d1) (w 0x99c1e98631089a 0x1234219826504d6 0x186c03a829707a2 0x17421f843900a6)) (q (w 0xe4057848f06d2 0x100c070405d8ae6 0x14c24684dd0bda 0x11bc24c85990282) (w 0x21c25f85c1088a 0xa5c2794073815e 0xe2c1df409788d2 0x11dc0ec802b07a2))) (q (q (w 0x69c0d181a109ba 0x2bc06f80530c36 0x17e2015c0110282 0xac2678471052e) (w 0x18a421c402b815e 0x25c0158447089e 0x2bc247807300ba 0x1712015c0cf0072)) (q (w 0xea41fa8587051a 0xe6159840d0806 0xe402ec28907d1 0x1ce13684bc8073) (w 0xe602980af0072 0x167206fc2830565 0x103420183a907ea 0x38402e82b281c3)))) (q (q (q (w 0x16fc01c849680bb 0x8f403b808a8073 0x14141e98425091a 0x1de05783650286) (w 0xbbc305815706b9 0x1dc076c4cd048e 0x1de13a827706ca 0x50c282823d0849)) (q (w 0xe0c20480ed06ca 0x2bc13b827500ee 0x5e1b280170036 0x133418f84e90a09) (w 0x17941c482ef02d2 0x1de05781e9002e 0x50c26682470c15 0x1dc0f480510276))) (q (q (w 0xe424d84cf077a 0x16fc01580af091e 0x136057804c8073 0xf8c0f2801700a1) (w 0x182c177813b07fe 0x11c41c784cd048e 0x13424d84cf077a 0x2bc24785bf0072)) (q (w 0x33c04382ad0056 0xae0bf8064802f 0x3a201cc05b00d1 0xab2026c1e503ce) (w 0x5e04380170446 0xd9418b80bf0625 0x92c101406586d6 0x574032407786ca))))))) (q (q (q (q (q (q (w 0x2fe15384b280cb 0x125a076c5bf0979 0x7c0578051034e 0xd02028c1d5091e) (w 0xea427381490b26 0x3d61b583650746 0x5e40ed807f0015 0xb4c25c4113854e)) (q (w 0x3ac077836b06d2 0x73c0858169029a 0x3d4046806f03a2 0x2bc043836f0226) (w 0x12ec0ea801f0676 0x50c09e813f03f6 0x5c05f80510276 0x1282043c0ed091e))) (q (q (w 0x50c04380eb8a26 0x3b405f836b00a2 0x1e2028c48f002e 0x52c075801f015e) (w 0x2fc057836b00a2 0x146247801701da 0x14203cc16f0785 0x123c05f801f00ae)) (q (w 0x65200bc017015e 0x3f416740518aa2 0x15e1b58369020e 0x12ea00bc017096d) (w 0x12e417682ef02ce 0x12f40b480f105c6 0xdac1b4807b039e 0x9b403b408786de)))) (q (q (q (w 0x12d425e855d0172 0x11f42de808708da 0xc7203bc017091e 0x1dc24b408786d2) (w 0xdbc190807880ef 0x1dc00b847d00aa 0x1dc154847c80ef 0x3bc1644077802e)) (q (w 0x144c0a184ba80f3 0x1de03b848f06d6 0x5410083db0291 0x185423b40bd817a) (w 0x3ae20e8496817f 0x99413683b30911 0x119c05c82970a76 0xd94155848101d2))) (q (q (w 0x2e4136853a81db 0xac207ac46f098e 0x8dc13681fd0a32 0x44e23a8477017e) (w 0x9b428b85e109b5 0x2e4100853b07b2 0x161207ac0f50226 0x139c2a1834306b6)) (q (w 0x9b40fe83d507ae 0xa5c23b846f017e 0x3d607a82910a0e 0xef405c82970a35) (w 0x3d425f84cd08e2 0x7541b280ed0b7e 0x3b60f381e903ca 0x3a416e81c30441))))) (q (q (q (q (w 0x3d60f381e506ca 0x57411880bd0871 0xb542ea80e9083e 0x11bc05f826d0c12) (w 0x1cc29d40bd88ee 0x75405e80b9052e 0x2f60f381e903ca 0xbbc1188065062d)) (q (w 0x7f41ec8517056a 0xef407482970172 0x188407a80bd08e2 0x123c1b5836501da) (w 0x7a40f281d5002e 0x25426d406583ce 0x11d405c85070b7e 0x2560a184a1099a))) (q (q (w 0xd9416e81c301f1 0x4ec074836b06d2 0x2fe0068034817b 0x10341ed80eb03fd) (w 0x2e414b80730566 0x1ce0ea81e908da 0x1c1ec8391017d 0x111c05c829703fe)) (q (w 0x1cc23883bd01d2 0x4ec0a08095017a 0x7940f481e700ca 0x1dc0ea804b091e) (w 0x2e42df800a80cb 0xa9c23f81e908ce 0x1dc03280170552 0x66c07f802a8017)))) (q (q (q (w 0x15407483c3036a 0x7940f481e708fa 0x12c00b836f06d2 0x2e25b800b00ee) (w 0x65200bc36b05c5 0x1292015c1cd02d2 0x464074400b8016 0xdbc1b285828097)) (q (w 0xa5c28e85b280ab 0x28c056843880cb 0xdbc1b285b080e7 0x394073816280ef) (w 0x1cc05b843a812b 0xa44209850680e7 0x12342a18403056a 0x312051c365074a))) (q (q (w 0x2de2f38515021e 0x78c177861106b9 0x2dc0ad815506ca 0x9ec0b140b78016) (w 0x78c103820501ae 0x2c1b7836b06ca 0xb9428a40b9816e 0x81a05cc00b0172)) (q (w 0xdbc1b280c703c6 0x2f600580b9037a 0x2a03bc0d700ed 0xbb428140bf83c6) (w 0x117421885ff0216 0x11f4051808d00de 0x170a062c5c10ba6 0xe942a182d109c2)))))) (q (q (q (q (q (w 0x134c23984490b66 0x144406284c10906 0x1541b58369055a 0x4ec103809b0b82) (w 0x3ec1b78365040a 0x1dc05f8205020a 0x2dc05c81bd017a 0x2c1b78365091e)) (q (w 0x90c0088064816f 0x2f60ef860080cb 0x2fe0f180550c3d 0x28c1368243089d) (w 0x1864029861b00ba 0xa9c1558073012e 0x111a04bc48f0c42 0x25c23884cd00ca))) (q (q (w 0x4ec0ad80bf0c42 0x123c15381e30bce 0x1dc0de805500e6 0x2dc155800b0172) (w 0x6f40ad85e680cb 0xee41b584ca80e7 0xaac2418587074a 0x134c24882a70992)) (q (w 0x11cc04f801100e6 0x12742418449079a 0x2dc155805500ca 0x2e403b81bd091e) (w 0x812005c0cf0016 0x2a422b405582aa 0x2ec2294065815e 0x9bc02e4073815e)))) (q (q (q (w 0x84426b4047808e 0xde40f6805480bb 0xde40f6859680ab 0x25e091816280ef) (w 0xb5c12181450621 0x2be286812c8147 0x11f205bc1250019 0xdcc2a640238046)) (q (w 0x2fe1bf851e8173 0x6e2062c1890925 0x7c42c140cf8702 0x3ae08e80e881cb) (w 0x180a076c3cf0909 0x51422540f58476 0x43407440f989ae 0x194039847a81f7))) (q (q (w 0x3fe2e784a680e7 0x3a2062c0c50c19 0x484006410f82aa 0x1ac0c180408227) (w 0x69424a406780ce 0x2ac05084388243 0x115c04e847a8157 0x29c228409d88d6)) (q (w 0x6fc2b4820a824b 0x284092412986fa 0x5600a8442824b 0x119a097c5250115) (w 0x27409284530162 0x112c077843e813b 0x73c0b680fa824b 0x10ea07dc1f703a2))))) (q (q (q (q (w 0x43a05ac467016a 0x13dc278410f82b6 0x97c25d818f04ca 0x123c1b582f501de) (w 0x105c29e82e30972 0x5a42c78497094a 0xcd418e8327064a 0xafc2a9413f897a)) (q (w 0x18c072414184fa 0x98c0a0829f0502 0x4fc00b81f104be 0xd4c1ab832b06a2) (w 0xcd420c858f063a 0x2ae05580b480c7 0x2d61a580c508f1 0x972028c0ef00a1))) (q (q (w 0x183c04740c58a4e 0x16b20a0c011027f 0xde42b1414983ee 0xca41e0816a8297) (w 0x5560a2843c829b 0x55e21383f504b5 0x576199830505a5 0x12520b0c0c50121)) (q (w 0x4820b1c4570092 0x7dc0e64121835e 0x5de15184b282d7 0xdbc1b280db0bbd) (w 0x24412a82288307 0x6f4072418987e2 0x62e06c800a81cb 0x176a0c6c2430569)))) (q (q (q (w 0x8dc15b418f8246 0x6342e6830e8337 0xbb418a418d8486 0x3de07b82da8343) (w 0x8120c0c2ef0301 0xddc2eb41a383e2 0x40c02541a58542 0xba2025c209040e)) (q (w 0x194255410385e2 0x4ae0a1812a80cb 0x6ae21b81a9089d 0x4163058105083d) (w 0x3040f7854f0095 0x7a40fc81d106f2 0x145406840c180f6 0x7a41ee40d183e2))) (q (q (w 0x157c08b41ad83f2 0xb5c1cb41178bfa 0x6ce151800a8363 0x31602980c50b31) (w 0x117c24180a700c9 0x17ec269406580e6 0x8ac25940738ba6 0x3f42a780e8814f)) (q (w 0x9bc024825a836b 0x74c08d81b4836f 0x6640ce859503ea 0x46e0fa816f066e) (w 0x944194814701ed 0x80c02f811502f2 0x7cc290414783fe 0x11ec04f844082f3))))))))) (q (q (q (q (q (q (q (q (w 0x2f2055c0ab08d6 0x78406840bd83e2 0x6661b4841881a3 0x11a08fc11f031d) (w 0xc0409b40478152 0x144a054c11103ee 0xdd40c0413785ea 0x94401b814c8303)) (q (w 0x155c02f819102ea 0xe7c13980490352 0xfd421383fd0796 0x53616b8384806f) (w 0x9b4214417581de 0x8640b880f6831f 0xf4c1a0834303fe 0x123409e814309ce))) (q (q (w 0x187427185c70746 0x76a07bc053003e 0x80c0b8811501e6 0x161c24683d303fe) (w 0x3ce029857b025e 0xb9a08ac3270295 0xe9408585430b6a 0x51411d808d015e)) (q (w 0x4f60f08552815f 0x11a20a5c2e501d1 0x69c26d417180ea 0x2a0cec4a1095e) (w 0x16415081a78bb2 0xcd4130858f0552 0x176400582808373 0x6e62df82a10372)))) (q (q (q (w 0xbaa0ddc21104ad 0xb8a075c2e301d6 0x5e00b82c106c6 0x121202ec05d0989) (w 0x17740dfc49f00a6 0x3b412c82570b8a 0x178c26340ed84ae 0x70e18782370986)) (q (w 0x3fc24a81630361 0x48425884ad095e 0xfe01f808482c7 0x216198837b06e1) (w 0xb12067c1eb019d 0xb8a0d8c06d02fe 0x10c03341d386a6 0x11b403a80a10116))) (q (q (w 0x123415c82bd053a 0x19e152847d094a 0x80a0eac2a508f9 0x4cc01a41d78142) (w 0x16c0cb800d004e 0x1ac2be817f01ce 0xa941b7836900da 0xaec14e82a10546)) (q (w 0x1292006c2b9057a 0xf4c14e846d03ae 0x340cf81d500ce 0x2dc171400d8276) (w 0xa741b5800d006a 0xca006c2bd0576 0xa74006802f0226 0x592006c2bd0576))))) (q (q (q (q (w 0x34013c5d9026e 0x15f40c381b0805f 0x41c074403380da 0xc6417980358302) (w 0xdac10181270b56 0x19e247819f0156 0x14c037811b08d1 0x23c04684710086)) (q (w 0x19c1e9848d0b66 0xddc24785c1094a 0x2ac15d82a10546 0xcc054829d054a) (w 0xa9414e82bd0572 0x94006802f03aa 0x3615282a3001a 0xc62012c29d08d9))) (q (q (w 0xaec1b58377004e 0x12940508024804f 0x71401c402f88fa 0x5fc2c785bf0332) (w 0x1c03e804d039e 0xaf414e82a106de 0x1e152800d0572 0x12e425d83ef01e9)) (q (w 0x4c1668027074a 0x2422181090b1a 0xdac1b484b50966 0x9403a82a10546) (w 0xbc00382a508fa 0x3aa003c2a5001a 0x16c0208069037a 0xaf414e82a506d6)))) (q (q (q (w 0x163c1b780cf0572 0x154a003c2a1000e 0x7b4004c209023e 0x362c7837701ce) (w 0x4e09481e30aa5 0x81c0c2817d0ba1 0xaf41b7837703d6 0x163c00980e8804b)) (q (w 0xae4003800d004a 0xddc1b4836f057a 0x4e1958348801b 0xaf415d8353002d) (w 0x51a00bc0710572 0xd1c10885cf041e 0xf6413985670a52 0x9625a84bd085a))) (q (q (w 0xae4009836b05bd 0x52c082837706d2 0xe6c01240278576 0xd6417340258116) (w 0x58a017c1490222 0x1174017848f0a0a 0xf6422c802500de 0x123a012c121096a)) (q (w 0x22c30e806f005e 0x2d40138025074e 0x4c0828177002e 0xda41bb81d50296) (w 0xaec15082a306d6 0xa94006809d0572 0x1e0cc829d000e 0x1292006c3a70311)))))) (q (q (q (q (q (w 0x4f2009c46d0142 0xc2c25d40178b1e 0x232012c2ed0462 0x12d430e805302e2) (w 0x17a40ce4027803e 0xa34006402f83fe 0x9c23e400d8516 0xbe01783d3091a)) (q (w 0xce1b483550639 0xb8a009c01308f9 0x242019c36b0066 0xea41fb825d051a) (w 0x60a01cc3f307da 0x35400b404182b2 0x3a42df836f01ca 0x1c019835f065a))) (q (q (w 0x27c057401786ee 0x10fc23484a100ea 0x68c02b80f8809b 0x4fc284813b01de) (w 0x163c1b5804d00a6 0x42c025809b08fa 0x176424785c105d6 0x1040bb80170bfa)) (q (w 0xa8c1b7836b096a 0xd7c19680e90542 0xddc15280070066 0x1060b782c4802f) (w 0x136c25080ef01ed 0x4b409881fb0286 0xbc01383a50772 0x11f400f8041096a)))) (q (q (q (w 0x5dc15282a10026 0x3cc14680c48027 0x84400f819d0942 0xb5c02984a2804f) (w 0x9c0a18549027e 0xb340df4027803e 0x50c2a4813f05aa 0x1282017c36b06d2)) (q (w 0xbc26d819d01ee 0x9e00f807f004e 0x994166800d01d9 0x106c18782310586) (w 0xedc1dd84eb07ee 0x50c2a4812d05aa 0x7c013809b0976 0xa94151836b06d2))) (q (q (w 0x11f415084b502ee 0x42c088848f0026 0xa9400b84a505de 0xd84176835f064e) (w 0xddc00385bf0066 0x3612983690aea 0x32009c52b0121 0x1e1bb80070b22)) (q (w 0xf410983af0731 0x1841278173000a 0xe8c01d839d00be 0x16139808f014a) (w 0xe8c001839d00c1 0x1142d0808f000a 0x12a001c1a904e6 0x7c40e781d102da))))) (q (q (q (q (w 0x360588472800b 0x5e24e857b0905 0x9e17e833305a5 0xbe0f881dd0185) (w 0xce2268011090d 0x10ec21b80470891 0x84429f403b888e 0x141428c819a807b)) (q (w 0x117c1c284d48083 0x11430e404d893a 0x79c179858a808b 0x16e157825a80af) (w 0x19e20d84030319 0x72c074832d0645 0x1a60f881b501fa 0xe8c16384e70689))) (q (q (w 0x11f40448581025e 0x3c04984b9064e 0x72c09c815d0646 0x82404d819f00d2) (w 0x16fc2f884bd03e2 0x68c28a84590092 0x125c25a81e306f2 0x3a2035c06f0b1e)) (q (w 0x1b60f88135005e 0xf1c10882390a5d 0x30401084b3096e 0x168423e8023019a) (w 0x14d400784b902d2 0x1a4035813902ba 0x11642f8804900da 0x26c0d1819f0a2a)))) (q (q (q (w 0xde40f881e30412 0x16fc2c784b5092e 0x5a42bd847c8043 0x3ec0b580c700de) (w 0x67c071810d0a8a 0x8e2c784970136 0xc9c108815709e1 0xc7425c84b30976)) (q (w 0xc1418382fb0092 0x8422c85f106ce 0x16fc25e80230a2a 0x12d40d18209092e) (w 0xde40f181f10b1e 0x3a4088802e8043 0x860108151029e 0xcac011c5450345))) (q (q (w 0xde42c784e50232 0x163c004402f83c6 0x39c0f181f106f2 0x2e404b80228013) (w 0x78c1bc858f07ce 0xbc081402381c6 0x148414e807c80d3 0x78c0f880d9000a)) (q (w 0xba2034c06906f2 0x824025806b8246 0x78c0f88069019a 0x5e2034c0e706f2) (w 0x1a406380c1053e 0x128c2bd848880db 0x1352038c017031e 0x1d6244844f015a))))))) (q (q (q (q (q (q (w 0x10fc1a184f70b11 0x4a044c0ad04da 0x11242c480530022 0xac2009c089093a) (w 0x120c27d826d09fa 0xc9c03880750026 0xa440e6835d02d2 0x67c0e0812300de)) (q (w 0x1405e85210096 0x12d41038209086a 0x39c1bc81e303e2 0x842c7848f00d2) (w 0x122c046400580da 0x13ec217857b0752 0xa44276834300ae 0x4e00b807104da))) (q (q (w 0x12d400981690c45 0x1a401081e303e2 0x1406b809b00da 0x4e2c781c1033e) (w 0x112424180110b8d 0xf9c148818f093a 0x10c429a811d02d2 0x7c425a801300de)) (q (w 0x1b4010848f00d2 0x67c00280d70136 0xc9c03b40138b1e 0xbdc26d40138026) (w 0x14dc08584ef02aa 0x5a41c683b9039a 0x23c2bb83a3074a 0x122422780530022)))) (q (q (q (w 0x67c0e080130946 0x78c0f88379096a 0x163c24780690016 0x35c04d806d0042) (w 0x4640354005800a 0xa7a002c0050bce 0x1540a980230106 0x2403480210bce)) (q (w 0x7c4002802f09f2 0x242df81c68013 0x163c07380e3000a 0x82404a8552800b) (w 0x152c2bb40098b1e 0x5342254013827e 0x4421b844f024a 0x6a423040178066))) (q (q (w 0x150400984ef01de 0x5d42424013802e 0x114c23c84870912 0xe340cf85368047) (w 0x3e41d181a301de 0x5c009808f0276 0x4e2c7802303e2 0xc3400bc3270341)) (q (w 0xe942738543067e 0x23c16b81450746 0x128c21f84a1093e 0x8c00985ef0916) (w 0x26c066848f016a 0x7c41bc84b50012 0x163c2df802103c6 0x8442b584988013))))) (q (q (q (q (w 0x122c22a849f09be 0x242df84b50bde 0xbe2c780210136 0xe8c085838d0055) (w 0xae077808f0a12 0x9142e082f90459 0xbc25c802b001e 0x2400381e303e2)) (q (w 0x2d4010848f0136 0x33423e858f019a 0x81c0c08552805f 0xde42c78009005e) (w 0x262df81e303e2 0x154c0c2817d0645 0x2406d802f840e 0x78c0f883790b1e))) (q (q (w 0x163c01740098b7e 0x16fc0f181f106f2 0x116c016814c805f 0x131424c84c3098e) (w 0xcb40b683228097 0x15e17f822e80ab 0x134426982d70099 0xaca026c4d50b76)) (q (w 0x1a6011804d01c2 0x68c0cf82890af5 0x163c011801302b2 0x4c02384548027) (w 0x9e40f1816900d2 0x154074802f0136 0x240268379000a 0x842478023016a)))) (q (q (q (w 0x4e2c784b50b7e 0x15c4246840301bd 0x4c0e7806f0116 0x78c0f880b50046) (w 0x134017809b04f2 0x16fc0048021091e 0x15a009c58f096a 0x78c0f881cf0126)) (q (w 0xc6c2dc40238556 0x240f880230b46 0xbc1bc81e30182 0x1282011c0130556) (w 0x118202bc4630092 0x1a623284370146 0x128c24f80a3087d 0x15e02b80690092))) (q (q (w 0x3e42ab80170385 0x844034849f09b2 0x139c02b857900ba 0xadc20384050a86) (w 0x324011804b00e6 0x12d4247804d0026 0xbc04d82790b1e 0x4e01080090b7e)) (q (w 0x116c00bc2f90a25 0x100c1f585f50047 0x32421b809b056e 0x4c2478461016a) (w 0x242df8279005e 0x12e010858f096a 0x8c402a810501d1 0x4c002804b009b)))))) (q (q (q (q (q (w 0x136002804c8097 0x17d402bc0170931 0x13415b840307d6 0x12c024849f087e) (w 0x9e4009848f0136 0x8425a80090b7e 0xbc2c780b50192 0x12c2b0849c8097)) (q (w 0x12e004858f096a 0x96c10880170981 0x6a40c983c907f6 0x16ec268849d08be) (w 0x9e4009848f09aa 0x163c25a80090b7e 0xea026c04b0042 0x3bc1c282d5017e))) (q (q (w 0x12d40048013091e 0xd40d1403b8042 0x78c1bc815f017e 0x113c01d844a806b) (w 0x4c2df8005006a 0x145c04082b28077 0x64c09783c90002 0x6a400d846f05b2)) (q (w 0x131c01580d3070a 0x11fc01684450986 0x26c0f181f10076 0x16fc13c802f091e) (w 0x842c784b50012 0x11f2000c04d0096 0x4423e401b8056 0xc26f401b8036)))) (q (q (q (w 0x6c24284d90022 0x401480dd00fe 0x123c04d81e303e2 0x242df8279005e) (w 0x60258021096a 0xe26c81a9022d 0x11423e401b83c6 0x84412d83fd0752)) (q (w 0x123c04d80010036 0x16fc13c802f0026 0x12c01084b50012 0x17d40d54001809a) (w 0xfe41e583ef0326 0x3bc108825b07fa 0x56c02a80e88037 0xa6002819f0bce))) (q (q (w 0xacc1a182910229 0x145c2138017098e 0xa40c983c90a46 0x123c04d80ef0036) (w 0x242df82790026 0x1340258021096a 0xc01780010192 0xbc009809b03c6)) (q (w 0x13400485bf04f2 0x32400d80228003 0x4230804d0096 0x9e40178013091e) (w 0x8425a80090b7e 0x116c01a84368007 0x114c015801f0022 0x7c400084610006))))) (q (q (q (q (w 0x123c04d800503c6 0x12c010802f0026 0x115402384788003 0x42c7804d096a) (w 0x84411c85788007 0xc064843f00ae 0x12c0268001093e 0x9e4017809b0026)) (q (w 0x163c2df84b50012 0x103c29880268003 0x6000800500aa 0x81c06380d100f9) (w 0x7c40f180050a2a 0x19a001c00106f2 0x1592004c15509d6 0x17041818011824a))) (q (q (w 0x4e21f8053027e 0x14c25080090939 0x4e2c780130282 0x13fc2e083030909) (w 0x120c03384eb025a 0x4c23c843b090e 0x169424240138b1e 0x120c03384eb09fe)) (q (w 0x163c23c843b090e 0xde40f884310216 0x14c2d28010802f 0x123c2c78009087e) (w 0x14d40b484310216 0x4fa004c37903e2 0x24250803300a6 0x10c4085848f0b1e)))) (q (q (q (w 0x112402981408013 0x4c00b8009093a 0x42c09d848f0b1e 0x7c429a81690862) (w 0x2402a810e8013 0x35c063818b0006 0x179c103809b01b2 0x8400280010a2a)) (q (w 0xde425a81f103c6 0xe00a84b28003 0x1623e801f0965 0x12aa004c0bb0019) (w 0x3622c80090166 0x3c2008c0010955 0x17642c7801385fa 0x166424b40158666))) (q (q (w 0xa4c211401788fa 0xa3c0b0401b852a 0x7c01c82290516 0xf2c0b48190803f) (w 0x4e08880128043 0x9940ca84f7067d 0x8e131825f0086 0x4e2c783330025)) (q (w 0x98c12f827d00b1 0x12943038414804f 0x18c25a800100f2 0x12cc25d836105ae) (w 0x3bc2d1810105c2 0x16fc25e85d9091e 0xc9424b81690392 0xdac00984b90b1e)))))))) (q (q (q (q (q (w 0xa61b1836d06ce 0x12941bc81e30755 0x13c126825c8057 0x6600c801d070e) (w 0x12f414582690375 0x760fc82a5010a 0x7423e8053003d 0x643018229043a)) (q (w 0x6610883fb07e2 0x7601282d70975 0x21401884bd0492 0x7e415280cb016e) (w 0x3c00280030132 0x106c27f81310276 0x3bc20a84110726 0x12ec01e84b4803f))) (q (q (w 0x21425e8513034a 0x9a012c1f9054a 0x9c2013c3350372 0x9c25a82cb0032) (w 0xb8c00f80ef004a 0x123c2c784970446 0x42c00984b90052 0x4c401280048033)) (q (w 0x42c00f80190776 0x12e42c7849701de 0xb8c111848f0026 0x14c02d40198052) (w 0x5e1088603002e 0xc94021816900a1 0x5c25a833504c6 0xfc41da84590016)))) (q (q (q (w 0xedc1dd83f7074e 0x3bc23e80050262 0x12dc111848f092e 0x12ec16b857e800b) (w 0x106c2df8513097a 0x3bc098800b89d6 0x12ec095802a802f 0x2c27f813b0a26)) (q (w 0x12dc00280170006 0x88c17182ed0032 0x163c24b80ef0216 0x123c00984b90052) (w 0x16023847c8007 0x6cc15584b508b2 0x7425e400b8372 0xb8c20d85bf0a26))) (q (q (w 0x8bc007813109d6 0x125c077810b014e 0x4c25c80290b1e 0x3e00184b3091e) (w 0x3c151800b096d 0xe2ec80030966 0x12d2005c5d9091d 0x12dc22c81b904de)) (q (w 0xda42db400f800e 0x85c00d401386d6 0x184159856702f6 0xe7c201842700be) (w 0x6dc2bc83fd07ea 0x1425a40178092 0x10426d40058372 0x131c2ec8137091e))))) (q (q (q (q (w 0x123c02084a08033 0x6e24c85d9026e 0xa0c0c783270639 0xda400d80370802) (w 0x6400781b9096a 0x6bc00780050556 0x423d40058b1e 0x140dc84b5008e)) (q (w 0x6e00084b08033 0x3fa00ec0010929 0x6a400b80130002 0x6e425a801d0092) (w 0x1400d80190556 0x12dc0dc800f0b1e 0x5e0008064800b 0x12f402481a90025))) (q (q (w 0x3c2c784b5092e 0x841fe400f8372 0x3fc00681b7035a 0x3c05d80490002) (w 0x12f40d480170556 0x6e42c784b5092e 0x74c01f400d800a 0x6b403d816d010e)) (q (w 0x4004806503d2 0x26c0dc836b0022 0x11640038005001a 0x8c00381a70b7a) (w 0x1e00182e8800b 0x59c00280010949 0xc9c0b484bd05ae 0xc7419285bf01de)))) (w 0x1c2d7849705da 0x5425c84bb0b1e 0x9b800b0006 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2576210 : (runProg 5 (evenMask 217) (s2576210,get4 s2576210 0) p2576210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h61 h97 h109
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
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
  have u45 := (R (R u97 Z4084 97) u109 109)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u53 := (R u63 (R u61 (R u45 Z3138 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have u93 := (R u97 (R Z4052 u29 29) 97)
  have u117 := (R u97 (R Z4094 u53 53) 97)
  have u121 := (R u97 (R Z4098 u57 57) 97)
  have u126 := (R u97 (R Z4102 u62 62) 97)
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1630 u31 31) u64 64),Z3756,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z681,(R (R Z2275 u100 100) u106 106),Z3970,Z681⟩,⟨(R u82 Z1000 82),(R u127 (R u117 Z2847 117) 127),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R u127 Z3300 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z334,(R u34 Z1923 34),Z3832,Z334⟩,⟨Z780,(R u127 Z2414 127),Z4046,Z780⟩,⟨(R u82 Z1114 82),(R (R u121 (R Z2961 u105 105) 121) u125 125),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1395,Z3460,Z1395,Z1395⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z2029,Z3903,(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z806,Z2486,Z4105,Z806⟩,⟨Z1190,(R (R Z3093 u59 59) u64 64),Z1190,Z1190⟩,⟨Z1439,Z3561,Z1439,Z1439⟩⟩,⟨⟨Z590,(R (R Z2220 u99 99) u105 105),Z3934,Z590⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u117 Z2730 117),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1229,(R u126 (R Z3227 u125 125) 126),Z1229,Z1229⟩,⟨(R u93 Z1529 93),Z3633,(R u93 Z1529 93),(R u93 Z1529 93)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1656,Z3762,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨(R Z746 u47 47),(R u61 (R u45 Z2286 45) 61),Z3979,(R Z746 u47 47)⟩,⟨(R u82 Z1012 82),Z2859,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1341,Z3327,Z1341,Z1341⟩⟩,⟨⟨Z353,(R (R Z1984 u47 47) u55 55),Z3860,Z353⟩,⟨Z784,(R u127 Z2427 127),Z4068,Z784⟩,⟨(R Z1150 u31 31),(R (R (R Z2990 u50 50) u57 57) u62 62),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z1404,Z3467,Z1404,Z1404⟩⟩,⟨⟨Z522,Z2057,Z3909,Z522⟩,⟨Z811,(R (R Z2619 u55 55) u59 59),Z4115,Z811⟩,⟨Z1199,Z3118,Z1199,Z1199⟩,⟨(R u93 Z1478 93),Z3578,(R u93 Z1478 93),(R u93 Z1478 93)⟩⟩,⟨⟨Z614,Z2226,Z3944,Z614⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u117 (R (R Z2751 u101 101) u113 113) 117) u125 125),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1235,(R u127 Z3258 127),Z1235,Z1235⟩,⟨(R u126 (R u93 Z1536 93) 126),Z3644,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩⟩⟩,⟨⟨⟨Z308,Z1763,Z3784,Z308⟩,⟨(R (R Z750 u31 31) u47 47),Z2329,Z4025,(R (R Z750 u31 31) u47 47)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R (R Z2884 u55 55) u64 64),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3337,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z403,Z2011,Z3866,Z403⟩,⟨Z789,(R (R Z2456 u47 47) u64 64),Z4077,Z789⟩,⟨(R (R Z1155 u31 31) u55 55),(R u127 (R u121 Z3045 121) 127),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1418,Z3495,Z1418,Z1418⟩⟩,⟨⟨Z529,(R u34 Z2137 34),Z3918,Z529⟩,⟨Z815,(R Z2645 u99 99),Z4135,Z815⟩,⟨Z1213,(R u126 Z3215 126),Z1213,Z1213⟩,⟨(R (R u93 Z1497 93) u125 125),Z3613,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩⟩,⟨⟨Z619,Z2231,Z3950,Z619⟩,⟨(R (R Z964 u67 67) u81 81),(R u126 (R u117 Z2788 117) 126),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R u18 Z1293 18),(R u127 (R Z3263 u125 125) 127),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z3686,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩⟩⟩,⟨⟨⟨Z316,(R u34 Z1813 34),Z3823,Z316⟩,⟨Z774,Z2342,Z4038,Z774⟩,⟨(R u82 Z1103 82),Z2910,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1390,Z3412,Z1390,Z1390⟩⟩,⟨⟨(R u1 Z423 1),Z2020,Z3896,(R u1 Z423 1)⟩,⟨Z793,Z2462,(R u97 Z4092 97),Z793⟩,⟨Z1180,(R u127 Z3063 127),Z1180,Z1180⟩,⟨Z1432,Z3540,Z1432,Z1432⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R (R Z2193 u47 47) u59 59),(R u97 Z3927 97),(R (R Z559 u67 67) u73 73)⟩,⟨Z822,Z2655,Z4156,Z822⟩,⟨Z1225,(R u126 Z3223 126),Z1225,Z1225⟩,⟨Z1514,Z3618,Z1514,Z1514⟩⟩,⟨⟨(R u45 Z633 45),Z2242,Z3964,(R u45 Z633 45)⟩,⟨(R u18 Z984 18),(R u127 Z2840 127),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R u18 Z1306 18),(R u127 (R u126 Z3294 126) 127),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u127 (R u93 Z1595 93) 127),Z3721,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z1631 u31 31) u64 64),Z3758,(R u1 Z92 1)⟩,⟨Z701,(R u61 (R u45 Z2282 45) 61),Z3972,Z701⟩,⟨(R u82 Z1007 82),(R u127 Z2849 127),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1328 82),Z3317,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z346,Z1958,Z3848,Z346⟩,⟨Z781,(R u127 Z2416 127),Z4048,Z781⟩,⟨(R u82 Z1115 82),(R (R u121 (R (R Z2963 u105 105) u113 113) 121) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1399,Z3463,Z1399,Z1399⟩⟩,⟨⟨Z512,Z2031,(R u97 Z3905 97),Z512⟩,⟨Z807,Z2487,Z4108,Z807⟩,⟨Z1191,(R (R Z3094 u59 59) u64 64),Z1191,Z1191⟩,⟨Z1440,Z3572,Z1440,Z1440⟩⟩,⟨⟨Z601,(R (R Z2222 u99 99) u105 105),Z3936,Z601⟩,⟨(R u82 Z906 82),(R (R u117 (R (R Z2747 u101 101) u113 113) 117) u125 125),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1231,(R u127 Z3250 127),Z1231,Z1231⟩,⟨(R u126 (R u93 Z1530 93) 126),Z3639,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1657,Z3763,(R u1 Z206 1)⟩,⟨(R (R Z747 u31 31) u47 47),(R u61 (R u45 Z2293 45) 61),Z4017,(R (R Z747 u31 31) u47 47)⟩,⟨Z1023,(R (R Z2880 u55 55) u64 64),Z1023,Z1023⟩,⟨Z1343,Z3328,Z1343,Z1343⟩⟩,⟨⟨Z377,(R (R Z2005 u99 99) u101 101),Z3861,Z377⟩,⟨Z785,(R u127 Z2428 127),Z4070,Z785⟩,⟨(R (R Z1151 u31 31) u55 55),(R u126 (R u121 Z2992 121) 126),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1407,Z3488,Z1407,Z1407⟩⟩,⟨⟨Z524,(R u45 Z2065 45),Z3912,Z524⟩,⟨Z812,(R (R Z2620 u55 55) u59 59),Z4118,Z812⟩,⟨Z1200,Z3119,Z1200,Z1200⟩,⟨(R u93 Z1490 93),Z3579,(R u93 Z1490 93),(R u93 Z1490 93)⟩⟩,⟨⟨Z616,Z2228,Z3946,Z616⟩,⟨Z917,(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u125 125),Z917,Z917⟩,⟨(R (R (R Z1260 u17 17) u29 29) u57 57),(R u127 Z3260 127),(R (R (R Z1260 u17 17) u29 29) u57 57),(R (R (R Z1260 u17 17) u29 29) u57 57)⟩,⟨(R u126 Z1539 126),Z3680,(R u126 Z1539 126),(R u126 Z1539 126)⟩⟩⟩,⟨⟨⟨Z309,(R Z1769 u33 33),Z3789,Z309⟩,⟨Z752,(R u45 Z2330 45),Z4030,Z752⟩,⟨(R u18 Z1081 18),Z2906,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3339,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z404,Z2013,Z3868,Z404⟩,⟨Z790,(R (R Z2458 u47 47) u64 64),(R u97 Z4080 97),Z790⟩,⟨Z1161,(R u127 (R u121 Z3055 121) 127),Z1161,Z1161⟩,⟨Z1423,Z3496,Z1423,Z1423⟩⟩,⟨⟨Z531,Z2170,Z3919,Z531⟩,⟨Z817,(R (R Z2646 u99 99) u113 113),Z4137,Z817⟩,⟨Z1222,(R u126 Z3220 126),Z1222,Z1222⟩,⟨(R (R u93 Z1499 93) u125 125),Z3614,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩⟩,⟨⟨Z620,Z2233,Z3952,Z620⟩,⟨(R u18 Z971 18),(R u126 Z2794 126),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u18 Z1296 18),(R u127 (R u126 Z3291 126) 127),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u127 Z1589 127),Z3688,(R u127 Z1589 127),(R u127 Z1589 127)⟩⟩⟩,⟨⟨⟨Z317,(R u34 Z1814 34),Z3826,Z317⟩,⟨Z777,Z2344,Z4039,Z777⟩,⟨(R u82 Z1107 82),(R u121 Z2942 121),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1392,Z3432,Z1392,Z1392⟩⟩,⟨⟨(R u1 Z426 1),Z2021,Z3897,(R u1 Z426 1)⟩,⟨Z796,Z2463,(R u97 Z4096 97),Z796⟩,⟨Z1182,Z3071,Z1182,Z1182⟩,⟨Z1436,Z3542,Z1436,Z1436⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R (R Z2195 u47 47) u59 59),Z3928,(R (R Z564 u67 67) u73 73)⟩,⟨Z823,(R Z2670 u50 50),Z4163,Z823⟩,⟨Z1226,(R u126 (R Z3224 u125 125) 126),Z1226,Z1226⟩,⟨(R (R Z1525 u29 29) u62 62),Z3619,(R (R Z1525 u29 29) u62 62),(R (R Z1525 u29 29) u62 62)⟩⟩,⟨⟨(R u93 Z647 93),Z2247,Z3966,(R u93 Z647 93)⟩,⟨(R u82 Z997 82),(R u127 Z2841 127),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u18 Z1308 18),(R u127 Z3296 127),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z1617,Z3722,Z1617,Z1617⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z1654,Z3760,Z159⟩,⟨Z720,(R u61 (R u45 Z2284 45) 61),Z3975,Z720⟩,⟨(R u82 Z1009 82),(R u127 Z2850 127),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1329 82),Z3318,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z1982 u47 47) u55 55),Z3849,(R (R Z348 u67 67) u69 69)⟩,⟨Z782,(R u127 Z2418 127),(R u97 Z4066 97),Z782⟩,⟨(R u82 Z1121 82),(R (R u121 (R (R Z2964 u105 105) u113 113) 121) u125 125),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z1400,Z3464,Z1400,Z1400⟩⟩,⟨⟨Z518,Z2045,Z3906,Z518⟩,⟨Z808,(R (R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53) u57 57),Z4110,Z808⟩,⟨Z1192,(R Z3095 u59 59),Z1192,Z1192⟩,⟨Z1442,Z3575,Z1442,Z1442⟩⟩,⟨⟨Z612,Z2223,Z3938,Z612⟩,⟨(R u82 Z907 82),(R (R u117 (R Z2748 u113 113) 117) u125 125),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1232,(R u127 Z3251 127),Z1232,Z1232⟩,⟨(R u126 (R u93 Z1533 93) 126),Z3641,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3764,(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R (R Z748 u31 31) u47 47),(R u61 (R u45 Z2295 45) 61),Z4019,(R (R Z748 u31 31) u47 47)⟩,⟨(R u93 Z1051 93),(R (R Z2881 u55 55) u64 64),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1349,Z3333,Z1349,Z1349⟩⟩,⟨⟨Z378,(R Z2009 u99 99),Z3863,Z378⟩,⟨Z786,(R Z2430 u109 109),Z4073,Z786⟩,⟨(R (R Z1153 u31 31) u55 55),(R u126 (R u121 Z2998 121) 126),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1412,Z3489,Z1412,Z1412⟩⟩,⟨⟨Z525,(R u45 Z2077 45),Z3914,Z525⟩,⟨Z813,(R (R Z2641 u99 99) u113 113),Z4120,Z813⟩,⟨Z1202,Z3120,Z1202,Z1202⟩,⟨(R (R u93 Z1495 93) u125 125),Z3582,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩⟩,⟨⟨Z617,Z2229,(R u97 Z3948 97),Z617⟩,⟨Z934,Z2753,Z934,Z934⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u127 Z3261 127),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u126 Z1541 126),Z3683,(R u126 Z1541 126),(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨Z310,(R u34 Z1801 34),Z3792,Z310⟩,⟨Z754,(R u45 Z2331 45),Z4035,Z754⟩,⟨(R u18 Z1087 18),Z2907,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z3341,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z405,Z2016,Z3881,Z405⟩,⟨Z791,(R (R Z2459 u47 47) u64 64),(R u97 Z4082 97),Z791⟩,⟨Z1177,(R u127 (R u121 Z3056 121) 127),Z1177,Z1177⟩,⟨Z1428,Z3536,Z1428,Z1428⟩⟩,⟨⟨Z544,Z2185,Z3923,Z544⟩,⟨Z819,Z2647,Z4139,Z819⟩,⟨Z1223,(R u126 Z3221 126),Z1223,Z1223⟩,⟨Z1500,Z3616,Z1500,Z1500⟩⟩,⟨⟨(R u45 Z622 45),Z2235,Z3957,(R u45 Z622 45)⟩,⟨(R u18 Z972 18),(R u127 (R u117 Z2834 117) 127),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u18 Z1297 18),(R u127 (R u126 Z3292 126) 127),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z3716,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩⟩⟩,⟨⟨⟨Z319,(R u34 Z1906 34),Z3829,Z319⟩,⟨Z778,(R u126 Z2371 126),Z4041,Z778⟩,⟨(R u82 Z1109 82),(R (R u121 (R (R Z2959 u105 105) u113 113) 121) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1393,Z3434,Z1393,Z1393⟩⟩,⟨⟨(R Z484 u2 2),Z2025,Z3900,(R Z484 u2 2)⟩,⟨Z797,Z2465,(R u97 Z4100 97),Z797⟩,⟨Z1184,Z3091,Z1184,Z1184⟩,⟨Z1437,Z3543,Z1437,Z1437⟩⟩,⟨⟨Z565,(R (R Z2196 u47 47) u59 59),Z3929,Z565⟩,⟨Z825,Z2691,Z825,Z825⟩,⟨Z1227,(R u126 (R Z3225 u125 125) 126),Z1227,Z1227⟩,⟨(R u93 Z1527 93),Z3620,(R u93 Z1527 93),(R u93 Z1527 93)⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u109 109),Z2256,(R u97 Z3968 97),(R (R (R Z666 u69 69) u73 73) u109 109)⟩,⟨(R u82 Z998 82),(R u127 (R u117 Z2843 117) 127),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1316 82),(R u127 Z3297 127),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1628 u31 31) u64 64),Z3724,(R (R Z1628 u31 31) u64 64),(R (R Z1628 u31 31) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z1655,Z3761,Z184⟩,⟨Z724,(R u45 Z2285 45),Z3977,Z724⟩,⟨(R u82 Z1011 82),(R u127 Z2852 127),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1331 82),Z3325,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z1983 u47 47) u55 55),Z3858,(R (R Z352 u67 67) u69 69)⟩,⟨Z783,(R u127 Z2425 127),Z4067,Z783⟩,⟨Z1129,Z2965,Z1129,Z1129⟩,⟨Z1401,Z3465,Z1401,Z1401⟩⟩,⟨⟨Z519,Z2047,Z3907,Z519⟩,⟨Z809,Z2604,Z4112,Z809⟩,⟨Z1197,(R (R Z3096 u59 59) u64 64),Z1197,Z1197⟩,⟨Z1444,Z3577,Z1444,Z1444⟩⟩,⟨⟨Z613,Z2224,Z3940,Z613⟩,⟨(R u82 Z910 82),(R (R u117 (R Z2750 u101 101) 117) u125 125),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1233,(R u127 Z3257 127),Z1233,Z1233⟩,⟨(R u126 (R u93 Z1535 93) 126),Z3642,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩⟩⟩,⟨⟨⟨Z300,Z1751,Z3773,Z300⟩,⟨(R (R Z749 u31 31) u47 47),(R u61 (R u45 Z2296 45) 61),(R u97 Z4021 97),(R (R Z749 u31 31) u47 47)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R (R Z2883 u55 55) u64 64),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3335,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z401,(R (R Z2010 u99 99) u101 101),Z3864,Z401⟩,⟨Z787,Z2453,Z4075,Z787⟩,⟨(R (R Z1154 u31 31) u55 55),(R u126 Z3004 126),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1413,Z3493,Z1413,Z1413⟩⟩,⟨⟨Z528,(R u34 Z2126 34),Z3916,Z528⟩,⟨Z814,(R Z2642 u113 113),Z4122,Z814⟩,⟨Z1210,Z3122,Z1210,Z1210⟩,⟨(R (R u93 Z1496 93) u125 125),Z3602,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩⟩,⟨⟨Z618,Z2230,Z3949,Z618⟩,⟨Z935,(R u126 (R u117 Z2781 117) 126),Z935,Z935⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u127 Z3262 127),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 Z1542 126),Z3684,(R u126 Z1542 126),(R u126 Z1542 126)⟩⟩⟩,⟨⟨⟨Z314,(R u34 Z1812 34),Z3794,Z314⟩,⟨Z757,(R u45 Z2333 45),(R u97 Z4037 97),Z757⟩,⟨(R u18 Z1093 18),Z2909,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1389,Z3395,Z1389,Z1389⟩⟩,⟨⟨(R u1 Z414 1),Z2019,Z3895,(R u1 Z414 1)⟩,⟨Z792,(R (R Z2460 u47 47) u64 64),(R u97 Z4086 97),Z792⟩,⟨Z1179,(R u127 (R u121 Z3057 121) 127),Z1179,Z1179⟩,⟨Z1430,Z3539,Z1430,Z1430⟩⟩,⟨⟨Z548,(R (R Z2191 u47 47) u59 59),Z3925,Z548⟩,⟨Z820,Z2652,Z4154,Z820⟩,⟨Z1224,(R u126 Z3222 126),Z1224,Z1224⟩,⟨Z1512,Z3617,Z1512,Z1512⟩⟩,⟨⟨(R u45 Z631 45),Z2240,Z3959,(R u45 Z631 45)⟩,⟨(R u18 Z983 18),(R u127 Z2837 127),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),(R u127 (R u126 Z3293 126) 127),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z3719,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩⟩⟩,⟨⟨⟨Z320,(R u34 Z1910 34),Z3830,Z320⟩,⟨Z779,(R (R (R Z2377 u102 102) u106 106) u109 109),Z4044,Z779⟩,⟨(R u82 Z1113 82),(R (R u121 (R Z2960 u113 113) 121) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1394,Z3439,Z1394,Z1394⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z2026,Z3901,(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨Z804,Z2474,Z4103,Z804⟩,⟨Z1187,(R (R Z3092 u59 59) u64 64),Z1187,Z1187⟩,⟨Z1438,Z3560,Z1438,Z1438⟩⟩,⟨⟨Z588,(R (R Z2217 u99 99) u105 105),Z3931,Z588⟩,⟨Z827,(R (R Z2699 u100 100) u114 114),Z827,Z827⟩,⟨Z1228,(R u126 (R Z3226 u125 125) 126),Z1228,Z1228⟩,⟨(R u93 Z1528 93),Z3632,(R u93 Z1528 93),(R u93 Z1528 93)⟩⟩,⟨⟨Z671,Z2259,Z3969,Z671⟩,⟨(R u82 Z999 82),(R u127 (R u117 Z2846 117) 127),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u82 Z1322 82),(R u127 Z3299 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z1629 u31 31) u64 64),Z3726,(R (R Z1629 u31 31) u64 64),(R (R Z1629 u31 31) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2576210 ok2576210)
