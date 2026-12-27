import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s679385 : Store4 := (node (node (node (node (node (lf 155659) (lf 15638012041) (lf 3440993) (lf 155659)) (node (lf 85772310036618) (lf 68725987057755) (lf 286750) (lf 85772310036618)) (node (lf 15906218155) (lf 7584211047) (lf 16107044950) (lf 15906218155)) (node (lf 2039993) (lf 8658067569) (lf 2039993) (lf 2039993))) (node (node (lf 1138699) (lf 1712331) (lf 3309941) (lf 1138699)) (node (lf 53328528777233) (lf 1876069) (lf 1335350) (lf 53328528777233)) (node (lf 11142328850567661928462) (lf 132506722107568) (lf 15704342624) (lf 11142328850567661928462)) (node (lf 102816283967642) (lf 3391773) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7674638256168252850316) (lf 133604958691475) (lf 3506559) (lf 7674638256168252850316)) (node (lf 1026919682631073954) (lf 66527500754985) (lf 704566) (lf 1026919682631073954)) (node (lf 133602810945683) (lf 1117027413064843444) (lf 136354877866086) (lf 133602810945683)) (node (lf 516127) (lf 3506479) (lf 516127) (lf 516127))) (node (node (lf 30238650327047) (lf 65426781003799) (lf 16241524752) (lf 30238650327047)) (node (lf 1400875) (lf 109412288176133265261609002) (lf 128655343566906) (lf 1400875)) (node (lf 9002857885867424759956) (lf 8389615675) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1745101) (lf 3342661) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1335431) (lf 15772262603) (lf 3309923) (lf 1335431)) (node (lf 8117414155484147122316) (lf 68725987057741) (lf 548894) (lf 8117414155484147122316)) (node (lf 15906349229) (lf 909415) (lf 786522) (lf 15906349229)) (node (lf 33539064422427) (lf 8657969249) (lf 33539064422427) (lf 33539064422427))) (node (node (lf 11476770955) (lf 1712209) (lf 3187075) (lf 11476770955)) (node (lf 352291) (lf 1876195) (lf 1335382) (lf 352291)) (node (lf 7583703081) (lf 134156727763122) (lf 1015904) (lf 7583703081)) (node (lf 68723570860061) (lf 3440927) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 14161191059) (lf 5973385237) (lf 9663963152) (lf 14161191059)) (node (lf 6912663591) (lf 108807751488355205353373736) (lf 15435874358) (lf 6912663591)) (node (lf 1089970077883973778) (lf 7986798647) (lf 136355146301546) (lf 1089970077883973778)) (node (lf 103366442483872) (lf 3506487) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 828750302433935496) (lf 1777753) (lf 10940022812) (lf 828750302433935496)) (node (lf 90068884532266470469812234) (lf 129758144512170) (lf 704579) (lf 90068884532266470469812234)) (node (lf 65424633258007) (lf 114852675792889672658419804) (lf 65424633258007) (lf 65424633258007)) (node (lf 12027736542807803314182) (lf 3162451) (lf 12027736542807803314182) (lf 12027736542807803314182)))) (node (node (node (lf 89070240874630) (lf 6241755211) (lf 3342697) (lf 89070240874630)) (node (lf 10551816850933027127318) (lf 12987084341976316379168) (lf 827422) (lf 10551816850933027127318)) (node (lf 7449485351) (lf 111225898279995991999184976) (lf 15704342618) (lf 7449485351)) (node (lf 94905178124558541550600218) (lf 3293443) (lf 94905178124558541550600218) (lf 94905178124558541550600218))) (node (node (lf 13624500363) (lf 62128917192721) (lf 3416479) (lf 13624500363)) (node (lf 1466531) (lf 108203214782563847118798886) (lf 1876003) (lf 1466531)) (node (lf 11879653521) (lf 68727597867061) (lf 16108003440) (lf 11879653521)) (node (lf 12685058205) (lf 3178789) (lf 12685058205) (lf 12685058205))) (node (node (lf 14161240211) (lf 14295916693) (lf 9664380944) (lf 14161240211)) (node (lf 7046832169) (lf 136904835915977) (lf 16643981366) (lf 7046832169)) (node (lf 12416622771) (lf 113643749955258445950812216) (lf 16107143280) (lf 12416622771)) (node (lf 12349472928) (lf 3440955) (lf 12349472928) (lf 12349472928))) (node (node (lf 972878685320413320) (lf 66526963769431) (lf 10469720092) (lf 972878685320413320)) (node (lf 837764100167843978) (lf 68727060930667) (lf 16107044931) (lf 837764100167843978)) (node (lf 93696104730989123407757334) (lf 1056891) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5436416071) (lf 3539287) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 13355835527) (lf 15906513101) (lf 3457393) (lf 13355835527)) (node (lf 1318945) (lf 13060772240729089523746) (lf 16107044894) (lf 1318945)) (node (lf 7449403407) (lf 132507057856689) (lf 1015898) (lf 7449403407)) (node (lf 102816351084699) (lf 3482023) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 2080497675) (lf 1728595) (lf 3383707) (lf 2080497675)) (node (lf 1482921) (lf 127008761233574) (lf 1982627) (lf 1482921)) (node (lf 1466419) (lf 136905641320629) (lf 1876092) (lf 1466419)) (node (lf 516155) (lf 3359023) (lf 516155) (lf 516155))) (node (node (lf 14295474325) (lf 16443416725) (lf 15369109520) (lf 14295474325)) (node (lf 15637749927) (lf 8855486620552901755048) (lf 12482986042) (lf 15637749927)) (node (lf 12685090997) (lf 136905573990584) (lf 12685090997) (lf 12685090997)) (node (lf 811075) (lf 3350935) (lf 811075) (lf 811075))) (node (node (lf 50031738724379) (lf 16711885001) (lf 128653330300956) (lf 50031738724379)) (node (lf 90673421238059478307651596) (lf 132507057627309) (lf 827478) (lf 90673421238059478307651596)) (node (lf 66524279136297) (lf 1007727) (lf 66524279136297) (lf 66524279136297)) (node (lf 15638012103) (lf 3539291) (lf 15638012103) (lf 15638012103))))) (node (node (node (node (lf 9518817198302440800262) (lf 1663051) (lf 3490145) (lf 9518817198302440800262)) (node (lf 85837127663781805736280084) (lf 53332555816989) (lf 1335326) (lf 85837127663781805736280084)) (node (lf 12685025453) (lf 925807) (lf 1982550) (lf 12685025453)) (node (lf 16711622825) (lf 8658067553) (lf 16711622825) (lf 16711622825))) (node (node (lf 1006739467) (lf 1663175) (lf 3375481) (lf 1006739467)) (node (lf 1319069) (lf 827491) (lf 12482723875) (lf 1319069)) (node (lf 11142328850567259275278) (lf 134706483716275) (lf 16107044960) (lf 11142328850567259275278)) (node (lf 1548349) (lf 3490077) (lf 1548349) (lf 1548349))) (node (node (lf 1812127763) (lf 14228807826) (lf 3539327) (lf 1812127763)) (node (lf 1368103) (lf 57731273269289) (lf 737334) (lf 1368103)) (node (lf 133603213598867) (lf 8121147479) (lf 15436054630) (lf 133603213598867)) (node (lf 12685090993) (lf 3522863) (lf 12685090993) (lf 12685090993))) (node (node (lf 47832447049751) (lf 12618104419557713788998) (lf 136349106503696) (lf 47832447049751)) (node (lf 3959791659) (lf 109412288176133265261412394) (lf 131953878499386) (lf 3959791659)) (node (lf 31339772698647) (lf 8255266907) (lf 31339772698647) (lf 31339772698647)) (node (lf 125358554317000) (lf 3211591) (lf 125358554317000) (lf 125358554317000)))) (node (node (node (lf 1204363) (lf 15772246155) (lf 3342691) (lf 1204363)) (node (lf 8117414157133615890572) (lf 68725987057693) (lf 704542) (lf 8117414157133615890572)) (node (lf 15906218125) (lf 1974385) (lf 827482) (lf 15906218125)) (node (lf 32439015923739) (lf 3162371) (lf 32439015923739) (lf 32439015923739))) (node (node (lf 10403045515) (lf 53331750395921) (lf 3219847) (lf 10403045515)) (node (lf 811043) (lf 1908965) (lf 1335386) (lf 811043)) (node (lf 7583703057) (lf 133605831098546) (lf 15436914790) (lf 7583703057)) (node (lf 12685107381) (lf 3473695) (lf 12685107381) (lf 12685107381))) (node (node (lf 10403111059) (lf 14564368595) (lf 9664118800) (lf 10403111059)) (node (lf 92370185240710) (lf 136905372803303) (lf 15704342582) (lf 92370185240710)) (node (lf 1482805) (lf 7986667575) (lf 15704490090) (lf 1482805)) (node (lf 12617973936) (lf 3522871) (lf 12617973936) (lf 12617973936))) (node (node (lf 972878685320429716) (lf 53332287348821) (lf 10469425180) (lf 972878685320429716)) (node (lf 129205167038635) (lf 129758144315562) (lf 737347) (lf 129205167038635)) (node (lf 65424633159703) (lf 114852675792889672658419772) (lf 65424633159703) (lf 65424633159703)) (node (lf 15503794375) (lf 3359063) (lf 15503794375) (lf 15503794375)))) (node (node (node (lf 10134560903) (lf 5436448781) (lf 3391851) (lf 10134560903)) (node (lf 10551816850933027127310) (lf 12987084341976047943712) (lf 1875998) (lf 10551816850933027127310)) (node (lf 2886000655) (lf 111225898279995991999184944) (lf 16107044954) (lf 2886000655)) (node (lf 94905178124557991190806554) (lf 3326211) (lf 94905178124557991190806554) (lf 94905178124557991190806554))) (node (node (lf 15944059559947) (lf 16174948557) (lf 3506557) (lf 15944059559947)) (node (lf 1859747) (lf 108203214782563297027211302) (lf 15436374118) (lf 1859747)) (node (lf 16174686377) (lf 13724918087123332661300) (lf 1982693) (lf 16174686377)) (node (lf 12684992669) (lf 3326245) (lf 12684992669) (lf 12684992669))) (node (node (lf 14161436819) (lf 16443449557) (lf 9664413712) (lf 14161436819)) (node (lf 7046897705) (lf 136904835915945) (lf 1015862) (lf 7046897705)) (node (lf 12685058227) (lf 113643749955258445145505848) (lf 16644980856) (lf 12685058227)) (node (lf 581699) (lf 3473723) (lf 581699) (lf 581699))) (node (node (lf 1269787) (lf 66526426882121) (lf 10469769244) (lf 1269787)) (node (lf 1053936882281627786) (lf 68726792478765) (lf 16643981379) (lf 1053936882281627786)) (node (lf 93696104730988573316399126) (lf 1056887) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7047028807) (lf 3359067) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 11208417415) (lf 15906611405) (lf 3482023) (lf 11208417415)) (node (lf 18144022470673) (lf 133606435250403) (lf 1982494) (lf 18144022470673)) (node (lf 11142112670088564097038) (lf 132506990739664) (lf 827488) (lf 11142112670088564097038)) (node (lf 103366643826858) (lf 3514795) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 2080497671) (lf 50033618231379) (lf 3408255) (lf 2080497671)) (node (lf 1876137) (lf 1908841) (lf 16644333688) (lf 1876137)) (node (lf 32439284441139) (lf 134706483601589) (lf 128658296356966) (lf 32439284441139)) (node (lf 4228341791) (lf 3408175) (lf 4228341791) (lf 4228341791))) (node (node (lf 954862087519248530) (lf 65426915254355) (lf 126453501706256) (lf 954862087519248530)) (node (lf 11879653513) (lf 9150634525732254580904) (lf 12483035194) (lf 11879653513)) (node (lf 16443187381) (lf 136904768684216) (lf 16443187381) (lf 16443187381)) (node (lf 11953940565911115726914) (lf 3547567) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 32437673615379) (lf 12765696388745191374922) (lf 131951865233436) (lf 32437673615379)) (node (lf 11879686315) (lf 1067481769849749676) (lf 1876054) (lf 11879686315)) (node (lf 1515701) (lf 974959) (lf 1515701) (lf 1515701)) (node (lf 14564335817) (lf 3318163) (lf 14564335817) (lf 14564335817))))) (node (node (node (node (lf 1138823) (lf 12175256454401242972170) (lf 3514795) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 68725718605853) (lf 442398) (lf 85837127663781805736280076)) (node (lf 15906250925) (lf 7449960551) (lf 16643981398) (lf 15906250925)) (node (lf 1531963) (lf 8658034801) (lf 1531963) (lf 1531963))) (node (node (lf 2885804043) (lf 1663119) (lf 3424633) (lf 2885804043)) (node (lf 10805813393) (lf 860261) (lf 12483584058) (lf 10805813393)) (node (lf 1450033) (lf 134156727894226) (lf 1982560) (lf 1450033)) (node (lf 68723570860085) (lf 3359007) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10403094675) (lf 5973385299) (lf 85771570872336) (lf 10403094675)) (node (lf 3691323431) (lf 66528037642281) (lf 786486) (lf 3691323431)) (node (lf 837768498751226002) (lf 8121147447) (lf 131957099724906) (lf 837768498751226002)) (node (lf 12685090977) (lf 3408183) (lf 12685090977) (lf 12685090977))) (node (node (lf 10134634630) (lf 12618104419557713788950) (lf 9664692240) (lf 10134634630)) (node (lf 3959775243) (lf 130307900137643) (lf 136351925076026) (lf 3959775243)) (node (lf 30239992635415) (lf 8255266875) (lf 30239992635415) (lf 30239992635415)) (node (lf 1630279) (lf 3162443) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335435) (lf 1679437) (lf 3424615) (lf 1335435)) (node (lf 17044242358287) (lf 12987084341976316444752) (lf 737310) (lf 17044242358287)) (node (lf 3288686607) (lf 62129722695761) (lf 1876058) (lf 3288686607)) (node (lf 94905178124558541550665770) (lf 3187075) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 11476885643) (lf 62128917192777) (lf 3375485) (lf 11476885643)) (node (lf 1368227) (lf 1941733) (lf 786467) (lf 1368227)) (node (lf 11879686289) (lf 2007157) (lf 15705350250) (lf 11879686289)) (node (lf 12685107373) (lf 3490079) (lf 12685107373) (lf 12685107373))) (node (node (lf 14161207443) (lf 14832804051) (lf 102264245534736) (lf 14161207443)) (node (lf 1384489) (lf 132506789404873) (lf 16107044918) (lf 1384489)) (node (lf 7852204085) (lf 2039929) (lf 16242311280) (lf 7852204085)) (node (lf 12617973920) (lf 3359035) (lf 12617973920) (lf 12617973920))) (node (node (lf 972878684649324680) (lf 66526426882133) (lf 102265050841116) (lf 972878684649324680)) (node (lf 129204227498123) (lf 129207784521898) (lf 786499) (lf 129204227498123)) (node (lf 93696104730989123407855654) (lf 114852675792889672658288700) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15503777927) (lf 3424599) (lf 15503777927) (lf 15503777927)))) (node (node (node (lf 11208302727) (lf 6241755149) (lf 3457387) (lf 11208302727)) (node (lf 10551816850933027094542) (lf 1859683) (lf 15435874334) (lf 10551816850933027094542)) (node (lf 7449436199) (lf 111225898279995991998988336) (lf 1982554) (lf 7449436199)) (node (lf 103916399648939) (lf 3350935) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 1171471) (lf 16174948553) (lf 3539325) (lf 1171471)) (node (lf 10773348927599370633250) (lf 127558852821190) (lf 15704809578) (lf 10773348927599370633250)) (node (lf 16174686353) (lf 13724936101521842143284) (lf 16643981413) (lf 16174686353)) (node (lf 851282596235411612) (lf 3162411) (lf 851282596235411612) (lf 851282596235411612))) (node (node (lf 1220629) (lf 14564368533) (lf 9664462864) (lf 1220629)) (node (lf 11879653543) (lf 136905372803273) (lf 12482797626) (lf 11879653543)) (node (lf 12148170901) (lf 136905574121688) (lf 1982588) (lf 12148170901)) (node (lf 614467) (lf 3506491) (lf 614467) (lf 614467))) (node (node (lf 32437673631771) (lf 66526963769417) (lf 15369207836) (lf 32437673631771)) (node (lf 1417261) (lf 132507057873101) (lf 737366) (lf 1417261)) (node (lf 1515577) (lf 1056879) (lf 1515577) (lf 1515577)) (node (lf 5973352521) (lf 3391835) (lf 5973352521) (lf 5973352521)))) (node (node (node (lf 13356032135) (lf 15906480269) (lf 3506545) (lf 13356032135)) (node (lf 53328528793629) (lf 1053968771944571042) (lf 16643981342) (lf 53328528793629)) (node (lf 11142328850567661961254) (lf 132506990739632) (lf 1876064) (lf 11142328850567661961254)) (node (lf 103366643826842) (lf 3547567) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 79174434898054) (lf 50033618214931) (lf 3441023) (lf 79174434898054)) (node (lf 1482925) (lf 66528037642343) (lf 1335420) (lf 1482925)) (node (lf 32439284424723) (lf 136905641074869) (lf 131956831289446) (lf 32439284424723)) (node (lf 516151) (lf 3440943) (lf 516151) (lf 516151))) (node (node (lf 1237015) (lf 48934106587159) (lf 128652524994576) (lf 1237015)) (node (lf 15637815465) (lf 9150666052578913616040) (lf 12483076154) (lf 15637815465)) (node (lf 16443220149) (lf 8389615723) (lf 16443220149) (lf 16443220149)) (node (lf 1679561) (lf 3178821) (lf 1679561) (lf 1679561))) (node (node (lf 32437673615371) (lf 12765696388745191374874) (lf 136349911810076) (lf 32437673615371)) (node (lf 12684992683) (lf 1080994217999302828) (lf 15435874390) (lf 12684992683)) (node (lf 1515689) (lf 14093889000144529899582) (lf 1515689) (lf 1515689)) (node (lf 15638077641) (lf 3375457) (lf 15638077641) (lf 15638077641))))) (node (node (node (node (lf 1204359) (lf 12175328511995280900106) (lf 3539297) (lf 1204359)) (node (lf 8117288054694580748428) (lf 68725987057749) (lf 12482723870) (lf 8117288054694580748428)) (node (lf 12684992653) (lf 909419) (lf 1015894) (lf 12684992653)) (node (lf 33539064487979) (lf 8658034785) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 5033385995) (lf 114362766901390) (lf 3449251) (lf 5033385995)) (node (lf 1319057) (lf 958565) (lf 704547) (lf 1319057)) (node (lf 7583703085) (lf 134156727894194) (lf 16643981408) (lf 7583703085)) (node (lf 68723570860077) (lf 3408159) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 12013707411) (lf 7852466261) (lf 9663922192) (lf 12013707411)) (node (lf 3691307015) (lf 108807751456828358694338600) (lf 1876022) (lf 3691307015)) (node (lf 1089973376486105250) (lf 7986798679) (lf 16242262122) (lf 1089973376486105250)) (node (lf 12685025441) (lf 3424567) (lf 12685025441) (lf 12685025441))) (node (node (lf 14563942549) (lf 12618104419557713690646) (lf 10469228572) (lf 14563942549)) (node (lf 7181131819) (lf 129758144512202) (lf 12483264570) (lf 7181131819)) (node (lf 65424633258023) (lf 8255135803) (lf 65424633258023) (lf 65424633258023)) (node (lf 12027664485213765386246) (lf 3293515) (lf 12027664485213765386246) (lf 12027664485213765386246)))) (node (node (node (lf 1335443) (lf 5436448843) (lf 3178857) (lf 1335443)) (node (lf 10551681742394114621454) (lf 12987084341976316444704) (lf 786462) (lf 10551681742394114621454)) (node (lf 7449485355) (lf 62129722695729) (lf 15435874394) (lf 7449485355)) (node (lf 94905178124558541550665754) (lf 3195139) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 13624369291) (lf 53331750363153) (lf 3391869) (lf 13624369291)) (node (lf 1400995) (lf 2007269) (lf 1335392) (lf 1400995)) (node (lf 16174686381) (lf 68727597867093) (lf 16107044965) (lf 16174686381)) (node (lf 12685107357) (lf 3522847) (lf 12685107357) (lf 12685107357))) (node (node (lf 12013756563) (lf 16443416787) (lf 9664225296) (lf 12013756563)) (node (lf 3825606697) (lf 132506789404841) (lf 1982518) (lf 3825606697)) (node (lf 7852236853) (lf 113643749955258445950943320) (lf 136355548954736) (lf 7852236853)) (node (lf 12617908384) (lf 3391803) (lf 12617908384) (lf 12617908384))) (node (node (lf 972878685320429704) (lf 53332287348809) (lf 10469687324) (lf 972878685320429704)) (node (lf 129205167022219) (lf 1941613) (lf 1876035) (lf 129205167022219)) (node (lf 93696104730989123407855638) (lf 114852675792889672121417788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 126457260597382) (lf 3490135) (lf 126457260597382) (lf 126457260597382)))) (node (node (node (lf 11208351879) (lf 15906480331) (lf 3375473) (lf 11208351879)) (node (lf 10551816850382935736334) (lf 13060754226330580041762) (lf 15704342558) (lf 10551816850382935736334)) (node (lf 7449436175) (lf 111225898279995991730552880) (lf 16643981402) (lf 7449436175)) (node (lf 103916399648923) (lf 3449251) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 2080514063) (lf 16174948497) (lf 3359103) (lf 2080514063)) (node (lf 1417385) (lf 127558852821158) (lf 16107044899) (lf 1417385)) (node (lf 1080961228892078224) (lf 136905641320661) (lf 16644874360) (lf 1080961228892078224)) (node (lf 4228341815) (lf 3375405) (lf 4228341815) (lf 4228341815))) (node (node (lf 12147990677) (lf 16443482325) (lf 9664503824) (lf 12147990677)) (node (lf 12416524455) (lf 136905372803241) (lf 12482953274) (lf 12416524455)) (node (lf 16443154611) (lf 136905574121656) (lf 16644014200) (lf 16443154611)) (node (lf 680003) (lf 3522875) (lf 680003) (lf 680003))) (node (node (lf 50029859676187) (lf 16711885013) (lf 126454307012636) (lf 50029859676187)) (node (lf 4094009387) (lf 132507057873069) (lf 786518) (lf 4094009387)) (node (lf 66524279136309) (lf 1007735) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564270279) (lf 3490139) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 900812294115631238) (lf 14027415751) (lf 3539313) (lf 900812294115631238)) (node (lf 53328528793617) (lf 1089997568963535010) (lf 1015838) (lf 53328528793617)) (node (lf 11142328850567661961230) (lf 132506990543024) (lf 15435874400) (lf 11142328850567661961230)) (node (lf 103366643761306) (lf 3383707) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7674638247921714299016) (lf 12470386349580669698066) (lf 3473791) (lf 7674638247921714299016)) (node (lf 1876141) (lf 66527500755017) (lf 12482723894) (lf 1876141)) (node (lf 133603213615283) (lf 1103514964915290292) (lf 16242229350) (lf 133603213615283)) (node (lf 4228309023) (lf 3457327) (lf 4228309023) (lf 4228309023))) (node (node (lf 30238650327059) (lf 65426915254295) (lf 131951059927056) (lf 30238650327059)) (node (lf 15637881001) (lf 1925227) (lf 15369453626) (lf 15637881001)) (node (lf 16443154581) (lf 8389615707) (lf 16443154581) (lf 16443154581)) (node (lf 1745097) (lf 3293509) (lf 1745097) (lf 1745097))) (node (node (lf 50031738740763) (lf 12765696388745191309338) (lf 10469998620) (lf 50031738740763)) (node (lf 11611234445) (lf 7584211051) (lf 15704342614) (lf 11611234445)) (node (lf 16711622825) (lf 8658067577) (lf 16711622825) (lf 16711622825)) (node (lf 15638143177) (lf 3408225) (lf 15638143177) (lf 15638143177))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x156618483030a79 0xef21d2c4390749 0x109c21243bd884e 0x156e03f84da884b) (w 0xee22aec29b0569 0xe941fe43b98872 0xe7c21b837c8abf 0x158621c8436873f)) (q (w 0xa4c2b1c37d07fa 0xf3621c83cc8acb 0x108a2b3c03708b5 0x36416e45618ac2) (w 0x10dc21c84168ad3 0x15ae1ce83ae886f 0x110a2b6c44106f9 0xebe1d7837d073a))) (q (q (w 0xeae1df841b0755 0x15be1b1836509b1 0x14f617f83050a79 0x13422b8c07f0125) (w 0x13022b9c3430696 0x15d62b98505068a 0x422bbc0e7023d 0xd022bcc0b10286)) (q (w 0x6941b5457b82b6 0xc4a2bec37f0662 0x512162c129058a 0x5ec060457f82a2) (w 0x10bc21883fe8b03 0x161620284028b07 0xa421cbc397078d 0x23e04785878abe)))) (q (q (q (w 0xff41f9c43907e5 0x13641af84e68b13 0xf3e21883ce8b17 0x12ac008458d874e) (w 0x163e1f9842c8957 0x42257c4af0021 0xe541f044a5894a 0xdf22c8c3b303b6)) (q (w 0x5f42c0443d887a 0xefe1cc83be8b03 0xfb22c9c139031d 0x10e41f543ed884e) (w 0x10e61cb83a887d7 0x1656242834b0915 0xf0a250c4a10021 0xd2c26943c3873a))) (q (q (w 0x130413884d08b2f 0x10c42174599898a 0xeb61cd83ac8b37 0xe6e1cd84030521) (w 0x160629c84bd0b01 0x12a627d84a90181 0x3021eec3dd03b5 0x139225ec539097a)) (q (w 0x12722cec4d70686 0xeca1a1c48b0686 0x66a1cac0b5072a 0xece0d681cb01f6) (w 0x167e0ce802d0335 0xba22d0c3cf0789 0x10c41fa45a38536 0x169e14d832a8b4b))))) (q (q (q (q (w 0x16a62a182cb0aa1 0x16ae28082cb09f9 0x16b61c1837f0a4d 0x16be1c283890a4d) (w 0x73a1dec3bd078d 0xd9c28843c7825e 0x121a2b7c56f09c2 0x16ce0e085b18372)) (q (w 0x16d624c82ff092d 0x142202dc15500b5 0x2522dbc47300ee 0x16e60e081210756) (w 0xc7c18e81fd05b5 0xc14180854485b7 0xc1620284408603 0x153a220c3af0129))) (q (q (w 0x16be2d78523070e 0x16ee15582af06ad 0x7ee0fd81ff0641 0x15121ccc3990831) (w 0x148220cc303060e 0xa142844545860e 0xbaa2dec4730a52 0x6422dfc0fd0212)) (q (w 0x136a2e0c1a901ce 0x10c41e245c3833a 0x171609c819a878b 0x6d225cc4b90021) (w 0xf3421145c782b2 0xbee15682fa8b93 0xe2a1dec3bd02d9 0x2d400183b10852)))) (q (q (q (w 0xe341c580028b97 0xe36196836a8717 0xf5a11ac23503c5 0xaa414f439d873a) (w 0xdc22a429f8166 0x16862d0818c87af 0x104a20ac41b0829 0xe740c644138862)) (q (w 0xfa621483e88837 0xdba1f2c42907c9 0xbc418a45cd85e2 0x1036213840c862b) (w 0xfd2213c1f703c5 0x5640e743c5878a 0x4f42e5415983a2 0x164405a45cf8276))) (q (q (w 0x17461ce818e8b23 0xa4a14ec2a90539 0x101420e45d38462 0x95e12b8324883b) (w 0x37e1aa80df06b1 0xa3a2eac0370895 0x10c41d345d78abe 0xdf42b083508bb3)) (q (w 0x15862b1828e86a3 0xdf413d85a50875 0x2522edc3830502 0xc822eec16f0872) (w 0x6ec04845df8596 0x28c0e645e180fe 0xfd62ec83f48bc7 0x7ec18e82f903c5)))))) (q (q (q (q (q (w 0x6ec03a809085f3 0xd7c140827e8bb3 0x9f42c4828e8bcb 0x100e20e84028b13) (w 0xada20ec43902dd 0xc141f74439859e 0x99e133830586fa 0x15822f3c43b06f9)) (q (w 0x6bc2f145e98502 0x10bc218843a8bd7 0xf861f081da885f 0xfba21dc35f0bd1) (w 0x10bc1b743ef880a 0x6fc133442f86fa 0x3bc2bc426780c6 0x17b61ce84428bd3))) (q (q (w 0x2422f7c37d0326 0xf6c1e545f18abe 0xdf40b784430797 0x174603f85d087b7) (w 0x89a2f9c1a9031d 0x9a414741ef83de 0x17de03180908beb 0x99221bc43706f9)) (q (w 0xd6a1f6c40107da 0x100616982b701ae 0x15a615a85690571 0x9fa1aac2cb06a9) (w 0xf7c0ed45f980fe 0xcac0ab834083b7 0x10141fb43df864a 0x17b62f6837c87ef)))) (q (q (q (w 0x63a2fdc06302dd 0x3f407845ed8bda 0xb2c18d45fd832a 0x16e023805a8637) (w 0x32a14ec0b30539 0xabc19f40cb815a 0x5260588148867f 0x3ca078c0af01e1)) (q (w 0x2c40a340f3815e 0x5160588144828f 0xd022bdc2af0af5 0xaac16c4341855e) (w 0xb7615582dc85b3 0x15fa17ec2ad05f9 0x2c42fe457f8162 0xcd615383348bfb))) (q (q (w 0x81a2bec3610af9 0x754102420783aa 0x2a605480e8840b 0xb22074c2a5058d) (w 0xa9c19942c7854a 0x75e0eb823e854f 0x79a0f4c1d303d1 0x2ac14b41d383a6)) (q (w 0x2ae055829883cf 0x174a11fc3850589 0x6fc2fb42978712 0xb161b085c08533) (w 0x1772164c35f0bb5 0xd2c1334333837e 0xe461c8800284cf 0xa1c9c3930005))))) (q (q (q (q (w 0xec405a4003871e 0x3e61db80f8816b 0xdf21c7c44306f9 0x10c41d0437d887e) (w 0xe8e20283a28743 0xa1d8c4290769 0xfec1f340038856 0xe461fd8390876b)) (q (w 0xe4a0edc3fb03b5 0x2b4008439387b2 0x2ce0598010815b 0x42057c0af0021) (w 0x120c00840b18162 0xf662598010876f 0x421f3c4690021 0x12d400843fb8976))) (q (q (w 0x2600480c08023 0x302006c00d0181 0x7640f3400f801e 0x2ae0ec80aa8183) (w 0x2aa060c2a30181 0xc0c11f40ab8546 0x79e0dc82c483b3 0x17ca11fc3830875)) (q (w 0x2405842a380f2 0xb042c840b1801a 0x1dc14c42bf857e 0x93612682568583) (w 0x93e193824f0655 0x1e41b7858f04fd 0x90a12bc1a9050a 0x8e419442c580a6)))) (q (q (q (w 0x10a6178842e880b 0x10ae2b683ad0121 0x732218c42d06d9 0xfd413e443b82ea) (w 0xbb408082fc887f 0x4bc0d681ce8887 0xc4621b831088d3 0x10de03b828504f9)) (q (w 0xcd2241c29b05cd 0xcd61a78353029a 0xc9a208c3950821 0x7e415b44b3865a) (w 0xfb414744b58572 0x12ee2c3809087db 0x67a2c7c13902dd 0x12ca2c8c1ad01d6))) (q (q (w 0x10fc04844b3852a 0x170609a81d0887f 0xdba1cdc39b0ad9 0x32a2c1c2910b06) (w 0x7615b82b5003a 0xb9a2e9c26906b1 0xb4415a45db85ea 0x9e413b81e28bbb)) (q (w 0x17ce0c081d084ef 0x5222fbc18106b5 0x17fe0cd819f009e 0xa4a300c4010039) (w 0x4fc19442938b0a 0xb1419343298672 0xbd40f142c5864a 0x181610481e28c07))))))) (q (q (q (q (q (q (w 0x81a303c10101e1 0x9c103c3dd07ca 0x176e10485da87cb 0x78a304c0630129) (w 0x1084153460b8482 0xfdc13f42a783b6 0x91c153460d8ada 0x53e1b78369029e)) (q (w 0x1782119c2330469 0x5740e6423580c6 0xa6c1658600848f 0x183e2ed81e2854f) (w 0x72308c139064d 0x7fc2b446138596 0x60c1ad4569856a 0x7ac2ee461585a6))) (q (q (w 0xa5c20183168bbb 0xe740c842978462 0xcfe129833e862f 0x2b600d804d0159) (w 0x134a201c35f0985 0xa6c17646178502 0xc5617f83148c33 0xe4a2e6c35d0b99)) (q (w 0x17e230dc07b00fa 0x3425045f986ce 0x132a250c4c7001e 0x1574267461d860e) (w 0x187426481f703fe 0x24250461f8612 0x94c12583248943 0x188618484c88497)))) (q (q (q (w 0x188414d824b0c1d 0x187430f84c7099e 0x187418184cc8c3b 0x187e14d824a8c3b) (w 0x1282310c099039d 0x5f40e844a1898e 0x5ec0e644c78262 0x6cc0d884a08c47)) (q (w 0x120c14d84428c4b 0x4fc19c83268887 0x6b40d584a08c4f 0x67c027819a8c53) (w 0x18b61fe828e8c57 0x1282317c07903cd 0x24a318c17b02fa 0x284233463380ee))) (q (q (w 0x10b41e681e68c6b 0x5120f3c1a90b9a 0x18de195832502ae 0x32a07bc0f70b95) (w 0xad615a82b901b2 0x181e176860705cd 0x2d231cc5bb0a6d 0x6415c43b18762)) (q (w 0x32428f4017802e 0x35c12983568033 0x35e15b801d0c02 0x6dc09d81a50319) (w 0x6de0fd86028277 0x7ee174821705d9 0x7060e081bd0909 0xba210bc24b0589))))) (q (q (q (q (w 0xd2c27a424b85ee 0x6041ac46038986 0x18c1994217842e 0x106e20d838e8667) (w 0x14cc00680090971 0x3400484a48973 0xeda252c00f09be 0x3c2498009001a)) (q (w 0x93c2bd463b8926 0x86417d457b864e 0xae210cc31d0642 0xa0c23f42fb8536) (w 0x102c060463d8502 0x6f42624395872a 0x11c41458518837b 0xaec15b463d8c7a))) (q (q (w 0x101619684048c7f 0x18fa2dec63d0b79 0x5fc0e8463d852a 0x190615e83128c7f) (w 0x1252321c2cb0639 0xbc418846458596 0x126424b85b50702 0x16d607382e08623)) (q (w 0x1572323c2810919 0x12620fbc1ff03ee 0x2c30341ff8606 0x192e2f481450c93) (w 0xa6c192832b0672 0x98c1af83048c9b 0x12140e0834b091a 0x7ec134864d0472)))) (q (q (q (w 0x127c1c0848b0536 0x124c30f81e30412 0x78c2ed81ff0932 0x79414d84930c3e) (w 0x18ea182c1eb03da 0x100614d83390802 0x110c14d81e10589 0xd5402983b70416)) (q (w 0xa6c1828401064e 0x824305430583da 0x4040768483076e 0x7ac0f68493060a) (w 0x78c12083b681db 0x3b417681fb0416 0x7ac0f6829b0926 0x7ec104864c81db))) (q (q (w 0x3b4192833703c6 0x7ac0f6829b0926 0x9b413983e481db 0xfcc131827b04fa) (w 0xa141b4842d07d6 0x1234044835f08ce 0x122c248848900a2 0xcb41a0815d0472)) (q (w 0xf7c1218049058a 0xbbc10d821d093e 0x82424c8483070a 0x124c0f0820d0bb6) (w 0xd0c24e829b05be 0x119c04c808680a3 0xe741fe82a3051e 0x9c413183f107d6)))))) (q (q (q (q (q (w 0x127c1bf848f0502 0xa424385b306ce 0x82c17685e9005a 0x944120848d076e) (w 0x4e4126848b0472 0xbb2043c29b049e 0xd3a0f0c29b0c96 0x119c15d82a30b92)) (q (w 0x2dc07f8089003a 0xdfc09c80f10bfa 0x8362d8848706be 0xb3c15b80d50641) (w 0x9c4106824b0c76 0x119a106c20b091e 0x95c08581090112 0x127c1af82ef05fa))) (q (q (w 0x2dc16e801c8437 0x83410d85a301e2 0xedc2bc804f090e 0x784101821f0416) (w 0x964246849f06fe 0x21c192832d0676 0x1440f1824d049e 0x122c076849d0686)) (q (w 0xa6c24981ed03d6 0xd841be405183ca 0xbd416681e2810f 0xb740ee844281db) (w 0x1415a41dd81da 0x3c20f0c0510536 0x4fc07841e58c4e 0xcec0ee41eb864e)))) (q (q (q (w 0xb9431d81e503d6 0xae406c84930202 0x784028855d0536 0x776166860e8203) (w 0x15a4036420b8926 0x157415a80150416 0xcec1ef80ad02be 0x7940f5815b0926)) (q (w 0x14415c81e1017a 0x14c0a240ad8536 0xd04168860482bf 0x124c0af8327049e) (w 0x18ec07581010906 0xa6c15c80d9015a 0xad2080c0510aba 0x7860a2815f800e))) (q (q (w 0x3ac0f081010655 0xae406c80ad0c76 0x2b6028855d0536 0x40614d805103c1) (w 0x2a40bb81790761 0x474090816d004a 0xc4c20f83c30796 0x5c01f84470256)) (q (w 0x12141a181c1056a 0x4e41818101030a 0x7f41008341064e 0x120424e82dd03be) (w 0x30c15d82df0922 0x1442ae82b901b2 0x127c24c838105de 0x42c08280f5017a))))) (q (q (q (q (w 0x2b417481fb05fa 0xb2424740178536 0x80c24281c10696 0x123411c848b05da) (w 0xb440f18337064a 0x2b40fd80510aba 0x5c18184930536 0x1b200bc49f0932)) (q (w 0xae415a801b002a 0x187c127815102aa 0x5c12580ed0c76 0x157415c80d90926) (w 0xa6c05682e900a2 0x9c41ad849c802b 0xe1c2ab401784d2 0x183200dc5ad0a52))) (q (q (w 0x67a01fc1b900f2 0x9c431c4051835a 0x6c431d40a98a3a 0x4bc31d40ad8366) (w 0xd2432240d98266 0x126a076c4850686 0x6da080c495002a 0xd6c10c835704a6)) (q (w 0x6040d781cc82ef 0x16c0d78144830b 0x4bc2504047808e 0x4c425041b78266) (w 0x15c03841df825a 0x4e4196816080af 0x20c0c7836d00aa 0x6a41d083cf0b36)))) (q (q (q (w 0xc1c2bb405586c2 0x616051818480e3 0x2c20f0c3810629 0xd8409d40b1801e) (w 0x7961c085cc8277 0x16d2023c155008d 0x75410341eb86ca 0x79e1c081e683ab)) (q (w 0xafa0fec0bf05f1 0xd9c01f4207854a 0x82e1af8436807f 0x18220ddc1bb0ae1) (w 0xc1c0f541bf837e 0x14a404e847e83d7 0x86e26f84a4841b 0x8761278341064d))) (q (q (w 0x87e15582ad0639 0x90615b84b505b9 0xba4173803101e1 0xc407d80f084af) (w 0x3a2018c5a30906 0x7ec17e40e98822 0x3c1fd425985d2 0x14dc131c009001a)) (q (w 0x9ce00784b884db 0x3c059427b8a66 0x2ce1548009001a 0x18ac0cf802f0101) (w 0x9c0198084805f 0x6ac098863a804f 0x111c0e681d1035a 0x111a019c0990142)))))))) (q (q (q (q (q (q (q (w 0x10141b640a18256 0xfdc216828584fa 0xa8e1af856d073e 0x6bc233817d0065) (w 0xa960d681ab0c76 0xad616783090929 0xc8417782290b05 0x7fc09982b5063a)) (q (w 0x18ec0d18379054a 0xa2c1c181ad0356 0x6bc233849f091e 0xad61af848c83ff) (w 0x68c18e82ef06de 0x6b40d5863b0266 0x8a414883ff0b36 0x123c1458383054a))) (q (q (w 0xafe0d78467093e 0xafc07682b50ad9 0x70411482910b0a 0x119c24f828b0706) (w 0x123c15281ff035e 0x12341af842e857f 0xc8418f80ed05de 0xe0c0d181c1057e)) (q (w 0x6bc233849f0516 0x6ac31d813303fe 0x1232076c48f035a 0xb160e082bf847e) (w 0xb261af839f0861 0x70406f832d091a 0x37e1c182c504d2 0x12742458271057d)))) (q (q (q (w 0x68c0e082a501be 0xa2c0d681ab0c76 0x6bc233849f091e 0x1254242834903fe) (w 0x126c00a849681bf 0x17d41ad42a586ba 0xd0c0bf82d30066 0x10b4219839f0b0a)) (q (w 0x70400a849703ca 0x126c152828b0706 0x7fc076849901be 0x6bc23381a3091e) (w 0x6b40d5863b093e 0xd5c19f835a802b 0x109a019c17f05a6 0x35e165860101ae))) (q (q (w 0x3c00680090021 0x2405740118a5a 0x2cc10e40af801e 0xc24183853a81bf) (w 0x5fe1b2819081db 0x340078009095d 0x1e403f846683ff 0x47c1d581ba80f3)) (q (w 0x14740ff42a58372 0xa9601b82a483ff 0x126c18380e7013e 0xc8215fc54708c2) (w 0xe0404342c5846e 0x9407b40878372 0x17b2012c121023a 0xd7c29440f78372))))) (q (q (q (q (w 0x4f40b942cd8a12 0x149a021c1b90086 0xb4e1a285250672 0x16dc04883f50415) (w 0x7342f1809908e6 0x1fc2e142dd8a12 0xb96284848f00e6 0x15b40c8811502e1)) (q (w 0xea41d683cf072e 0x77400e4171874e 0xc24291851f0536 0x77628e85450606) (w 0xb94215806309ed 0x55c05c833b03ba 0x26426282d3037a 0x14940ae815b039a))) (q (q (w 0xce4292415b891e 0x56e166815b0036 0x140a0eec0c50241 0xcb42e942cd8696) (w 0x7aa169c36d051e 0x2c0a242e585e2 0x4b40e741458bfa 0x42c082804085cf)) (q (w 0x1fc01b80928217 0xc1c07382a485f3 0x81e144820685fb 0xa1e144828707c1) (w 0xac2144c3310729 0xa6c27e43058192 0x13d218ac349059a 0x1054170433186be)))) (q (q (q (w 0xcee140829085c3 0x10e21a0c0a308dd 0x30c06484fd0536 0xd1603e838a8687) (w 0x21a1a7c2cb06ad 0xd8417f82f105c2 0xb8618b838e810f 0x80c27a807f0bc9)) (q (w 0xbd410482ea85ff 0xcac1278242862f 0xd560618172849f 0xa162cd85a50509) (w 0x12a21b2c1b30951 0x73c0e881b302fa 0x6c40bd85e286d3 0xda6051836906ff))) (q (q (w 0x25a0d8c1b106c9 0xd960dc81910b1a 0xcee1c082310675 0x13dc118828b0735) (w 0x4c03243858702 0x5540a8806b00ae 0x1841c540138282 0x184011838a80af)) (q (w 0x6e42ec809300be 0x7d41ee402380ea 0xa4412480230426 0x16140418085051e) (w 0x8e03a83a3075a 0x20e08e81670319 0x5dc1ad825303f9 0x14042d58643069e)))))) (q (q (q (q (q (w 0x20a042c4fd09f6 0xbbc1c640838372 0xdba0a0c5a3042e 0x176c06b41518502) (w 0xb1a06bc29b0aba 0x55615882b303e6 0xf2c09e804301ed 0x20a021c1b9071e)) (q (w 0x5020fec3b9079a 0x8c1ea41418536 0x6e403a828b0322 0x2641a0838306c2) (w 0x8e25384f909d2 0x92627b82138982 0x94e0dc85a102d9 0xc9c2bd82470439))) (q (q (w 0x4e428182478536 0xd84260824904a6 0xc1c27f837b0a0e 0x141a124c30909fa) (w 0xdba109c4f70426 0xbbc0108393050e 0x120c303827500be 0x10b417f835302de)) (q (w 0xf341fb8425072e 0xaec0c683d507a2 0xa6c12382b70272 0x6e425384f909d2) (w 0xe0c26b83610982 0xc1c27f837b0a0e 0x140c282830909fa 0x31c27b84d70426)))) (q (q (q (w 0x135c26082490186 0x13d42b581ba8043 0x140a0ddc2ff07f2 0x92604c81bb0c32) (w 0xf140b6427589ee 0x91c30c813905fe 0x140c143c5070372 0x45c08a827506f6)) (q (w 0x135c260802101c2 0xc1c27f850709ee 0x13da010c30909fa 0x8dc02040238046) (w 0x181c2288029026a 0xbfc01a80370c32 0xf541df83f70236 0x91c09c818d07a6))) (q (q (w 0x141c1b081b90536 0x13fc181850109ae 0x140c18484fd060e 0xa2e03f84f484eb) (w 0x9d408c816306ca 0x135c28383610046 0x1304245802109ee 0xfe42e884f48043)) (q (w 0x91c30c813905fe 0x8e28383610372 0x38408b82490a06 0x13dc24584d70042) (w 0x13f418384ff0a0e 0xef408d40218612 0x22c07f824a8237 0x93400980590952))))) (q (q (q (q (w 0xd0c25a81e30c3e 0x130427d811b0186 0x13f414d85db06f6 0x13fc18185010612) (w 0x3c2009c139060e 0x10418f810b0052 0x11441438135046e 0x4c01a80370232)) (q (w 0x13dc26081b9048e 0x13fc181850106f6 0x68c18484fd060e 0x840d4846f0146) (w 0x140c26b848b0a0e 0xc418c801c8027 0x10ec00940318536 0x6a423780a30346))) (q (q (w 0x4e26b85070042 0x27c0e4813508a1 0x186414381bb02ea 0x5e42e540358a0e) (w 0x140a02cc05f00c2 0x38408b8115006a 0x6a423780a30026 0x130426b80210346)) (q (w 0xdec27b848b0a0e 0xc1c27f83030a02 0x11ba009c30909fa 0x141c05182130352) (w 0x15fc17f86488043 0x68c1e481c907ee 0x91c09c825302da 0xd8426081b90042)))) (q (q (q (w 0xdec27b84d70a0e 0x13f418384ff0536 0x51401140358612 0x91c0e481a302a6) (w 0x135c01a81750042 0x13f418384ff09ee 0x43c08885030612 0x4e2458013024a)) (q (w 0x4c2d580d70a05 0xc2428084ff09fa 0x4e27d8303060e 0x6e4010c28b0321) (w 0xcbc103402386c2 0xdac1b7857d0562 0x13f417782950192 0x38c30c82eb05da))) (q (q (w 0x13a417f802301c2 0x13041c18361094e 0xe742b683f70a0a 0x10341cf842d071e) (w 0xe0c1b08575087a 0x8e0dc850709ee 0xdc22880a5039d 0x32408e8123024a)) (q (w 0x130426b81b909fa 0x9441268088806b 0xb401486370486 0xa6c30c86070016) (w 0x5cc02c816c8053 0xd406480e5030e 0x13a417f802909fa 0x13040dc84a709f2))))))) (q (q (q (q (q (q (w 0x11bc0d281a70346 0x8c26b85070352 0xf0c2b683f70a0a 0xd842ba838f0796) (w 0x6e428384f70706 0xa2c0bf402389ae 0xd627f80e70372 0x6e408e8125039d)) (q (w 0x17ba02cc1a301ce 0x2260dc807b027a 0xf0c038812506d1 0x6e41c18361071e) (w 0x162045c1a908de 0x114405a80a5018a 0xe401d80370716 0x69c23780890116))) (q (q (w 0x39c09d80350352 0x13e4274802309fe 0xe741e184c1094e 0xe0c1b08575071e) (w 0x135c0dc850709ee 0x48c04681728047 0x122c011850280b3 0x34415840238026)) (q (w 0xe2c20580b50156 0x48c01c803b0726 0xa2045c0c9023a 0x25a014c4d705fe) (w 0xa427e408d82ca 0x6a40d3846f0116 0xb7c14581910346 0x22425384f909d2)))) (q (q (q (w 0x10341e1856d07ee 0xe3c1ce813b087a 0x13040dc838306c2 0x722045c4d70a0e) (w 0xdc22880a50302 0x29608e8123024a 0x1f401c808d0bdd 0x31c06280b50716)) (q (w 0x6a40d3846f014a 0x4ec04580350346 0x2241d683c3073a 0x13e4274856d071e) (w 0xd8426081b9094e 0xd6283838309ae 0x181c00582430c6d 0xcdc2ee81e30412))) (q (q (w 0x13f427d8315042e 0x2e26080350692 0xd840f584b306d5 0x140409a808480fb) (w 0x27c228807d05e2 0x4e40b480950302 0x104c2cd83ad031a 0x6e41dd83c1079e)) (q (w 0xd24283838306c2 0xb940c0808480fb 0xf4c20584150182 0x59c1b2818d0c36) (w 0x48c09280c702d6 0x129c274807d023e 0xd2428383610372 0x14042d582c480fb))))) (q (q (q (q (w 0x10241da82048113 0x30410882810117 0x10b417282e303ca 0x6341e983cd082a) (w 0xbc409381290b9e 0x13e427481250112 0x2361b081b9094e 0x854140808b0181)) (q (w 0x3e41b781eb05c6 0x10b41c1836105e6 0x52c11680e88117 0x12a417881e10626) (w 0x4d4098812d0a02 0x2961c184a709f2 0xbc4172863d0625 0x105404580a50112))) (q (q (w 0x20c06180c507a6 0xd341c181b9023a 0x7f420b834909fa 0xf3c010408386c2) (w 0x114404680830776 0x1f401c803b006e 0xd840dc800b09fe 0xd41a484d70a0e)) (q (w 0x1ec1a2400b8982 0x68c0c085e28043 0x141c00581a908de 0x3340d8400b89ae) (w 0x2742e781c908de 0x25c04980610132 0x129c27c84e90316 0x55201ac4f70372)))) (q (q (q (w 0x2ac1b582b1061e 0x103c05a8409029a 0x184067838b0722 0x60401a817302da) (w 0x13e42748121024a 0x394073834d094e 0xf0c2b683ad01c6 0xe7c216838f0796)) (q (w 0x10c0dc843d081a 0xd8427b83830192 0xacc16181d2806b 0xf8c2e780ab0562) (w 0xe44001818f0812 0x10c01a803b0516 0x13a40a084fd0192 0x38426084a709f2))) (q (q (w 0x39c27f80e301ca 0xe7c216838f073a 0xe0c1b0843d081a 0x77201ac1b909ee) (w 0xe2c0e480b5024a 0x17c03080990302 0x13e427480970126 0x34c1584043894e)) (q (w 0x13f41768025052a 0x5b401482ff00be 0x43401d811302e6 0x6240c3846f0086) (w 0xd40d181a9034a 0xfdc1e183cb081a 0x15b41c7843d075a 0x6e425384f909d2)))))) (q (q (q (q (q (w 0x141c1c183610982 0x13fc07180e501c2 0x135c27b800b01ce 0xb440fb8600804b) (w 0x85c19b81fb03c6 0x941a4831509fa 0x2c07080e709fe 0x13dc26084d709f6)) (q (w 0x31401080b48017 0x4ec02c81a7018e 0xf2c1e185ef031a 0x6e41b0838f073a) (w 0x8c00585028043 0x15a005c48b0026 0xa04151401380be 0x6e407b81390706))) (q (q (w 0x106a011c38306c2 0x960dc830701ce 0xa601d80390721 0xd84140807f0509) (w 0xd840dc807f0b26 0x3ec08282ea806b 0x15e0bb831c8087 0x16629e83010a75)) (q (w 0x17e1ae835f0a21 0xc1c1848101092d 0x1ee246823f00c3 0x8ac18f82ef029d) (w 0xcec148854f0452 0x9bc28b828106be 0x101c138853509e6 0xb0428b407d886a)))) (q (q (q (w 0xe9c2cd82d28107 0x114a044c3a507fa 0xb5c2ac408b806e 0x18b2046c35b0c2a) (w 0x6fc04683a504d2 0x232052c0630882 0x8fc26140b58c3a 0x316134861d0183)) (q (w 0x31e031841d0531 0x162414782610be1 0x97c21f40cd86ee 0x962067c0cd04b6) (w 0xd641ad832305ae 0x34416b805881a3 0x16a02cc35b0c2a 0x16e1ac806d066e))) (q (q (w 0x1452068c34b099d 0xb5c02b40d386be 0x8e413483ec80af 0x38e19c832906b2) (w 0x6fa072c27706b1 0x7b417d40e98bae 0x3c62a283090a3e 0xea4078839706a9)) (q (w 0xd2c01b81bf0882 0xa1429240f180c6 0x14242db82c1074e 0x3e623985290b7a) (w 0x16c06e81f9003d 0x89c14782690bee 0x12ec1d2822907fa 0x133202dc1810122))))) (q (q (q (q (w 0x4fc02d8063036e 0xc6417580ec80b7 0x55c09b8357069e 0x16c0a480b9017a) (w 0xbc002802b00ca 0x13c0cb80810396 0xc0c0c080730332 0x22c03b8444800b)) (q (w 0x18740df8091006e 0x2c40d180590112 0x6042dd8051033e 0xdc052402b827e) (w 0x2c409980b508be 0x16ec0ca81cb01f6 0x162027c3030302 0xac0588063018a))) (q (q (w 0x16ec09f804f00a2 0xcc2b3402b8302 0x6ac04480b1012a 0x16ec028819f0346) (w 0x4dc1a7853e8067 0x72c05c80bd02ae 0x6040198195009e 0x18c26740338612)) (q (w 0x16002802b0066 0x1cc14c85d50125 0x37405880fb00a2 0x55c1b681a30396) (w 0x9a42fb8359065a 0x15b42b0842d075a 0x6042dd8005073e 0x96c2d2820a800b)))) (q (q (q (w 0x1dc31980cd074e 0x180c235802b8baa 0x184a002c0050696 0x15442ef829b0266) (w 0xc0c114854b0a86 0x10ac04783070612 0xd2c03180370aaa 0x134c232851900ee)) (q (w 0x162de800508fe 0x12019c2d70641 0x1605380a30132 0x13e1a78323056d) (w 0x3242a885430b52 0x5cc061855500a3 0x146416083a9072e 0x134c031847f0272))) (q (q (w 0x141b983830712 0x160c080a30132 0xbc17582310621 0x36407d81050932) (w 0xaec06e81570c76 0x72c134801706b2 0x111c1a5801500f6 0x604002849f090a)) (q (w 0x1605380a30132 0x145c045827101d1 0x9c42eb82c0805f 0x16e2a7847b00b3) (w 0x2a4131813f0aa5 0xe941fe828f04e2 0x6fc01b844480cb 0x4cc032408f8582))))))))) (q (q (q (q (q (q (q (q (w 0xa3c2b5807d025e 0x118c2ab83a507fa 0xa3c181827100b6 0xe941d683fd0ada) (w 0x16f400d802f011e 0xa3c2af863280cb 0x166423585d50986 0x23c0ba841c80fb)) (q (w 0x1f4031802f00ca 0x16f42b9801b0272 0x29c051809900cb 0x9c42314091800a) (w 0x1274138807a814b 0x15cc04880a9893e 0x17da002c099000a 0x144c14782cb04d2))) (q (q (w 0xc2418183fd0a1e 0x22c0df8441074a 0xf40f7409180c6 0xb2c16a8203000e) (w 0x23409b85e50102 0x66c0e58073005a 0xecc04481a3033a 0x8a41d385a50302)) (q (w 0xa3c13485f70522 0x16a401ec3a507fa 0xc2418182690bee 0xeb41fe856d051e) (w 0x246048808f074a 0x18cc1d6803d0ad9 0x11ac26985d50986 0xac26940918122)))) (q (q (q (w 0x2441a5860308d6 0x9a42b0402b8b7a 0x28c04c802a8123 0x15a015c005014e) (w 0xca405980578266 0x9f411c85550656 0x18e42de851900ee 0x169423f83b3069a)) (q (w 0x119401b81bf074e 0xe0c1c484d30aa2 0x29c05180990056 0x7a015c0050302) (w 0x11406e806d0402 0x9a400b80070096 0xd2c016807b0102 0x12140ce819b0396))) (q (q (w 0x604015849f002a 0x1405380a30132 0x8e42d38552800f 0x15042ab847d0416) (w 0xc1c18482710a92 0x16941fe856d051e 0x23c1d383a5075a 0x6c2de807d005e)) (q (w 0x16428c401f8ae6 0xae2ab847f09a6 0x15cc0548099003d 0x28c04c8005000e) (w 0xa9c2894005814e 0x32411882690a1e 0xff40b98291051e 0x6fc1d483a5072e))))) (q (q (q (q (w 0x114c28a8063006e 0xd741af85110986 0x1e09c837706e2 0x8c40b980c300a1) (w 0x15541d484bb072e 0x146403182c100ee 0x1c23f84d308ca 0x6041bb83710b7a)) (q (w 0x2ac18240078272 0xa9c20482bb0a1e 0x9ac28981db0bee 0x8c4115822f04d2) (w 0x10341fe8291051e 0x22c0df83a9074a 0x13ac28584530a22 0xd741af84c30a2a))) (q (q (w 0xde41b880a70132 0x4cc019402d86ee 0x8a411884bd0aa2 0x1dc2aa84bb01c6) (w 0x134c232851900c6 0xdc42de802d08fe 0x1400383b306ee 0x60404c80a3014e)) (q (w 0xb615a849e800f 0x130a003c005000e 0xae015835f005e 0xb41b880990b7a) (w 0x29c0518005000e 0x34c2aa40078382 0x8c4138854e805b 0x147a019c291051e)))) (q (q (q (w 0x32425780ef0c32 0x10ac022c0f10a8a 0x50c09c80630696 0x13e165804e8097) (w 0x12c1c085230032 0x5cc10180c30a4a 0xea42d2839704fe 0x16dc1af82c1074e)) (q (w 0x11cc29485bd0a12 0x1314031834b037a 0x12e22a8139091e 0x80c29281430089) (w 0x16941cb827f02e6 0xb0421583a70752 0x16f428485b706be 0xd2c0de84730a52))) (q (q (w 0x4e424784c500c6 0x11622a804b0036 0x31c19980770115 0x11cc09c804502ea) (w 0x13141a581bd091e 0x8e42d3851e808b 0x68c2a282dd0612 0x16dc1af842b01f2)) (q (w 0x18c1a585290a12 0x582025c4c50a4a 0x6ac0ad835900ce 0x16b4291805703fe) (w 0x14741d9804b0702 0x1140de848f0a52 0x26405180a7000e 0x14841ae842a8097)))))) (q (q (q (q (q (w 0x7fc03980eb0a8a 0x5ec00d819d0336 0x12c0c0817d038a 0x6f41a58063008a) (w 0x29c0518099098a 0x116003848f0a52 0x161414780370149 0x18c199816f0792)) (q (w 0xd2c1a384c88097 0x144c1a7850e80a3 0x19e14082c880b3 0xf6a036c3030a25) (w 0xb2c06b40a586ba 0x2be00680ae8157 0x175a05ac2310735 0x9f205ec2c10506))) (q (q (w 0x202061c3f704ba 0x72040c00f001a 0xcfc191804f01aa 0x16ac1a7835b02ae) (w 0x13e28084fd010a 0x83c01c801307b9 0x9f413f8633048a 0x15842d281f50ad6)) (q (w 0x10ac2f3839b071e 0x2f2009c0770506 0xa0c02d408584e2 0x57a02dc47b099a) (w 0xa6c241824f0446 0x15b4061842a818b 0xddc06740c38ac2 0x3ca061c0c30193)))) (q (q (q (w 0x11f2066c19b0b3e 0x20e268849d0106 0x33e232828108a5 0x4a069c647093d) (w 0x2040d040d586be 0x3a430e4081815e 0x60c04640d784d2 0x1fc1b380c2811b)) (q (w 0x5cc08a819281c7 0x11b41a580d481d3 0x135426e84d909ce 0x11b206ac4bf0946) (w 0x38a042c4e5010a 0xdc04580ef819e 0x3be077845281e3 0x1462079c13901ed))) (q (q (w 0x88c15c40f786c2 0x13d403184c281ff 0x43609f80cc8217 0x322087c2690179) (w 0x180c235861700ee 0xa0406140c98696 0x446138823e8187 0x202089c221063d)) (q (w 0x30c26940818162 0x30e1bb834b0c06 0x2cc006861307b1 0x12fa08ac009001e) (w 0xd2c30180c300fe 0xaa4309852a8187 0x78c16a835a822f 0xd9c07b411984ee))))) (q (q (q (q (w 0x167408884e481ef 0x38a088c4e709b2 0x46e28b85570502 0x9fa08ec3490201) (w 0xd8c2a541238b4a 0x141a02fc05f0a32 0xd2426041278b2e 0x125a028c05109fa)) (q (w 0x3c1f3412986c6 0xc6a098c00d0012 0xa04288413b85ea 0xcdc2aa413d8a96) (w 0x4fe13b811906b2 0x3f617480fd04ad 0xc9419380530afd 0x5062ed811880a7))) (q (q (w 0x134132826900d5 0xcac12782390092 0xa3414083348093 0xf8c0f481f103e6) (w 0xe401480030842 0x99411e823b0076 0x99c1f785850846 0x9c4031856d073e)) (q (w 0xa608985be8007 0xfa01cc0fb015d 0xee23384870506 0x742ff82ab0071) (w 0x73c0e6817d02f6 0xd4200ec1af0146 0xbe422e403984e2 0x4a01fc4e1092e)))) (q (q (q (w 0x240654013813a 0x161c319404d8482 0x27c222406b8506 0x2c40664113813a) (w 0x4bc0868133025e 0x2860508498821b 0x50e0a9815d064d 0x155c23e862f0a2d)) (q (w 0x2c20a2c4e50a92 0x2cc2bd8053055e 0x50c165829c80a7 0x5260e381b50432) (w 0x52e1c483830aa1 0x7440d9817d00a5 0x127a0a6c37f039e 0x5ac225414f841a))) (q (q (w 0x4840498097013e 0x37a090c3c30ad6 0x7440be80b18162 0x6ac31140df843e) (w 0x12a403180a482ab 0x18c409c863b0022 0x3340ba817d0b02 0x782052c1af0bd6)) (q (w 0x122c27f8121083e 0x13da093c1270a02 0x50c14a80870696 0x17020abc17b039a) (w 0x18d4223415b814e 0xa4c1e041138226 0x15cc1a7805082bf 0x58e151852482c3))))))) (q (q (q (q (q (q (w 0x344028829b0285 0x3de07b858a81a3 0x3f412c82ad015d 0xdbc2aa41438166) (w 0x38410182eb05de 0xfdc03c82e104fe 0x5961cf842d0ada 0xd20b3c09d0bb1)) (q (w 0xd841c785e7073a 0x47608e848482d3 0x73c10f81af0101 0x4d4263815508d2) (w 0x28c0e7416b814e 0x8a4190416d835e 0x114a0b7c2cf00d6 0xfa40eb417386be))) (q (q (w 0x9140ea83dd0002 0xd7c1d74001851e 0x5ce0b9846482ef 0x131a0bcc3310a0d) (w 0x954023417f814e 0x1740d0806900de 0x11e049809500e6 0x1bc08f826902bd)) (q (w 0x254023805d01c2 0xa5a023c1d1024a 0x111c245849d04e2 0x9ea02ec0a10932) (w 0x56418f810901be 0x1a605382370be6 0x9a42b083830aa9 0x2642b7814906b2)))) (q (q (q (w 0x2a2037c1b502ba 0x3b40374093803e 0x54c0b08093069e 0x2c0e081b502ba) (w 0x28c2de80990ade 0x1d401b836480df 0x11fc24f80e700c6 0x139c269854b08ca)) (q (w 0xe6c0618594812b 0x15ac01f85108143 0xa440508407060e 0xc7c11480950706) (w 0x28c2de806f0212 0x2c0e081d10132 0x9ca01fc1a30ade 0x1f2037c1b3029a))) (q (q (w 0x24c05481390096 0x6c03785bd0226 0x6040bd81c50aea 0x87c005803f02ea) (w 0xfe2b781c100d2 0x39c01b807f06c9 0x123c22a850900c6 0x12e29084c509b6)) (q (w 0x15bc0058069007e 0x12428a403f8346 0xb8409c83ef00fe 0x39c18380250ada) (w 0x2cc031834b0706 0x2b425e821b0022 0x68c2b7837f0c4a 0xd640768090804b))))) (q (q (q (q (w 0x54c0b08093069e 0x2540da838302ba 0x2c01285bd0226 0x71c0e081a30ade) (w 0xfc09a81030386 0x2c01f81350096 0x1ba01fc1a30ade 0x7442f980530a66)) (q (w 0x1261bf80a30366 0x1264289834b0025 0x12dc29784f108f6 0x3bc223404b899a) (w 0x29c0508231089a 0xc341b7406f8132 0x15841468353029e 0x108c216814504e2))) (q (q (w 0xe3c1cf8585073a 0x17cc0ba85750ada 0x16f4025806f03a2 0x15bc0a581a30092) (w 0x1e40f340498016 0x123424b848708ce 0x11e41a584288123 0x53c048809d08d6)) (q (w 0x2562de856f0016 0x792048c091093d 0xe7c2888519085a 0x24406180d501c6) (w 0x942de804b012a 0x1240e381c30206 0x2c2b781a30296 0x1fc1c082e0804b)))) (q (q (q (w 0x142429480e70696 0x131426d848f0a46 0xfc20c80250a42 0x15bc00581c10346) (w 0x14c15f8514804b 0x49409a812f0436 0x28c2f181cf0302 0x9c408d403f86fe)) (q (w 0x6c08885610152 0x73c0c080990aea 0x179a024c00b0396 0x119c24f807900aa) (w 0x1234243863b0b2a 0x38c085844080ab 0x44c06180d501e2 0x18ec0bd8054812b))) (q (q (w 0x119202ac113012a 0x139c24f851905fa 0x44c02a83830a96 0x1240928135025e) (w 0x2c01f85bd0ade 0xf3c01a85468143 0x18c0d48167074e 0x132c270854b08f2)) (q (w 0xdd41838511092e 0xd6005803f0142 0xdfc05183c703fd 0x6040ad8454807f) (w 0xb841b2801b006e 0x1fc01f84730352 0x14a407380630696 0x131426d848f0a12)))))) (q (q (q (q (q (w 0x70401a85450a42 0xd6012856f0016 0xfe2ca80b5088d 0x115c224801308a5) (w 0x8c4222844b089e 0x76414440a18736 0xb9407a80390c82 0x18ec24f849d05e2)) (q (w 0x125c24384910932 0xdf420a83990902 0x14c13d40ad8296 0x1c4320800280a7) (w 0x1124229846305e2 0x1174226844b089e 0xe3c1e1846508be 0x15bc0a5837d0732))) (q (q (w 0x444038813c8007 0xc04f8033006e 0xf0c0568053025a 0x15d42b6838f0b0a) (w 0x73c0ba8181024a 0x15bc1bf80a30bc6 0x4b402940038296 0x73404a818102f6)) (q (w 0x12c03780490122 0x2c0a580030b7a 0x60410e40038ade 0x26429281cd02ae) (w 0x8421582950272 0xd2c03f8381010e 0x142429480e700c6 0x131426d848f0a46)))) (q (q (q (w 0x146c25684ed0a42 0x9401a84190006 0xe00581c10ade 0x3c21681510955) (w 0xbbc1cf800d0012 0x12f407e8383055a 0x18940d980b30696 0x68c07b81c106fe)) (q (w 0x9ac01381d48043 0xec223822b045e 0x1584246849108ce 0xe8c08980950736) (w 0x1a2012c0f70ada 0x4740124027826a 0x9607b82df012a 0xd60708317027d))) (q (q (w 0x18c03a803706ca 0x11fc24f84650302 0x6c273853909a6 0x842de80250706) (w 0x9c0d1800b0382 0xf62010c00301ee 0x3c17680cb01fe 0xab4057800d0012)) (q (w 0xdfc0d980b301fa 0x60416580168077 0x127c054807b092a 0x11dc08784c8802f) (w 0xc2c1a7835900b2 0x4bc17b802880b3 0x54c02c80928053 0x5c2e381b502ba))))) (q (q (q (q (w 0xdec184803b0226 0x2c0e0802106ea 0xc01480f7004e 0x3e4072801a8043) (w 0x11cc070809b062e 0x54c031807f06ca 0xdc0bd837f02ba 0x131426d848f0a12)) (q (w 0x8422a81ff0a3a 0x2c0d180270052 0x14a010c00301ee 0x178c0e78181025e) (w 0x9e010837f0146 0x11940c080350549 0x139c29c849f0a32 0x44c02a83830036))) (q (q (w 0x1240928135025e 0xa62de80f70016 0x8cc08c813b053d 0x45419e83390282) (w 0x3a201ac5bb00b2 0xe9c1d483cf072e 0xbc042807f046a 0x7c03e813900c6)) (q (w 0x44c0978017006a 0x3dc005815b0396 0xc241bd83750b7a 0xc01080270052) (w 0x27405e40178382 0x3c09884ab005f 0x9c4156800d0012 0x18c4059826d04ae)))) (q (q (q (w 0x7a004c17b0302 0x29c1108483028e 0x73c18f82db0132 0x2405f812f05ee) (w 0x5c0c0817b00c2 0x2c0e0802906ea 0x9c010800301ee 0x3607981628013)) (q (w 0x14942dc80ab0031 0x115404c8125006e 0x6040ad81cd0396 0x14740e0800d0036) (w 0x123c03185290a12 0x1492007c4c50696 0x188200bc1cb0062 0x5c40ff85e1025e))) (q (q (w 0x147c00b817502f6 0x6a400783750612 0x16dc23980630696 0x136c24785090a52) (w 0x9c2de8009098a 0x2c0e080f70042 0x2cc02640098006 0x5e0d98142801f)) (q (w 0x111c13882310519 0x6624c80d3093a 0x33c010c09f05f1 0x9e1fb83ad0bf2) (w 0xa6226809f0221 0x42c045809f0881 0x64014802708a6 0x14c09680430406)))))))) (q (q (q (q (q (q (w 0x3dc2ba856d0b0a 0x4b41eb8096804f 0x14240ff806300fe 0x9c26284db091e) (w 0x3dc005856d075a 0x1532013c5af0aea 0x3c07d81050b46 0x9c18185590a62)) (q (w 0x5c2f181cf0302 0xc0e0837f0146 0x8c0b240178012 0x121c08e849f00f2) (w 0x11c2011c0f7091a 0x274062846d02ca 0xc4c2b082d905de 0xaec13482790732))) (q (q (w 0x3441ab835906fa 0x40c0a1815d02a6 0x1bc0c085f3024a 0x52c01180f70096) (w 0x53a018c1c10346 0x38c03c81650546 0x1374009846c806b 0xd425f84a309aa)) (q (w 0x11c40858166806b 0x894020403b89b2 0x40c08385bf0442 0xec01a8153036a) (w 0xc42ba856d075a 0x12c012806f0046 0xc00581c10296 0x5c2de80f70012)))) (q (q (q (w 0xe0400640238346 0x142429485b70696 0x131426d848f0a46 0x2400581c10046) (w 0x68c00b85bd01ee 0x16c0c080888047 0x18c04e802582ce 0x133423d84990aa2)) (q (w 0xc0c036852309c6 0x2c0d1802306ea 0x5c2de80f70012 0x6040bd80268047) (w 0x124025806f039a 0x16f407b800b0296 0xe040d4800c804f 0x14a42db84730696))) (q (q (w 0x136c24785230a12 0x3dc0058027098a 0x6a4012400d8b7a 0x12642a88063013a) (w 0x148c27184cd08f6 0x341ba830300da 0x3dc00b85bd0046 0x70400580030012)) (q (w 0x13e400984f48007 0x1304004c4a709d2 0x1232006c46f0916 0x17141ed40178252) (w 0x143400984748047 0x9615084b109de 0x12a41a583070706 0x18a400884bd0102))))) (q (q (q (q (w 0x6ac0d781ad002a 0xc1c052402780be 0x11a42ba801b0022 0x7041bf80a3030a) (w 0xc1c00940118006 0x13d427f8383059a 0x130425384e909f2 0x434237848b0a0e)) (q (w 0x7340e585bb008a 0xc013805f0302 0x163a018c0110382 0x3340ba803580c6) (w 0x7340e781b701b2 0x17c002815508d2 0x15d40e08003004e 0x10f41cb800d0062))) (q (q (w 0x15d4008805f0382 0xba01dc0310036 0x132c23c854904e2 0xc1c27f84970a22) (w 0x44018801b0076 0x112c04f80c08023 0x642fd84d30b32 0xcea017c5750296)) (q (w 0x13d42808451013e 0xbe017848b0a0e 0x3ec096819b0272 0x15b405283970b0a) (w 0x5b42ba8175087a 0x17c1bf81850bd6 0x52c0e08003004e 0x49a018c0110832)))) (q (q (q (w 0x1dc00980370462 0x13e427a850108a2 0x122c26084a709d2 0x29c022812508de) (w 0x52c02f81cd0396 0x18ec09680188077 0xd431840418296 0x28201ac175019a)) (q (w 0x10401a812d0226 0x16f4002804b039e 0x161421e839702f6 0xec0c085750ada) (w 0x52c00180270062 0x4420c81c100be 0xec0c08575001a 0x440a584190062))) (q (q (w 0xc0e0805f004e 0xcb4308827a800b 0x9b4059803907b6 0xb428680b0801b) (w 0x12a4031800d06be 0x15d400d8175097a 0x5b40db80d908d2 0xdfc05181850bd6)) (q (w 0x55423480808023 0x14418a86128037 0xdc31981770982 0x122c28384f508a2) (w 0x16ec00d804508de 0xc0b581c10302 0x2a4032801e804f 0x15d408980030382)))))) (q (q (q (q (q (w 0x11bc004848a803f 0x7042b08599003e 0x262ba81130b7a 0x44c2de802b0151) (w 0x240bc802b8aea 0x7040088113004e 0x9e002800302d6 0x14e428380070035)) (q (w 0x70400880270706 0x2c400e40118006 0x2cc0c2845908b6 0x14cc057401d86fe) (w 0xccc09c819b0af6 0x12a400e809f006e 0x36423481750166 0x6142f5816d036e))) (q (q (w 0x760d7837f0146 0x13c01b803d0c65 0x122c28384f508a2 0x45c00d804508de) (w 0x16f41bc830b0302 0x704184801d0226 0x5ac008837506f6 0x413f401b8006)) (q (w 0xe942d283fd0416 0x18cc115822f074e 0x114403b803700d6 0x141c27484f909ea) (w 0x6c00f846f0916 0xc2400e85bd0226 0x441ba837906f6 0xb7c00181c102d6)))) (q (q (q (w 0xd7c2b14001800a 0x52c246849f0082 0x36031800c8023 0x171200dc12d03be) (w 0x6c09b802f01d6 0x10f42b683970b0a 0x5d40d7814b000a 0x5b42ba80110bd6)) (q (w 0x41bf8003030a 0xd7c286401b8382 0x7601684bd0162 0x27c063840309a5) (w 0x1cc0cd81730272 0x742c880eb025a 0x140e080110036 0x5b41bf81af0002))) (q (q (w 0x17ac0ba81850aea 0x80c09140118006 0x164402185e700e6 0x13d4254828106be) (w 0x5b42ba80110a0e 0xc0e0837f030a 0x46000814b000a 0x17cc0e681030101)) (q (w 0x6e0c085bb02aa 0x1404118803700d5 0x1144237848b09ea 0x52c04c80a7008a) (w 0x5402081ce803f 0x18a40ba800c804f 0x360e781d1035a 0x4b40ef80250101))))) (q (q (q (q (w 0x242c28027001a 0x15d40aa814b0ada 0x704000801f0036 0xb9a004c0030022) (w 0x24015801d035a 0x7c00d81550296 0xc00881c10002 0x13d41af80128013)) (q (w 0x3625384e909f2 0x11bc24585070982 0x7c00d85750012 0x52c00181c10022) (w 0x168c2ff40098002 0x5b4007810501d6 0x16a007c1af030a 0x3c23d801b013a))) (q (q (w 0x1264280800702aa 0xc0c2ac806d0a62 0x14000814b0012 0xe0401140018006) (w 0x148c0ba80fb0606 0x6b423481cd039e 0x1141af815503fe 0x1424294834b00c6)) (q (w 0x4262848f09ee 0xfa000c1c10006 0x44c24684670506 0x112c04784528007) (w 0x15b40018231075a 0x5a002c1130aca 0x17400182bd0202 0xe0898499093a)))) (q (q (w 0x141d682710105 0x15d4089804b0ada 0xd7c2ba8012800b 0x13e427a80570706) (w 0x141c26084a709d2 0x6d4022801508de 0x4cc0e881cb0146 0x5f405d80b70172)) (w 0xf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,168),(1,5030631840077891451455868015984670),(2,41210936033918086770380521131649720382),(3,1085460426311606334),(5,1523798),(6,21270183525946208735708747505552580637),(10,12685107230),(12,871584749912809564639995813918),(16,86441775180657940555358225),(20,5030498138925616653321043955892255),(21,614065412905752408494908825662),(25,7140022271285145518106149774426129),(31,23928700374649278924840288644434755614),(34,12550676567),(35,214027873831099897881108973244409099810341847161888782),(51,2596457949944826978039925647589436),(54,16107036762),(62,41209232281795982240104057498285375519),(70,136903694557295),(74,253196003856079955128466149407842535718943),(97,3772845134898869610332993735622687),(100,386275982274028300441762398239),(107,4401599830193740116382183577608206),(123,1523835),(137,85771571437601),(144,71947386233504475850367113137064460302),(165,16107184225),(180,330775730830678132695135849689182726742047),(183,2687554246576418987128430411946464244897390606),(185,9664684048),(191,1384593),(194,16711639197),(223,10551929453568162258958),(224,63),(282,86441553801713007995387935),(413,106390084321065885076029457),(450,20771662180298961502338604902979444753),(466,3383583),(470,3514655),(544,2596450522304369688620871469678606),(685,837722313356206107),(688,2596450522304369846279847602012192),(690,2596450522304369846277648041885728),(693,3547423),(694,15790989454925808648254),(698,2031735),(706,3514721),(714,974878),(734,1278045),(753,12617973917),(757,12550865053),(763,16712007896),(799,136901010202784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s679385,get4 s679385 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s679385 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x12342ca8067093d 0xd2c03340098346 0x15442668513001f 0x3c22540118296) (w 0x30c2b2400f88ca 0x4e07b809f0462 0x44009800f08a5 0x17dc19682690012)) (q (w 0x2c0d180dd06ae 0x28c0c285e30c7e 0x260a5817f02fa 0x126424f835f007d) (w 0x252007c14b091a 0x15ac023401781ee 0x5cc20380370462 0x9a40088561051e))) (q (q (w 0x68c1ab85f7065a 0x18fc0e680db01ba 0x5f400b80450192 0x16f4089800f0296) (w 0x460bf80070012 0xdc1c28121080d 0x1dc19d835f0256 0x141c27a850108a2)) (q (w 0x44c007801108de 0x1c0bf80090b7a 0x117c04f82348013 0x1182007c4cd0a26) (w 0x46010846502d2 0x145c22982710025 0x64014800f0022 0x68c2b683ad0b0a)))) (q (q (q (w 0x17ac2f1800b01ee 0x12005c5750296 0x141a002c14b0056 0x1f4002846f001a) (w 0x2c2de81130006 0x1c0a580090aea 0x40bf817d0382 0x13f401b816e8007)) (q (w 0x5423784f508a2 0x26405181b5008a 0x2e409981d10396 0x160bf817d016e) (w 0xe9404683fd0065 0x27c01b81bf01ae 0x1264280845f0502 0x140368551099a))) (q (q (w 0xc1ba83030612 0xe000817f0382 0x72c05180450369 0x6bc2ad400583a2) (w 0xeb40e68473012e 0x11042b680990136 0x4cc29183810606 0x18c1af8037000a)) (w 0x142429484550696 0xc262848f09ee 0x2e405b817d02fe 0x1c10002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h23 h57 h76 h91 h95 h96 h97 h103 h111 h112 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s679385 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u98 Z1841 98),Z3760,(R u1 Z12 1)⟩,⟨(R (R Z666 u79 79) u109 109),Z2332,(R Z3961 u79 79),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1109 82),(R u63 Z2811 63),(R Z4120 u107 107),(R u82 Z1109 82)⟩,⟨(R u96 (R u76 Z1439 76) 96),(R u63 Z3266 63),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩⟩,⟨⟨Z194,(R u111 (R u103 Z1986 103) 111),Z3848,Z194⟩,⟨Z792,Z2541,(R Z3984 u91 91),Z792⟩,⟨(R u23 Z1154 23),(R (R Z2910 u119 119) u128 128),(R Z4136 u112 112),(R u23 Z1154 23)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3452,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z403,Z2100,Z3885,Z403⟩,⟨(R u82 (R Z916 u66 66) 82),Z2656,(R (R Z4039 u91 91) u107 107),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1271,(R Z3017 u126 126),Z4156,Z1271⟩,⟨(R u63 (R u23 Z1573 23) 63),Z3542,(R u63 (R u23 Z1573 23) 63),(R u63 (R u23 Z1573 23) 63)⟩⟩,⟨⟨Z529,Z2186,(R Z3915 u57 57),Z529⟩,⟨Z1023,Z2722,Z4060,Z1023⟩,⟨Z1337,(R u63 Z3128 63),Z1337,Z1337⟩,⟨(R u98 Z1739 98),Z3641,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u103 Z1881 103),Z3773,(R u65 Z26 65)⟩,⟨Z722,Z2343,(R Z3967 u79 79),Z722⟩,⟨(R u82 Z1120 82),(R u63 (R u23 Z2824 23) 63),(R (R Z4124 u109 109) u112 112),(R u82 Z1120 82)⟩,⟨Z1455,(R u63 Z3272 63),Z1455,Z1455⟩⟩,⟨⟨(R u65 Z226 65),Z2011,Z3866,(R u65 Z226 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u82 Z2577 82) 98),(R Z3996 u107 107),(R u18 (R u1 Z836 1) 18)⟩,⟨(R u23 Z1189 23),(R (R Z2961 u123 123) u125 125),(R (R Z4140 u112 112) u126 126),(R u23 Z1189 23)⟩,⟨Z1510,Z3463,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z2132 34),Z3898,(R u65 Z441 65)⟩,⟨(R u23 Z935 23),Z2673,(R Z4044 u91 91),(R u23 Z935 23)⟩,⟨(R Z1285 u91 91),(R u63 Z3036 63),Z4160,(R Z1285 u91 91)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3578,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩,⟨⟨(R u76 Z612 76),Z2223,Z3942,(R u76 Z612 76)⟩,⟨Z1048,(R (R Z2748 u119 119) u125 125),(R Z4081 u107 107),Z1048⟩,⟨Z1357,Z3198,Z1357,Z1357⟩,⟨(R Z1769 u39 39),Z3697,(R Z1769 u39 39),(R Z1769 u39 39)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 Z1910 34),Z3800,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z747 u47 47),(R Z2459 u47 47),(R Z3973 u79 79),(R Z747 u47 47)⟩,⟨(R u23 Z1136 23),Z2880,(R Z4128 u109 109),(R u23 Z1136 23)⟩,⟨Z1471,Z3325,Z1471,Z1471⟩⟩,⟨⟨(R u65 Z239 65),Z2031,Z3875,(R u65 Z239 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2616,Z4002,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u96 Z1225 96),Z2978,Z4146,(R u96 Z1225 96)⟩,⟨(R u96 Z1538 96),Z3488,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2152 98),(R Z3907 u107 107),(R u65 Z450 65)⟩,⟨(R u18 Z983 18),Z2681,(R Z4048 u91 91),(R u18 Z983 18)⟩,⟨(R u82 Z1316 82),Z3094,(R Z4164 u126 126),(R u82 Z1316 82)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z3593,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u76 Z617 76),Z2229,(R Z3951 u109 109),(R u76 Z617 76)⟩,⟨(R Z1070 u87 87),Z2755,Z4095,(R Z1070 u87 87)⟩,⟨Z1366,(R u63 Z3232 63),Z1366,Z1366⟩,⟨(R u34 Z1800 34),Z3724,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1943 98),Z3829,(R u65 Z127 65)⟩,⟨Z777,(R Z2513 u57 57),(R Z3977 u79 79),Z777⟩,⟨(R u23 Z1148 23),Z2898,(R (R Z4132 u109 109) u126 126),(R u23 Z1148 23)⟩,⟨Z1490,Z3335,Z1490,Z1490⟩⟩,⟨⟨(R u23 Z314 23),Z2064,Z3881,(R u23 Z314 23)⟩,⟨(R u82 Z907 82),(R (R Z2646 u119 119) u123 123),(R Z4012 u57 57),(R u82 Z907 82)⟩,⟨Z1235,Z2995,(R Z4152 u126 126),Z1235⟩,⟨(R u63 (R u23 Z1568 23) 63),Z3536,(R u63 (R u23 Z1568 23) 63),(R u63 (R u23 Z1568 23) 63)⟩⟩,⟨⟨(R u76 Z498 76),(R u98 Z2163 98),Z3911,(R u76 Z498 76)⟩,⟨(R u82 Z1000 82),Z2696,(R Z4055 u109 109),(R u82 Z1000 82)⟩,⟨(R u82 Z1325 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3613,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z628,(R u76 Z2269 76),Z3956,Z628⟩,⟨Z1100,Z2795,(R Z4116 u107 107),Z1100⟩,⟨Z1403,(R u63 Z3238 63),Z1403,Z1403⟩,⟨(R u98 Z1828 98),Z3741,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1852,Z3762,(R (R u1 Z18 1) u2 2)⟩,⟨Z694,Z2333,(R Z3962 u79 79),Z694⟩,⟨(R u82 Z1113 82),(R u63 (R u23 Z2815 23) 63),(R (R Z4121 u57 57) u107 107),(R u82 Z1113 82)⟩,⟨(R u76 Z1440 76),(R u63 Z3267 63),(R u76 Z1440 76),(R u76 Z1440 76)⟩⟩,⟨⟨(R u1 Z195 1),(R u111 (R u103 Z1995 103) 111),Z3858,(R u1 Z195 1)⟩,⟨(R u96 (R u76 Z815 76) 96),(R u34 (R u18 Z2551 18) 34),Z3985,(R u96 (R u76 Z815 76) 96)⟩,⟨(R u23 Z1155 23),Z2947,(R Z4137 u112 112),(R u23 Z1155 23)⟩,⟨Z1500,Z3456,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3886,(R u1 Z417 1)⟩,⟨Z917,Z2657,(R (R Z4040 u91 91) u109 109),Z917⟩,⟨Z1280,(R u63 Z3024 63),(R Z4157 u126 126),Z1280⟩,⟨(R u96 Z1643 96),Z3543,(R u96 Z1643 96),(R u96 Z1643 96)⟩⟩,⟨⟨Z531,(R Z2191 u47 47),Z3916,Z531⟩,⟨(R u23 Z1025 23),Z2724,Z4061,(R u23 Z1025 23)⟩,⟨Z1349,(R u63 Z3138 63),Z1349,Z1349⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3644,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u103 Z1894 103),Z3774,(R u65 Z28 65)⟩,⟨Z723,Z2345,(R (R Z3970 u79 79) u107 107),Z723⟩,⟨(R u82 Z1121 82),Z2859,(R Z4125 u109 109),(R u82 Z1121 82)⟩,⟨Z1464,Z3317,Z1464,Z1464⟩⟩,⟨⟨(R u65 Z231 65),Z2026,Z3868,(R u65 Z231 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u82 Z2583 82) 98),(R Z3998 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u23 Z1192 23),(R (R Z2964 u123 123) u125 125),Z4142,(R u23 Z1192 23)⟩,⟨(R u96 Z1527 96),Z3464,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z2145 98),(R Z3901 u91 91),(R u65 Z443 65)⟩,⟨(R (R Z964 u87 87) u91 91),Z2678,(R Z4045 u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1288,(R u63 Z3037 63),(R Z4161 u126 126),Z1288⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z3579,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u76 Z614 76),Z2224,(R Z3944 u91 91),(R u76 Z614 76)⟩,⟨Z1058,(R (R Z2750 u119 119) u125 125),(R Z4083 u109 109),Z1058⟩,⟨Z1361,Z3199,Z1361,Z1361⟩,⟨(R u103 Z1778 103),Z3716,(R u103 Z1778 103),(R u103 Z1778 103)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u34 Z1918 34),Z3803,(R u65 Z116 65)⟩,⟨(R Z748 u47 47),(R Z2460 u47 47),(R Z3974 u79 79),(R Z748 u47 47)⟩,⟨(R u23 Z1141 23),Z2881,(R Z4129 u109 109),(R u23 Z1141 23)⟩,⟨Z1473,Z3327,Z1473,Z1473⟩⟩,⟨⟨Z249,(R u103 Z2040 103),Z3878,Z249⟩,⟨(R u82 (R u65 Z866 65) 82),Z2620,Z4006,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u96 Z1226 96),(R Z2989 u57 57),(R Z4148 u57 57),(R u96 Z1226 96)⟩,⟨(R u96 Z1540 96),Z3496,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2157 98),(R Z3908 u109 109),(R u65 Z452 65)⟩,⟨(R u18 Z985 18),Z2682,(R (R Z4049 u91 91) u126 126),(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),Z3096,(R Z4165 u57 57),(R u82 Z1319 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3594,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z618,Z2231,(R Z3952 u112 112),Z618⟩,⟨(R Z1072 u87 87),Z2762,Z4099,(R Z1072 u87 87)⟩,⟨Z1367,(R u63 Z3233 63),Z1367,Z1367⟩,⟨(R u34 Z1802 34),Z3733,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z1948 98),Z3830,(R u65 Z128 65)⟩,⟨Z779,Z2525,(R (R Z3978 u57 57) u79 79),Z779⟩,⟨(R u23 Z1150 23),(R (R Z2906 u119 119) u128 128),(R Z4133 u112 112),(R u23 Z1150 23)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3337,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u23 Z317 23),Z2065,Z3882,(R u23 Z317 23)⟩,⟨(R u82 Z909 82),Z2647,Z4014,(R u82 Z909 82)⟩,⟨Z1236,Z3001,Z4153,Z1236⟩,⟨(R u63 Z1569 63),Z3538,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨(R Z510 u66 66),Z2173,Z3912,(R Z510 u66 66)⟩,⟨(R u82 Z1008 82),Z2697,(R Z4056 u112 112),(R u82 Z1008 82)⟩,⟨(R u82 Z1329 82),(R (R Z3122 u123 123) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3620,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z630,(R Z2297 u47 47),Z3957,Z630⟩,⟨(R u82 Z1103 82),(R Z2804 u126 126),(R Z4117 u107 107),(R u82 Z1103 82)⟩,⟨(R u96 (R u76 Z1432 76) 96),(R u63 Z3241 63),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R u98 Z1836 98),Z3756,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1874 u39 39),Z3763,(R u65 Z24 65)⟩,⟨Z695,Z2339,(R (R Z3964 u79 79) u91 91),Z695⟩,⟨(R u82 Z1115 82),(R u63 Z2817 63),(R Z4122 u107 107),(R u82 Z1115 82)⟩,⟨Z1447,(R u63 Z3269 63),Z1447,Z1447⟩⟩,⟨⟨(R u1 Z206 1),(R u111 (R u103 Z1999 103) 111),Z3860,(R u1 Z206 1)⟩,⟨(R u96 Z817 96),(R u34 (R u18 Z2557 18) 34),Z3986,(R u96 Z817 96)⟩,⟨Z1182,(R (R Z2959 u123 123) u125 125),(R (R Z4138 u57 57) u112 112),Z1182⟩,⟨Z1507,Z3460,Z1507,Z1507⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z2119 34),Z3896,(R u65 Z437 65)⟩,⟨(R u23 Z922 23),Z2665,(R (R Z4041 u91 91) u112 112),(R u23 Z922 23)⟩,⟨(R Z1282 u91 91),(R u63 Z3025 63),Z4158,(R Z1282 u91 91)⟩,⟨(R u96 Z1644 96),Z3574,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨(R (R (R Z564 u79 79) u91 91) u107 107),(R Z2193 u47 47),(R Z3917 u126 126),(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨(R u23 Z1037 23),Z2736,Z4063,(R u23 Z1037 23)⟩,⟨Z1355,(R u63 Z3139 63),Z1355,Z1355⟩,⟨Z1746,Z3661,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1905,Z3787,(R u65 Z29 65)⟩,⟨Z735,(R Z2456 u47 47),(R (R Z3971 u79 79) u109 109),Z735⟩,⟨(R u23 Z1132 23),Z2871,(R Z4126 u109 109),(R u23 Z1132 23)⟩,⟨Z1469,Z3318,Z1469,Z1469⟩⟩,⟨⟨(R u65 Z237 65),Z2028,Z3873,(R u65 Z237 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2586 82) 98),(R Z3999 u112 112),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u96 Z1222 96),Z2965,Z4144,(R u96 Z1222 96)⟩,⟨(R u96 Z1528 96),Z3465,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2148 98),Z3902,(R u65 Z447 65)⟩,⟨Z970,Z2679,(R Z4046 u91 91),Z970⟩,⟨(R u18 Z1303 18),Z3071,(R Z4162 u57 57),(R u18 Z1303 18)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z3589,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u76 Z615 76),Z2226,Z3945,(R u76 Z615 76)⟩,⟨Z1059,(R (R Z2752 u119 119) u125 125),(R Z4085 u112 112),Z1059⟩,⟨Z1363,Z3200,Z1363,Z1363⟩,⟨(R u103 Z1791 103),Z3719,(R u103 Z1791 103),(R u103 Z1791 103)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z1923 34),Z3806,(R u65 Z117 65)⟩,⟨(R Z749 u47 47),Z2488,(R Z3975 u79 79),(R Z749 u47 47)⟩,⟨(R u23 Z1142 23),Z2883,(R (R Z4130 u57 57) u109 109),(R u23 Z1142 23)⟩,⟨Z1478,Z3328,Z1478,Z1478⟩⟩,⟨⟨Z300,(R u103 Z2043 103),Z3879,Z300⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2641 u119 119) u123 123),Z4008,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u96 Z1228 96),(R Z2990 u57 57),Z4149,(R u96 Z1228 96)⟩,⟨(R Z1551 u126 126),Z3517,(R Z1551 u126 126),(R Z1551 u126 126)⟩⟩,⟨⟨Z459,(R u98 Z2158 98),(R Z3909 u112 112),Z459⟩,⟨(R u82 Z997 82),Z2690,Z4051,(R u82 Z997 82)⟩,⟨(R u82 Z1322 82),(R (R Z3118 u123 123) u128 128),(R (R Z4166 u57 57) u126 126),(R u82 Z1322 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3595,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z621,Z2240,Z3954,Z621⟩,⟨Z1076,Z2782,(R (R Z4114 u107 107) u109 109),Z1076⟩,⟨Z1394,(R u63 Z3234 63),Z1394,Z1394⟩,⟨(R u34 Z1810 34),Z3735,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1950 98),Z3831,(R u65 Z130 65)⟩,⟨Z781,(R Z2537 u97 97),(R Z3979 u79 79),Z781⟩,⟨(R u23 Z1151 23),(R (R Z2907 u119 119) u128 128),(R Z4134 u112 112),(R u23 Z1151 23)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3339,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z2077,Z3883,(R (R Z347 u79 79) u87 87)⟩,⟨(R u82 Z910 82),Z2652,(R Z4016 u126 126),(R u82 Z910 82)⟩,⟨Z1247,Z3007,Z4154,Z1247⟩,⟨(R u63 (R u23 Z1571 23) 63),Z3539,(R u63 (R u23 Z1571 23) 63),(R u63 (R u23 Z1571 23) 63)⟩⟩,⟨⟨Z512,Z2174,Z3913,Z512⟩,⟨(R u82 Z1009 82),Z2699,Z4057,(R u82 Z1009 82)⟩,⟨(R u82 Z1332 82),(R u63 Z3126 63),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1735 98),Z3632,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z632,(R Z2299 u47 47),Z3959,Z632⟩,⟨(R u82 Z1107 82),(R Z2805 u126 126),(R Z4118 u107 107),(R u82 Z1107 82)⟩,⟨(R u96 (R u76 Z1437 76) 96),(R u63 (R Z3247 u47 47) 63),(R u96 (R u76 Z1437 76) 96),(R u96 (R u76 Z1437 76) 96)⟩,⟨(R u98 Z1837 98),Z3758,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1875 u39 39),Z3764,(R u65 Z25 65)⟩,⟨Z719,Z2341,(R Z3965 u79 79),Z719⟩,⟨(R u82 Z1119 82),(R u63 (R u23 Z2821 23) 63),(R (R Z4123 u107 107) u126 126),(R u82 Z1119 82)⟩,⟨Z1452,(R u63 Z3270 63),Z1452,Z1452⟩⟩,⟨⟨(R u1 Z212 1),(R (R u103 Z2007 103) u119 119),Z3861,(R u1 Z212 1)⟩,⟨(R u96 (R u76 Z820 76) 96),(R u34 (R u18 Z2561 18) 34),(R Z3995 u107 107),(R u96 (R u76 Z820 76) 96)⟩,⟨(R u23 Z1186 23),(R (R Z2960 u123 123) u125 125),(R Z4139 u112 112),(R u23 Z1186 23)⟩,⟨Z1509,Z3462,Z1509,Z1509⟩⟩,⟨⟨(R u65 Z440 65),(R u34 Z2131 34),(R Z3897 u79 79),(R u65 Z440 65)⟩,⟨(R u23 Z934 23),Z2671,(R Z4043 u91 91),(R u23 Z934 23)⟩,⟨(R Z1283 u91 91),(R u63 Z3035 63),(R Z4159 u57 57),(R Z1283 u91 91)⟩,⟨(R u96 Z1646 96),Z3575,(R u96 Z1646 96),(R u96 Z1646 96)⟩⟩,⟨⟨(R u76 Z604 76),(R Z2195 u47 47),(R Z3940 u79 79),(R u76 Z604 76)⟩,⟨(R u23 Z1038 23),(R (R Z2747 u119 119) u125 125),(R Z4064 u126 126),(R u23 Z1038 23)⟩,⟨Z1356,(R u63 Z3140 63),Z1356,Z1356⟩,⟨(R Z1768 u39 39),Z3668,(R Z1768 u39 39),(R Z1768 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 Z1906 34),Z3793,(R u65 Z31 65)⟩,⟨(R Z746 u47 47),(R Z2458 u47 47),(R (R Z3972 u79 79) u112 112),(R Z746 u47 47)⟩,⟨(R u23 Z1133 23),Z2872,(R Z4127 u109 109),(R u23 Z1133 23)⟩,⟨Z1470,Z3319,Z1470,Z1470⟩⟩,⟨⟨(R u65 Z238 65),Z2029,Z3874,(R u65 Z238 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u82 Z2587 82) 98),(R Z4000 u112 112),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u96 Z1223 96),Z2977,Z4145,(R u96 Z1223 96)⟩,⟨(R u96 Z1529 96),Z3467,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),Z3904,(R u65 Z449 65)⟩,⟨(R u18 Z981 18),Z2680,(R (R Z4047 u57 57) u91 91),(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),Z3092,Z4163,(R u18 Z1306 18)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z3591,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩⟩,⟨⟨(R u76 Z616 76),Z2228,(R Z3950 u107 107),(R u76 Z616 76)⟩,⟨Z1069,Z2753,Z4088,Z1069⟩,⟨Z1364,Z3201,Z1364,Z1364⟩,⟨(R (R Z1796 u97 97) u107 107),Z3722,(R (R Z1796 u97 97) u107 107),(R (R Z1796 u97 97) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1937 98),Z3826,(R u65 Z126 65)⟩,⟨(R Z750 u47 47),(R Z2512 u57 57),(R Z3976 u79 79),(R Z750 u47 47)⟩,⟨(R u23 Z1145 23),Z2884,(R Z4131 u109 109),(R u23 Z1145 23)⟩,⟨Z1479,Z3333,Z1479,Z1479⟩⟩,⟨⟨(R u23 Z308 23),(R u103 Z2047 103),Z3880,(R u23 Z308 23)⟩,⟨(R u82 Z906 82),(R (R Z2642 u119 119) u123 123),Z4009,(R u82 Z906 82)⟩,⟨(R Z1231 u87 87),Z2994,Z4150,(R Z1231 u87 87)⟩,⟨(R u63 Z1566 63),Z3527,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R u76 Z497 76),(R u98 Z2160 98),Z3910,(R u76 Z497 76)⟩,⟨(R u82 Z998 82),Z2691,(R Z4054 u107 107),(R u82 Z998 82)⟩,⟨(R u82 Z1323 82),(R (R Z3119 u123 123) u128 128),(R Z4167 u126 126),(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3596,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z622,(R u76 Z2265 76),Z3955,Z622⟩,⟨(R u18 Z1081 18),Z2783,(R (R Z4115 u107 107) u112 112),(R u18 Z1081 18)⟩,⟨Z1398,(R u63 Z3237 63),Z1398,Z1398⟩,⟨(R u98 Z1827 98),Z3739,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R u103 Z1985 103),Z3832,(R Z190 u66 66)⟩,⟨Z786,(R Z2538 u97 97),(R (R Z3980 u79 79) u126 126),Z786⟩,⟨(R u23 Z1153 23),(R (R Z2909 u119 119) u128 128),(R Z4135 u112 112),(R u23 Z1153 23)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3341,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z402,(R Z2088 u57 57),Z3884,Z402⟩,⟨(R u82 Z912 82),Z2655,(R Z4034 u91 91),(R u82 Z912 82)⟩,⟨Z1268,(R Z3016 u126 126),(R Z4155 u57 57),Z1268⟩,⟨(R u63 Z1572 63),Z3540,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z524,Z2180,Z3914,Z524⟩,⟨(R u82 Z1011 82),Z2700,Z4058,(R u82 Z1011 82)⟩,⟨(R u82 Z1334 82),(R u63 Z3127 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u98 Z1736 98),Z3639,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z634,(R Z2300 u47 47),(R Z3960 u126 126),Z634⟩,⟨(R u82 Z1108 82),(R u63 Z2808 63),(R Z4119 u107 107),(R u82 Z1108 82)⟩,⟨(R u96 Z1438 96),(R u63 Z3265 63),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u98 Z1839 98),Z3759,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
