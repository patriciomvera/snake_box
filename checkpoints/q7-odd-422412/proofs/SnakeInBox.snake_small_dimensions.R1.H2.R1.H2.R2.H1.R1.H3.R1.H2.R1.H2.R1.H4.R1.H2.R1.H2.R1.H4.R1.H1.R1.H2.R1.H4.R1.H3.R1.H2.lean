import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s1427390 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 108203214782563847118798886) (lf 17314234378) (lf 17314234378)) (node (lf 12081004712) (lf 139104664576181) (lf 12081004712) (lf 12081004712)) (node (lf 178126521466952) (lf 3359023) (lf 178126521466952) (lf 178126521466952)) (lf 1540295949653000214)) (node (node (lf 1187983) (lf 1117024664621465768) (lf 1187983) (lf 1187983)) (node (lf 1917099) (lf 136905573990584) (lf 1917099) (lf 1917099)) (node (lf 15638012041) (lf 3539291) (lf 15638012041) (lf 15638012041)) (lf 12765696388745191374874)) (node (node (lf 1269787) (lf 132507057873101) (lf 1269787) (lf 1269787)) (node (lf 1450033) (lf 139104597278908) (lf 1450033) (lf 1450033)) (node (lf 13960298638) (lf 3473779) (lf 13960298638) (lf 13960298638)) (lf 139103053766861)) (node (node (lf 1318945) (lf 132506990739632) (lf 1318945) (lf 1318945)) (node (lf 16443220149) (lf 3326211) (lf 16443220149) (lf 16443220149)) (node (lf 123709085524113) (lf 1277980) (lf 123709085524113) (lf 123709085524113)) (lf 12987084341976047943712))) (node (node (node (lf 1368207) (lf 127008761233574) (lf 1368207) (lf 1368207)) (node (lf 3288670247) (lf 1117027414004367540) (lf 3288670247) (lf 3288670247)) (node (lf 14228750536) (lf 3162419) (lf 14228750536) (lf 14228750536)) (lf 8120967257)) (node (node (lf 99516339658901) (lf 1925227) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686315) (lf 8255332459) (lf 11879686315) (lf 11879686315)) (node (lf 15772262603) (lf 3490145) (lf 15772262603) (lf 15772262603)) (lf 120960977617050)) (node (node (lf 745499) (lf 139104396091565) (lf 745499) (lf 745499)) (node (lf 97318323159184) (lf 1056887) (lf 97318323159184) (lf 97318323159184)) (node (lf 15101206733) (lf 3187075) (lf 15101206733) (lf 15101206733)) (lf 123709890928797)) (node (node (lf 2214797329) (lf 111830139851395719213367378) (lf 2214797329) (lf 2214797329)) (node (lf 16711622837) (lf 3547567) (lf 16711622837) (lf 16711622837)) (node (lf 14631469267) (lf 1884262) (lf 14631469267) (lf 14631469267)) (lf 123709823844512))) (node (node (node (lf 10268844169) (lf 66527500754985) (lf 10268844169) (lf 10268844169)) (node (lf 15637881001) (lf 974963) (lf 15637881001) (lf 15637881001)) (node (lf 1892551) (lf 3350935) (lf 1892551) (lf 1892551)) (lf 136903762026649)) (node (node (lf 188435) (lf 130307900334283) (lf 188435) (lf 188435)) (node (lf 15906250925) (lf 1007723) (lf 15906250925) (lf 15906250925)) (node (lf 7315497035) (lf 3457383) (lf 7315497035) (lf 7315497035)) (lf 53332555817037)) (node (node (lf 121506572181645) (lf 925807) (lf 121506572181645) (lf 121506572181645)) (node (lf 1378164161628233746) (lf 1720445434587955310) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 16174948553) (lf 3383707) (lf 16174948553) (lf 16174948553)) (lf 139103053717661)) (node (node (lf 123705863938201) (lf 133605831098546) (lf 123705863938201) (lf 123705863938201)) (node (lf 136901614280857) (lf 3440927) (lf 136901614280857) (lf 136901614280857)) (node (lf 14832804051) (lf 2031736) (lf 14832804051) (lf 14832804051)) (lf 63229100089443))) (node (node (node (lf 112161729937549) (lf 136904835915945) (lf 112161729937549) (lf 112161729937549)) (node (lf 876587) (lf 136905641238745) (lf 876587) (lf 876587)) (node (lf 15638012103) (lf 3424599) (lf 15638012103) (lf 15638012103)) (lf 136903761928345)) (node (node (lf 7969714099905612644488) (lf 129758144315562) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8707709976289488486540) (lf 139104664395965) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832771277) (lf 3375473) (lf 14832771277) (lf 14832771277)) (lf 139103322218715)) (node (node (lf 157232310468630) (lf 111225898279995991730552880) (lf 157232310468630) (lf 157232310468630)) (node (lf 7852171315) (lf 8658034801) (lf 7852171315) (lf 7852171315)) (node (lf 16174948497) (lf 3506559) (lf 16174948497) (lf 16174948497)) (lf 1843297)) (node (node (lf 160532187676712) (lf 66528306159669) (lf 160532187676712) (lf 160532187676712)) (node (lf 1548349) (lf 3178789) (lf 1548349) (lf 1548349)) (lf 16443482325) (lf 16242229475)))) (node (node (node (node (lf 1171593) (lf 127558852821190) (lf 1171593) (lf 1171593)) (node (lf 6912548903) (lf 139104933028053) (lf 6912548903) (lf 6912548903)) (node (lf 1679561) (lf 3408175) (lf 1679561) (lf 1679561)) (lf 1540295949652901910)) (node (node (lf 97317584773263) (lf 1080992019110232232) (lf 97317584773263) (lf 97317584773263)) (node (lf 7315234859) (lf 136904768684216) (lf 7315234859) (lf 7315234859)) (node (lf 8560262142083443769480) (lf 3375457) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 12765696388745191309338)) (node (node (lf 237595) (lf 139104127639757) (lf 237595) (lf 237595)) (node (lf 7583703057) (lf 139104060407996) (lf 7583703057) (lf 7583703057)) (node (lf 13960265870) (lf 3375481) (lf 13960265870) (lf 13960265870)) (lf 121510733389981)) (node (node (lf 2214830105) (lf 132506990543024) (lf 2214830105) (lf 2214830105)) (node (lf 1515699) (lf 3350935) (lf 1515699) (lf 1515699)) (node (lf 1728595) (lf 119857237147676) (lf 1728595) (lf 1728595)) (lf 123709622460577))) (node (node (node (lf 1630351) (lf 1908841) (lf 1630351) (lf 1630351)) (node (lf 12416524455) (lf 1135041812513849524) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 3391803) (lf 1630279) (lf 1630279)) (lf 6510288921)) (node (node (lf 117108525703317) (lf 109412288176133265261609002) (lf 117108525703317) (lf 117108525703317)) (node (lf 12684992683) (lf 8255332443) (lf 12684992683) (lf 12684992683)) (node (lf 15772377291) (lf 3514795) (lf 15772377291) (lf 15772377291)) (lf 120960977551514)) (node (node (lf 1278107) (lf 132507057627309) (lf 1278107) (lf 1278107)) (node (lf 131953275011216) (lf 1056879) (lf 131953275011216) (lf 131953275011216)) (node (lf 16174948557) (lf 3219847) (lf 16174948557) (lf 16174948557)) (lf 139103322218701)) (node (node (lf 6509830169) (lf 134156727894226) (lf 6509830169) (lf 6509830169)) (node (lf 12416524441) (lf 3383707) (lf 12416524441) (lf 12416524441)) (node (lf 16242082003) (lf 1917034) (lf 16242082003) (lf 16242082003)) (lf 123709823778976))) (node (node (node (lf 11342651529) (lf 136905372803303) (lf 11342651529) (lf 11342651529)) (node (lf 1400875) (lf 974951) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 3178821) (lf 5973352521) (lf 5973352521)) (lf 136904298930377)) (node (node (lf 1253527) (lf 129207851638955) (lf 1253527) (lf 1253527)) (node (lf 12684992653) (lf 1007707) (lf 12684992653) (lf 12684992653)) (node (lf 14027432139) (lf 3391851) (lf 14027432139) (lf 14027432139)) (lf 53332555816989)) (node (node (lf 121508719730837) (lf 7449960551) (lf 121508719730837) (lf 121508719730837)) (node (lf 16308936883) (lf 8658067577) (lf 16308936883) (lf 16308936883)) (node (lf 14027399313) (lf 3408255) (lf 14027399313) (lf 14027399313)) (lf 139103053652125)) (node (node (lf 123705863938193) (lf 2007157) (lf 123705863938193) (lf 123705863938193)) (node (lf 1414197357230571546) (lf 3473695) (lf 1414197357230571546) (lf 1414197357230571546)) (node (lf 16443416787) (lf 2064508) (lf 16443416787) (lf 16443416787)) (lf 194621209395299))) (node (node (node (lf 112161730035853) (lf 136905372803273) (lf 112161730035853) (lf 112161730035853)) (node (lf 1409195) (lf 136905641238713) (lf 1409195) (lf 1409195)) (node (lf 14564335817) (lf 3539287) (lf 14564335817) (lf 14564335817)) (lf 1008925627771322520)) (node (node (lf 7969822190145161576596) (lf 129207784521898) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1360147563826987022) (lf 139104127525053) (lf 1360147563826987022) (lf 1360147563826987022)) (node (lf 15906513101) (lf 3457393) (lf 15906513101) (lf 15906513101)) (lf 123709890977949)) (node (node (lf 157232310468622) (lf 132507057856721) (lf 157232310468622) (lf 157232310468622)) (node (lf 12685090997) (lf 8658034785) (lf 12685090997) (lf 12685090997)) (node (lf 132506252353741) (lf 3539327) (lf 132506252353741) (lf 132506252353741)) (lf 12986944727638820388896)) (node (node (lf 1417385) (lf 139104933028083) (lf 1417385) (lf 1417385)) (node (lf 8389107765) (lf 3195173) (lf 8389107765) (lf 8389107765)) (lf 14832803989) (lf 16242262243)))) (node (node (node (node (lf 1630345) (lf 127558852821158) (lf 1630345) (lf 1630345)) (node (lf 161635054714919) (lf 139104933028021) (lf 161635054714919) (lf 161635054714919)) (node (lf 1745097) (lf 3457327) (lf 1745097) (lf 1745097)) (lf 1540295949250248726)) (node (node (lf 7674638247921714299016) (lf 1117020816129196200) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4094042157) (lf 1121530463204868280) (lf 4094042157) (lf 4094042157)) (node (lf 1663051) (lf 3440993) (lf 1663051) (lf 1663051)) (lf 12765696388194831515674)) (node (node (lf 6107144219) (lf 139104127639725) (lf 6107144219) (lf 6107144219)) (node (lf 132503030833297) (lf 1139544861982818492) (lf 132503030833297) (lf 132503030833297)) (node (lf 13557612686) (lf 3424633) (lf 13557612686) (lf 13557612686)) (lf 139103053766813)) (node (node (lf 2214830097) (lf 132506722107568) (lf 2214830097) (lf 2214830097)) (node (lf 101167016493206) (lf 3482023) (lf 101167016493206) (lf 101167016493206)) (node (lf 7718264915) (lf 1785946) (lf 7718264915) (lf 7718264915)) (lf 123709823844560))) (node (node (node (lf 1630359) (lf 66528037642343) (lf 1630359) (lf 1630359)) (node (lf 12416589993) (lf 8121147495) (lf 12416589993) (lf 12416589993)) (node (lf 15503794375) (lf 3473723) (lf 15503794375) (lf 15503794375)) (lf 136904298930389)) (node (node (lf 116560313417877) (lf 109412288176133265261412394) (lf 116560313417877) (lf 116560313417877)) (node (lf 15906218155) (lf 1007731) (lf 15906218155) (lf 15906218155)) (node (lf 128657491853515) (lf 3342691) (lf 128657491853515) (lf 128657491853515)) (lf 120410617757850)) (node (node (lf 1786011) (lf 1080994218401956012) (lf 1786011) (lf 1786011)) (node (lf 131953274978448) (lf 1007735) (lf 131953274978448) (lf 131953274978448)) (node (lf 14027432081) (lf 3416479) (lf 14027432081) (lf 14027432081)) (lf 123709890863261)) (node (node (lf 6509830161) (lf 134156727894194) (lf 6509830161) (lf 6509830161)) (node (lf 16711622825) (lf 3359007) (lf 16711622825) (lf 16711622825)) (node (lf 5973385299) (lf 1966192) (lf 5973385299) (lf 5973385299)) (lf 123709555343520))) (node (node (node (lf 5033287691) (lf 132506789404841) (lf 5033287691) (lf 5033287691)) (node (lf 368683) (lf 113643749955258445950943320) (lf 368683) (lf 368683)) (node (lf 14027399367) (lf 3342661) (lf 14027399367) (lf 14027399367)) (lf 123709622395033)) (node (node (lf 1253401) (lf 129758144512202) (lf 1253401) (lf 1253401)) (node (lf 15906349229) (lf 2072701) (lf 15906349229) (lf 15906349229)) (node (lf 14832738507) (lf 3457387) (lf 14832738507) (lf 14832738507)) (lf 123709890978005)) (node (node (lf 8117288054694580748428) (lf 909419) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 3825639475) (lf 8658067569) (lf 3825639475) (lf 3825639475)) (node (lf 16175079633) (lf 3441023) (lf 16175079633) (lf 16175079633)) (lf 8265136760400524181660)) (node (node (lf 123705863905425) (lf 68727597867123) (lf 123705863905425) (lf 123705863905425)) (node (lf 1414197357230506010) (lf 3490079) (lf 1414197357230506010) (lf 1414197357230506010)) (node (lf 14832836821) (lf 128657491050586) (lf 14832836821) (lf 14832836821)) (lf 133606435250403))) (node (node (node (lf 1171471) (lf 136905372803241) (lf 1171471) (lf 1171471)) (node (lf 15704883371) (lf 136905574121688) (lf 15704883371) (lf 15704883371)) (node (lf 15638077641) (lf 3391835) (lf 15638077641) (lf 15638077641)) (lf 1117012018828214424)) (node (node (lf 7969822186296669536392) (lf 1941613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1360147563826954254) (lf 139104597410012) (lf 1360147563826954254) (lf 1360147563826954254)) (node (lf 15906480269) (lf 3482023) (lf 15906480269) (lf 15906480269)) (lf 139103053766869)) (node (node (lf 157232310435854) (lf 132507057856689) (lf 157232310435854) (lf 157232310435854)) (node (lf 16443187381) (lf 8657969249) (lf 16443187381) (lf 16443187381)) (node (lf 123709085556881) (lf 1179664) (lf 123709085556881) (lf 123709085556881)) (lf 12987084341976316444704)) (node (node (lf 1482921) (lf 136905641320661) (lf 1482921) (lf 1482921)) (node (lf 139100905971869) (lf 3326245) (lf 139100905971869) (lf 139100905971869)) (lf 5973270551) (lf 1892455)))) (node (node (node (node (lf 1237135) (lf 127558852591782) (lf 1237135) (lf 1237135)) (node (lf 1892519) (lf 1135043461982863540) (lf 1892519) (lf 1892519)) (node (lf 1745101) (lf 3522863) (lf 1745101) (lf 1745101)) (lf 1777753)) (node (node (lf 5570224147) (lf 1117024664621220008) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 1024123) (lf 7315365933) (lf 7315365933)) (node (lf 14698520779) (lf 3473761) (lf 14698520779) (lf 14698520779)) (lf 120960977617098)) (node (node (lf 6107144219) (lf 139104396091597) (lf 6107144219) (lf 6107144219)) (node (lf 132503030800529) (lf 1056891) (lf 132503030800529) (lf 132503030800529)) (node (lf 1712209) (lf 3449251) (lf 1712209) (lf 1712209)) (lf 139103322218709)) (node (node (lf 6509830173) (lf 1990771) (lf 6509830173) (lf 6509830173)) (node (lf 12416622745) (lf 3514795) (lf 12416622745) (lf 12416622745)) (node (lf 133605361361107) (lf 1835104) (lf 133605361361107) (lf 133605361361107)) (lf 1013430876934635680))) (node (node (node (lf 891803995751956616) (lf 66527500755017) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 15637815465) (lf 991351) (lf 15637815465) (lf 15637815465)) (node (lf 1646791) (lf 3522875) (lf 1646791) (lf 1646791)) (lf 123709622493337)) (node (node (lf 204823) (lf 109412288176132714901618730) (lf 204823) (lf 204823)) (node (lf 12685025453) (lf 8255266907) (lf 12685025453) (lf 12685025453)) (node (lf 5436448843) (lf 3424615) (lf 5436448843) (lf 5436448843)) (lf 1810525)) (node (node (lf 103914654638235) (lf 1135037413930401964) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466419) (lf 974959) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 3359103) (lf 15101206729) (lf 15101206729)) (lf 139103322218653)) (node (node (lf 88521223381137) (lf 134156727763122) (lf 88521223381137) (lf 88521223381137)) (node (lf 16711622809) (lf 3408159) (lf 16711622809) (lf 16711622809)) (node (lf 14564368595) (lf 1982578) (lf 14564368595) (lf 14564368595)) (lf 1859683))) (node (node (node (lf 112160656195725) (lf 136904835915977) (lf 112160656195725) (lf 112160656195725)) (node (lf 352267) (lf 113643749955258445950943288) (lf 352267) (lf 352267)) (node (lf 14564270279) (lf 3408215) (lf 14564270279) (lf 14564270279)) (lf 136904298930329)) (node (node (lf 6789122479188201341064) (lf 129758144512170) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15906218125) (lf 139104664527069) (lf 15906218125) (lf 15906218125)) (node (lf 15906480331) (lf 3506539) (lf 15906480331) (lf 15906480331)) (lf 123709890977997)) (node (node (lf 8117414157133615939732) (lf 909415) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4094074931) (lf 8658067553) (lf 4094074931) (lf 4094074931)) (node (lf 15101206673) (lf 3473791) (lf 15101206673) (lf 15101206673)) (lf 9298154428528259072156)) (node (node (lf 88521156264080) (lf 66528306159701) (lf 88521156264080) (lf 88521156264080)) (node (lf 1414197356559417370) (lf 3522847) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 16443449557) (lf 138553901154406) (lf 16443449557) (lf 16443449557)) (lf 15705358563))) (node (node (node (lf 139279) (lf 136904835670185) (lf 139279) (lf 139279)) (node (lf 15704883371) (lf 136905574121656) (lf 15704883371) (lf 15704883371)) (node (lf 15638143177) (lf 3490139) (lf 15638143177) (lf 15638143177)) (lf 12765696388745191374922)) (node (node (lf 7969822190145161560200) (lf 139104396091627) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1360147563424301070) (lf 139104597409980) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 13960298694) (lf 3424627) (lf 13960298694) (lf 13960298694)) (lf 121510733455517)) (node (node (lf 157231907782670) (lf 132506990739664) (lf 157231907782670) (lf 157231907782670)) (node (lf 12685058197) (lf 3162371) (lf 12685058197) (lf 12685058197)) (node (lf 132506252353737) (lf 1245208) (lf 132506252353737) (lf 132506252353737)) (lf 12987084341976316379168)) (node (node (lf 1482925) (lf 136905641320629) (lf 1482925) (lf 1482925)) (node (lf 139100905906333) (lf 3211559) (lf 139100905906333) (lf 139100905906333)) (lf 1540295949653000262) (lf 108203214782563847118798918)))))
set_option maxRecDepth 65536 in
private def p1427390 : Prog := (q (q (q (q (q (q (q (q (w 0x422061c0c306b9 0x4540a043798236 0xd44176437b828a 0xc061a8830085db) (w 0xc961a283470649 0xb42176c2ed0645 0xd3a175c2eb069e 0xc8e168832306a2)) (q (w 0xb94198434583c2 0xdf609581a68663 0x4ce0a1813306f1 0xd3e1a783510671) (w 0x5360a681530211 0xb420a9c2e905ed 0xba41ad435186b2 0xbca17bc2f705a2))) (q (q (w 0x16a179c305067a 0x4cc0a243598092 0xdfe04c80ba8267 0x34417c83490611) (w 0xbcc02d40d180f2 0x2ac05682be85e7 0xd9c0dc83728613 0x8fc12f438186ca)) (q (w 0xe160aa81ec8707 0xda1c3c21b0539 0xcac19440eb81d6 0xe2e0af81ec8713) (w 0xc52185c34d0615 0xb8e17e810105c6 0x71c17ec14f0211 0xc560f481ed0396)))) (q (q (q (w 0xb4217ec1b705f9 0x5240f5435586aa 0x6540c781090396 0x71c084438d862a) (w 0x49c0d5438f8396 0xb9418243918382 0xe4e0a48108860b 0xbc418cc3470631)) (q (w 0xc1a0c1c183072b 0x704084430785d2 0xbd617382f48383 0xb9e173832903bd) (w 0xdba194c27b0541 0xd3418e43978522 0xdc218bc3170733 0x9ec14e42d385a6))) (q (q (w 0xe7616c83708737 0xe7e1b382db06e1 0x37c0bd80530059 0xac4159837480a7) (w 0xdd60b2836e81bf 0x9921d0c2f700b9 0xcea1d1c11b023e 0x2d411c42e585ca)) (q (w 0x4440a140ab8156 0xcfe1a3833e8677 0xb7a1d2c1470285 0x417c82df8692) (w 0xd3418142f980f2 0xe9e0a881088693 0x512174c2e9061d 0x8fc11b430f8256))))) (q (q (q (q (w 0x7060de81c08753 0xcf419a43ab834e 0xaf2186c30d066b 0x3d219ec2c301c2) (w 0xcca186c22d061a 0x59c0d343ad869a 0xcce1a48332875f 0xbf21a4c1790585)) (q (w 0x5540f242fd836a 0xcbe1a3832e8763 0x4221a3c14f0725 0x5d40844393836e) (w 0x98c04782248767 0x64c084408f84be 0xa8c06e828a844b 0x6d41c943b5853a))) (q (q (w 0x33403d80ca836b 0xa84048822280f7 0x55409f40cb853a 0x416f8312819b) (w 0x57c08441018202 0xb8e171807885bf 0xdca189c1770579 0x5e413542d785ae)) (q (w 0xede0b381a90727 0xa821dcc12b027d 0x1621ddc29d0122 0xd3417743bd805e) (w 0x77619181dc85df 0xaf2191c39906a5 0x12402c434d816a 0xbbe177831c877f)))) (q (q (q (w 0xc7602481a3077e 0x6560ca818f0211 0xb7a112c18d0449 0xbb40f042df82b6) (w 0xf0e02180588783 0xef4017818b0305 0x6041ca805c8307 0xe561e0805880bb)) (q (w 0xa721a9c35305a1 0xba41ad43c584b6 0x4fa1e3c2d101ee 0x2c09f43c9828e) (w 0xf360aa83cb8282 0xb421e7c049078d 0x84c14e434f869e 0xf4e13d82bc87a3))) (q (q (w 0xf2a1eac04901ed 0x4241a383d78252 0xf6e02481a287b3 0xc7a14ac3250529) (w 0xc8c0d0431f8656 0x5d40f6432385a2 0x84c12f432583d6 0xc76159831c8657)) (q (w 0x1e2000c2e10001 0xd6c168407985f6 0xb461ab82d085c3 0x203cc34b00f1) (w 0x1ac0c140018622 0x83c10882e28307 0x84609383ca841f 0xe4a047c247011d)))))) (q (q (q (q (q (w 0x5cc13842e382e2 0x4b409f42fb84da 0x994058824e8623 0x2d4126424f84be) (w 0x1cc0f5424d8582 0x9aa1a5c1cd02ba 0x1141de435782d2 0x85405780c886b7)) (q (w 0x91c12f82630586 0xd4417a8058842b 0xe4e09683ca80b3 0xa0c126c24d0579) (w 0x7440e9810887bb 0x74e0ba831283a3 0xc4e08c811504bd 0xe0a136c28104d9))) (q (q (w 0x7aa140c11b023e 0x6fc084438385be 0xb9c1a841bf8386 0xb9e10b82028387) (w 0x6460cc81910211 0xde20ccc1790769 0x97a1bcc1750272 0x5ac0d342418482)) (q (w 0xa14074829e876b 0xd5419f826887bf 0xa2e070828a867f 0xf8612280ff0585) (w 0x9ba120c2df0481 0xe2419b43e381c6 0x4e609c8108866f 0xf4a1c4c249057d)))) (q (q (q (w 0x7041f2c109048e 0x49c1da43e782ce 0x2b6056809a87d3 0x4221f5c0ef0541) (w 0x1401e43dd87ba 0x4140ea400d801a 0xfbe08581fe87db 0x68a1d9c1350765)) (q (w 0x4fa1f8c351063e 0x4dc12f43f38232 0xe9e0a583a687eb 0x8fc14081d30211) (w 0x93e1fa824e87ef 0x81a1d2c10b0749 0x8da103c0870222 0xa540f043f58136))) (q (q (w 0x43608682e6852b 0x50a09dc13b0211 0x5940c042e7821e 0xfee026805687f3) (w 0x1721fec20d04b1 0x176148802f02ca 0x6160cf83170309 0x40c08b82810621)) (q (w 0xffe14282a08503 0x7b40f58193071d 0x100e0dc83b08803 0xf6a202c0470341) (w 0x72408443db8566 0x10260f28407839a 0x9ae0bb816f04d5 0x9060c682410449))))) (q (q (q (q (w 0x5fe0d2831702fd 0x6218bc0af04c5 0x6602a80570166 0x6a202bc29107f1) (w 0x66414e43f98382 0x102e0a8813e8333 0x6b40d581710271 0x8ec05682348273)) (q (w 0x8d6199822c815b 0x5140a081150271 0x8ee04182f8822b 0x5aa145c2b90515) (w 0x86c12f42b982e2 0xd9c036835c85f3 0xcce077837080db 0x822007c111001d))) (q (q (w 0xd24144440d83ea 0x5a617d81688513 0x992143c289050d 0x83c1bb428985be) (w 0xafa107c27504f2 0x584084427984f6 0x94412c415d82ba 0xdde10982608693)) (q (w 0x8aa202c2b30809 0xb5c1b3422b8132 0xd6c17681da85af 0x6120edc18b0366) (w 0x11c1f8418582ca 0xbb608e8226808f 0xe2a1f8c15504c9 0xdea207c103032a)))) (q (q (q (w 0xfa208c103025a 0x9541bf40298052 0xa2e0bc828a807f 0xd6a1bfc15105f1) (w 0x46c140435b80c6 0x8ae158822a8503 0x6120edc06303b5 0xb6c14a41858556)) (q (w 0x83e13b820e852b 0x8aa023c2b3008d 0x4ac08a422b84aa 0xb6e08b83b884ef) (w 0x6a070c0e1053d 0xa1c1c4401b827a 0x5c05c413d8492 0x88c08e83f2802f))) (q (q (w 0x78e0f183ca850f 0xa8214bc20d052d 0x2021c4c28302ea 0x104e07483f381da) (w 0xd8a1a6c34d0581 0xd8e02d83590086 0xac404c8235007d 0x9ec14f423584aa)) (q (w 0x26412a830c882b 0xac407a430d8562 0x5e0508016882f 0x28616b8285073d) (w 0xcea20cc0c306d9 0x84c14f441b8042 0x5a60b48270883b 0xfa2108c1490421))))))) (q (q (q (q (q (q (w 0xa220dbc107036e 0x63c0ae42718436 0xb020aec1e903d6 0xadc14e428984f6) (w 0x107e10b82a287d3 0x7ac0f681cd0449 0x108611f8262839b 0x37606e80db057d)) (q (w 0x1054144811f03a1 0x34c13644238652 0xeb411740d383ea 0xa4c0f8826d86a6) (w 0x57603a815c884b 0xdda014c0e70051 0xa82057c0b5015e 0x31c132428b8516))) (q (q (w 0xa82063c159043a 0xd22078c28501e2 0xacc02c4285869e 0x4bc0d143498092) (w 0x6c41a981c30732 0x84043800e825f 0xe2007c0110066 0x2641e741a382ea)) (q (w 0xd820d8c2af019e 0x2641ea406780ce 0x6ce0d98360869f 0x66a035c06b06bd) (w 0x1054194826b043e 0xf3e11f83f486ef 0x836146820d0509 0x342142c2f30175)))) (q (q (q (w 0x2dc00d40d181ae 0x2de14881848037 0x9c203fc07f0279 0xabc1a7413d820a) (w 0x94e1298424830b 0x94a0d8c2550361 0xbc1e142538552 0x7a40c7838284e3)) (q (w 0x1e417f8084831f 0x2fc05280d70112 0x26401f8185082e 0x216159836480f3) (w 0x422044c1b306c9 0x4941e4408f811e 0x41c0a5808e81af 0x6161d3813e811f))) (q (q (w 0x892047c08f0259 0x4e41dc41b3824e 0x4440fc428d8256 0xaa6095830f015a) (w 0xefc17780490341 0xd84031835e8343 0xd6417783da855f 0xb5616a836c85e7)) (q (w 0x5860b0807503d9 0xd9a17fc39d06d9 0x40c1f6406780ce 0xb7616e836c861f) (w 0xdca169c2d306e5 0xf640fb42d585aa 0x92c209434f8326 0x8941a7832b083a))))) (q (q (q (q (w 0x6cc1e5424b85be 0x6ce125835702aa 0xf9416f824f0795 0x9040d982990326) (w 0x6ce1d881b30532 0x90613d838707c9 0xa8c13f808d0101 0xbe410d80b1053a)) (q (w 0x3bc1af424b827a 0x6341d8424f805e 0xa820d9c36f0366 0x75c13e817107c6) (w 0x6cc20383cb026a 0x75e1b7824b06de 0x64c125c3b30795 0x75e0aa81b303ae))) (q (q (w 0xbe404680b10101 0x48a058c15f027a 0x2c2091c00b0006 0x86c14e82a304fe) (w 0xdbc0eb81b50326 0xa2c0f240b18366 0x57e1248316827b 0xa7a0d9c099078d)) (q (w 0x434045810902ee 0xfda045c219040a 0x43611f832b0296 0xd7a0ebc11b05b5) (w 0x9d41b9420580d2 0xaac0b283228433 0x9fe17781a484eb 0x1841ae801f00b9)))) (q (q (q (w 0xd6c1b081cd0696 0xbc02b831b02a6 0x65c1af81870162 0xb54169822502b6) (w 0x6dc1b2405785ae 0x2c4133822500ae 0x15e16b82d305aa 0x99c02b81990761)) (q (w 0xb5c16982d50162 0x42c01780b680bb 0x8c03a814306be 0x6bc0aa83850162) (w 0x17410d81b506ca 0xb5416b83b105a6 0x93c006415b80ae 0x5ec204838500ee))) (q (q (w 0x42c05b81350212 0x4940d781b506ca 0x55402e821b0796 0x15c16b80b10762) (w 0xd8a05bc2d505a6 0x2dc0a18199803a 0x10241c2806102b6 0x4940cf832102a6)) (q (w 0x5940d781550796 0x6d41b282c70162 0xec4169805d0436 0x56e02b82d505ae) (w 0x10241c280610331 0x17410d81b502aa 0xb5416b83b105a6 0x14012419980ae)))))) (q (q (q (q (q (w 0x6c0cc8143016e 0xc840a9815b04c6 0xd940928165033e 0x86c20481b50796) (w 0x5541d881af00ba 0xb4c16a80b1058e 0x9202bc05705ae 0x284040401b8036)) (q (w 0xdfc10d8249053a 0xb741b3402580ae 0x2c60af80c880bb 0x50c092801d05e5) (w 0xe3c0d78313019a 0xd941c2806102aa 0xe7c17f83b10372 0x43c18840b780ae))) (q (q (w 0x72c0dc80b7047e 0x55402b83b1071e 0x27205bc2ff073e 0xd1c02e409d8152) (w 0x2a40e383dc8153 0x15c02e814f0292 0x15c14183088193 0x2dc06483a7013e)) (q (w 0x98c1238392813f 0xad40b283808193 0xe4a087c2dd00ae 0x32402e81e50396) (w 0x27602b809d013e 0xa8404fc0db0101 0xf414d830882b7 0x3c4016821f0102)))) (q (q (q (w 0x1dc09180070006 0xe05b80570286 0xa8c016c0ef00ed 0x2dc1c780030232) (w 0x7940e381cf03da 0x56a001c05d00ae 0xc24160803d8776 0xc0548283038e)) (q (w 0xe02b80b700ba 0x8fc184803d057d 0xf5c084403d80ae 0xdfc01e8283074e) (w 0xc05b8057047e 0x76c1b04003813a 0xe24077835f06ce 0xa0c1b282bd03a2))) (q (q (w 0x52c084814700ae 0xf140aa80b702a2 0x5440a581090506 0x99201ec057016e) (w 0x322046c21d011a 0x57c04f409d8842 0xa6c15f40c980ae 0x202077c09d04ba)) (q (w 0x3bc12f824907be 0xf404680570192 0x97415140ef816e 0xcf40af808081e3) (w 0x4d4091c0570586 0x7e410e83a9025a 0x3c4195825f0796 0xf404e80ef0652))))) (q (q (q (q (w 0xf600180b700ae 0xa8409e82b7002d 0xca40f281cf0396 0x2dc01e805d00f6) (w 0x107c0fc401780ae 0x5c1228237071e 0xf402e81e50006 0xe02b80b70652)) (q (w 0x2041c7821f0545 0x79402b80b70006 0x2dc1ff803d00ba 0xb405b400380ae) (w 0x15c0e7800303da 0xe01e805d03ca 0x3a404083e107b9 0x2dc14183bb0542))) (q (q (w 0x5240548057038e 0xf402e8003029e 0x5c0168314802f 0x17405482830542) (w 0xc05b8057007a 0xa841a6809e8007 0xa0c0de82c10776 0x86c1f4401780ae)) (q (w 0xa8a016c1c106fe 0x42410d8025011a 0xb412083b5024e 0x5c02b8403074e) (w 0x6e41a381e4804b 0x15c00b802500ba 0x172001c0b70006 0x8d200bc2ff0326)))) (q (q (q (w 0xe8c1b5801d0182 0xee411e81050266 0x47c12f8125022e 0x9600180170236) (w 0xf61cf808d0191 0x5c0c280250501 0xc02b8105022e 0x8f4092830c804b)) (q (w 0x10416080f903a6 0x15c0e0816f07f2 0x424001836b02ee 0x2360958025024e) (w 0x7ac144804f00ed 0x6340d58347076a 0xbfc02e81970372 0x13e04680570006))) (q (q (w 0xeac0b783e702d5 0x23402b80250006 0xf341cf4077809e 0x2340278077013f) (w 0x1de1f1841c809f 0x20412480af0589 0x1dc0fd808b01d2 0x52c1fb8379083a)) (q (w 0xe9c0b7817700ae 0x9240e940778006 0x202045c00300ae 0xa7c10e825b067a) (w 0xde4045841300ae 0xc1e583a702ee 0x2a41e5408b813e 0xbfc001805d031a)))))))) (q (q (q (q (q (q (q (w 0x264117408b8116 0xb2c1638341066a 0x9cc15e408d83e2 0x5940f8808d04d2) (w 0x89409b83d306de 0x15c16482c700ba 0xecc0278365024a 0x23601280030116)) (q (w 0xa6410e80b10589 0x52c123809d04be 0x4b4027800300ae 0xecc1b4804f011a) (w 0x8a401280030116 0x23404782fe811b 0x13c01280570452 0x63402e408d8116))) (q (q (w 0x4a41fb810905fe 0x22c012800300ae 0x23c046836a811f 0xcac123812c811b) (w 0xe7c02e8077021a 0x22c027800300ae 0x23c0964077811a 0x27e045804f020e)) (q (w 0xecc17f821500ad 0xbfc0ce8155032a 0x23404580250006 0x5fa054c09f00ee) (w 0x422057c1650092 0x2ba058c0570396 0xdbc14c82030216 0xd941e982bd03f6)))) (q (q (q (w 0x2c40478225026e 0x23403b809f0152 0x94027808b024a 0xb241638003030e) (w 0xe441b2400380ae 0x9602b8041008a 0x12a022c0230265 0x4b41fc800300e6)) (q (w 0x41c1fb81eb03c6 0x15c0f2816f020a 0x1141d1404f85fe 0xbfc027819d022e) (w 0xc0f5807503ca 0xd941e98374808b 0x15c0f18211026e 0xef417883190302))) (q (q (w 0x1cc1b0802500c2 0xbc0c9818d0212 0xb24001807506be 0x7940f58045030e) (w 0x6a4020830c804b 0x47c1ef4045847a 0x4b2027c16f0336 0xf2c092804f008a)) (q (w 0xdac07c82470322 0x20405082c1047e 0x31c02b81230492 0x941cf800300ba) (w 0x6c0028142808b 0x114152825d0042 0x284160803d01fa 0x31c09182490102))))) (q (q (q (q (w 0xc012839f00ba 0x55c02e400580ae 0x15a00dc00302b2 0x9602e839f005a) (w 0x204050825d0539 0x6c012809d018a 0x17400180c700ae 0xf3c096402d873e)) (q (w 0xf2c194813503f2 0x2841e8802d01ba 0x9404e80c50102 0x31c00d800500ae) (w 0x961cf800300ba 0x42408b80210265 0x940ba8057048e 0x174001801b000a))) (q (q (w 0xb41bf824a805b 0x141cf805d004a 0x8c0a140258036 0x1042016c2630626) (w 0xc4408c83f10046 0xa041c5802d047e 0x72c0dc8003071e 0x15c00d8005004a)) (q (w 0xeec10b82868047 0x4941b7827b0736 0xbc0d0831d021e 0x10040b0806106be) (w 0xbfc0848365002e 0x6e40e381cb0046 0xb1c00281af004a 0xe00d800300ae)))) (q (q (q (w 0x1605380a301e9 0xd6200bc04100b5 0xd1200dc04904fe 0x101c0c740238316) (w 0xcc0754025881e 0x36c07040138026 0xf602083b6805b 0x402012c0710049)) (q (w 0xf6c013816d002a 0x16c18f812f080a 0x10c02c835105ea 0x560e181dd0226) (w 0xdba013c06b06cd 0xc1a84045855a 0x15e17b8358809f 0x1661a382e707b1))) (q (q (w 0xd7202ec2b106d5 0x9a032c36100ca 0x18c1384035806a 0x6e159801a80c7) (w 0x832038c29104e9 0x6c203ac25105b2 0x12403c40778006 0xdec09d814080f3)) (q (w 0x15e15980568117 0x23614480b507a5 0xa12047c3c100b5 0x6b2049c2390126) (w 0xeba04ec1ab0572 0xee4095834705fa 0x28612a81b2813f 0x28e08e81190771)))))) (q (q (q (q (q (w 0x1f401680d30445 0x29e0e0808480fb 0xca41dd80e90101 0x37c1878245044a) (w 0x29c081804504f6 0x114051839a8153 0x17405480a703ae 0x104a051c04504f2)) (q (w 0x71421180df048a 0x28e02282790146 0x2a615d80dd07e5 0x3fc0ea81d700b9) (w 0x41408181930152 0x172051c0a3014e 0x29c08c811d0772 0x21402280a30736))) (q (q (w 0x2a608f83288147 0x11405380a3082a 0x29e15383728147 0x69c04240a38146) (w 0x47c118810902de 0x894076841506ee 0x90c13d83bb0322 0x11405383d300ba)) (q (w 0x2a403e40af8146 0x2bc04080db005a 0xf4c144805d047e 0x11405180a7011a) (w 0xda41fe8370805b 0x17a03ec00306da 0xc17081530092 0xfc420c405f84ae)))) (q (q (q (w 0x804060820b0042 0x95c149801d017a 0xa5c199408d86d2 0x33c06c80d501ca) (w 0x9407d836d01e6 0x841c6806506e6 0x18400480070006 0xcb40f9808d0476)) (q (w 0x99c04b80950002 0xba418382eb0686 0xc41aa832f05c2 0x15c024802f06be) (w 0xa4c00e822900be 0x2c206836904ae 0x61b380030012 0x3dc04180a501a1))) (q (q (w 0x95c07a80bf0176 0x236010806c8107 0x15c041800103b2 0xba402f80310092) (w 0x95c04282e1060e 0xd940018267003a 0x2c20683690526 0x95c1b440018012)) (q (w 0xb94016807c8063 0x70c0ef8419064e 0x6ac14681af0816 0xa4c1dc81470256) (w 0xda4001809f06ce 0x13c016837080bf 0x16c04782f50312 0x51c149805f0082))))) (q (q (q (q (w 0x27c01083b906ce 0xc41b48003003a 0x4004800b081a 0x2404f808c8013) (w 0x1062000c00b0002 0x2e2004c15702aa 0x14418882310466 0x79c10480530376)) (q (w 0xcc0438039027e 0x740148080803b 0xbb408181210232 0x24403d8221044e) (w 0x19408e81cc803b 0x101c0f4402980da 0x184014819700c2 0x812014c06d00ca))) (q (q (w 0xfaa012c35d004a 0x35c12c402d84fa 0xc041d68339045e 0x7c04c803f0606) (w 0xb3c001835d0186 0x10341b5820b059a 0x444043820903de 0xda4103821306da)) (q (w 0xc614783710526 0x8bc0c5833703c1 0x49404c8367004e 0x106c0a2814702ae) (w 0x21c10481ef0006 0x3c1af80210222 0x10341b58031004f 0xa4c1b480870222)))) (q (q (q (w 0xc616782cd072e 0x8e00180350045 0x5a201ac1bf06f9 0xdac0fb836500ee) (w 0xf2c0848129024e 0x840a682e70676 0x28401e83648073 0x7dc17d80cf00ee)) (q (w 0xdac02e8255004e 0xd4025403d8006 0xd6082827702ce 0x13e0ab80730649) (w 0xfec07380b30101 0xac01b801300aa 0x134019801100de 0x60c1d283948027))) (q (q (w 0xd7c035818b005e 0x68c00940378006 0xcc008806f0056 0x840278367006e) (w 0xd7a008c3650092 0x4940318145001a 0x95c1a8804705ea 0x7d4137836901c6)) (q (w 0x5ec0ba817102f2 0x3600181af05c6 0x19c12b80890029 0x3c0ae836906ce) (w 0x4e1b083650006 0x55c12b833b06d1 0xabc01783670692 0x4c00ac35f006e))))))) (q (q (q (q (q (w 0x1240088361001a 0xf401a8365010a 0x3601080030072 0x10c01080030029) (w 0x95c038401586c2 0x3c0098369035e 0x10c0018365002a 0x94c1b4400f86c2)) (q (w 0x49412a80270132 0x3c13b809d06d6 0xdbc01080030096 0xdc2007c00d008a) (w 0x934002833f041e 0x5cc0b781ff0196 0x42c0ac804102c6 0x5140a0809d034e))) (q (q (w 0x94c11581250262 0xcc419a830b03e2 0x264168835306d2 0x6fc1b58255004e) (w 0x41408380110552 0x1141b780210006 0x94a002c00f001a 0x494094836b0132)) (q (w 0xcec1e5810906d2 0xdbc002814d05ce 0xc40018021001a 0x51410583ee800b) (w 0x106411e812504c2 0xfc11582530182 0x95c001809903e2 0x59402481a4801b)))) (q (q (q (w 0x2b4007c365024a 0x7c006836b0552 0x7f40fc836f06ba 0xcc41828351063e) (w 0xc02282d1066a 0x4ac007400d84ae 0x5f41d0400f815a 0xd9c03681ff068a)) (q (w 0x98c066820b028e 0x106411e812504c2 0xfc11582530182 0x3c1b5809903e2) (w 0xcc419a800d0016 0xd44168831f060a 0xc1b7804503f2 0x95c0fe835d003e))) (q (q (w 0xd7c01683708017 0xd14011826b0312 0x51c1d3836700da 0x3600183cb079a) (w 0x4b40368017076d 0x98c1d3814b02aa 0x34092822d047a 0xcd401f80c10832)) (q (w 0xd4416882f5060a 0xdac02e81f70132 0x361ae801f0006 0x1640e4802b0031) (w 0x1a4036806506be 0xd94026805700c2 0x7c00181290256 0x95c006800106ba))))) (q (q (q (q (w 0x32a007c00b03fa 0xdc41af819704fa 0x21402b807500d2 0x2401a836d06ca) (w 0x7c0018059079a 0x51c000825703fa 0x10420c80928023 0xd408a83a70116)) (q (w 0x44036805706ca 0x400783cb06f6 0x7f412b800b001a 0x61ae801f0006) (w 0x16c1b280410139 0xea005c00300ae 0xac0ca8029003a 0xd7c0a483cd068e))) (q (q (w 0x184034806d00ca 0xc1a882f50016 0x862005c35d003e 0x26c14a80ab00fe) (w 0x1b41b882390312 0x554109825b06ce 0x1c005825106da 0x82c1e58145028e)) (q (w 0x7d4022836f040e 0xda408880870412 0x1e01880050002 0x941a9825106d9) (w 0x69403680650732 0xd940b280490036 0x11400381250256 0x7c00181f506de)))) (q (q (w 0x444043820906ba 0xc4002800106d2 0x4e40368016800f 0xf2c1b2811d0012) (w 0xc2c092803f00f2 0xd4c13682f5060a 0x95404c835105a2 0x7bc003836b00ba)) (w 0x21c08882070412 0xc00f800106d2 0x2835d0062 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1427390 : (runProg 5 (evenMask 217) (s1427390,get4 s1427390 0) p1427390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  intro h32 h69 h73 h91 h95 h103 h107
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u23 := (R (R (R Z4019 u32 32) u87 87) u96 96)
  have u29 := (R (R (R Z4050 u32 32) u93 93) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u67 := (R (R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81) u97 97)
  have u3 := (R u67 Z88 67)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s1427390 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),Z2616,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2998,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3536,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R (R u43 Z2193 43) u47 47)⟩,⟨⟨(R u103 (R u67 Z333 67) 103),(R Z2695 u114 114),(R u103 (R u67 Z333 67) 103),(R u103 (R u67 Z333 67) 103)⟩,⟨(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),(R (R Z3120 u123 123) u128 128),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93),(R (R (R (R Z1075 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R u98 Z1841 98),Z3741,(R u98 Z1841 98),(R u98 Z1841 98)⟩,(R Z2299 u47 47)⟩,⟨⟨Z618,Z2782,Z618,Z618⟩,⟨Z1182,(R (R Z3226 u125 125) u128 128),Z1182,Z1182⟩,⟨(R (R (R u103 Z2008 103) u111 111) u119 119),Z3839,(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R (R u103 Z2008 103) u111 111) u119 119)⟩,Z2363⟩,⟨⟨Z777,(R (R Z2907 u119 119) u128 128),Z777,Z777⟩,⟨(R u82 Z1332 82),Z3327,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z2055,(R (R Z3946 u32 32) u96 96),Z2055,Z2055⟩,(R Z2460 u47 47)⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R (R Z2646 u119 119) u123 123),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u18 Z971 18),(R Z3015 u114 114),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3553,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u43 Z2229 43)⟩,⟨⟨Z497,Z2700,Z497,Z497⟩,⟨(R u82 Z1103 82),(R u63 Z3135 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u103 Z1881 103),Z3762,(R u103 Z1881 103),(R u103 Z1881 103)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u29 (R u15 Z634 15) 29),Z2794,(R u29 (R u15 Z634 15) 29),(R u29 (R u15 Z634 15) 29)⟩,⟨(R (R Z1229 u87 87) u96 96),(R u63 Z3233 63),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u103 Z2039 103),Z3866,(R u103 Z2039 103),(R u103 Z2039 103)⟩,Z2368⟩,⟨⟨(R u15 Z782 15),Z2933,(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u91 Z1424 91),Z3339,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R Z2112 u73 73) u97 97) u107 107),(R (R Z4073 u32 32) u96 96),(R (R (R Z2112 u73 73) u97 97) u107 107),(R (R (R Z2112 u73 73) u97 97) u107 107)⟩,(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u67 Z172 67),Z2656,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨(R u82 Z1011 82),(R u63 (R u43 Z3030 43) 63),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u103 (R u67 Z1791 67) 103),Z3613,(R u103 (R u67 Z1791 67) 103),(R u103 (R u67 Z1791 67) 103)⟩,Z2265⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z2732,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨(R u82 Z1115 82),(R u63 (R u29 Z3139 29) 63),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 Z1911 34),Z3789,(R u34 Z1911 34),(R u34 Z1911 34)⟩,Z2331⟩,⟨⟨Z715,(R u63 (R u23 Z2815 23) 63),Z715,Z715⟩,⟨(R (R Z1259 u17 17) u27 27),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z1259 u17 17) u27 27),(R (R Z1259 u17 17) u27 27)⟩,⟨(R u103 Z2043 103),Z3881,(R u103 Z2043 103),(R u103 Z2043 103)⟩,Z2374⟩,⟨⟨Z816,(R (R Z2964 u123 123) u125 125),Z816,Z816⟩,⟨Z1436,Z3463,Z1436,Z1436⟩,⟨(R u98 Z2148 98),(R (R Z4077 u32 32) u96 96),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2499⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z2682,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u29 (R u23 Z1038 23) 29),Z3111,(R u29 (R u23 Z1038 23) 29),(R u29 (R u23 Z1038 23) 29)⟩,⟨(R u98 Z1828 98),Z3719,(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2269⟩,⟨⟨Z613,(R (R Z2750 u119 119) u125 125),Z613,Z613⟩,⟨Z1126,Z3222,Z1126,Z1126⟩,⟨(R u98 Z1942 98),Z3826,(R u98 Z1942 98),(R u98 Z1942 98)⟩,Z2358⟩,⟨⟨(R (R (R u15 Z747 15) u31 31) u47 47),Z2884,(R (R (R u15 Z747 15) u31 31) u47 47),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨(R u18 Z1297 18),(R u63 Z3269 63),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u103 Z2047 103),Z3885,(R u103 Z2047 103),(R u103 Z2047 103)⟩,Z2435⟩,⟨⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2969,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1500,Z3488,Z1500,Z1500⟩,(R u98 Z2160 98),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R (R Z2641 u119 119) u123 123),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨(R u23 Z924 23),Z3003,(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u98 Z1735 98),Z3538,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R (R u43 Z2195 43) u47 47)⟩,⟨⟨Z387,(R Z2696 u114 114),Z387,Z387⟩,⟨(R u18 Z1083 18),(R (R Z3122 u123 123) u128 128),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1850,Z3758,Z1850,Z1850⟩,(R Z2300 u47 47)⟩,⟨⟨(R u29 (R u15 Z621 15) 29),Z2787,(R u29 (R u15 Z621 15) 29),(R u29 (R u15 Z621 15) 29)⟩,⟨(R u23 Z1192 23),(R (R Z3227 u125 125) u128 128),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨(R (R (R u103 Z2009 103) u111 111) u119 119),Z3858,(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R (R u103 Z2009 103) u111 111) u119 119)⟩,Z2364⟩,⟨⟨(R u15 Z778 15),(R (R Z2909 u119 119) u128 128),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u95 (R u91 Z1368 91) 95),Z3328,(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨Z2064,Z3951,Z2064,Z2064⟩,Z2479⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z2647,(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u82 Z998 82),(R Z3016 u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1746,Z3591,Z1746,Z1746⟩,(R u43 Z2230 43)⟩,⟨⟨Z498,Z2722,Z498,Z498⟩,⟨(R u82 Z1107 82),(R u63 Z3136 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u103 Z1892 103),Z3763,(R u103 Z1892 103),(R u103 Z1892 103)⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),Z2795,(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z665 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R (R Z1232 u87 87) u96 96),(R u63 Z3234 63),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u103 Z2040 103),Z3868,(R u103 Z2040 103),(R u103 Z2040 103)⟩,Z2369⟩,⟨⟨(R u15 Z784 15),(R (R Z2959 u123 123) u125 125),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨(R u91 Z1428 91),Z3341,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R Z2114 u73 73) u97 97) u107 107),(R (R Z4074 u32 32) u96 96),(R (R (R Z2114 u73 73) u97 97) u107 107),(R (R (R Z2114 u73 73) u97 97) u107 107)⟩,(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u67 Z175 67),Z2678,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1023,(R u63 (R u43 Z3035 43) 63),Z1023,Z1023⟩,⟨(R u34 Z1810 34),Z3632,(R u34 Z1810 34),(R u34 Z1810 34)⟩,Z2266⟩,⟨⟨(R u91 (R u67 Z546 67) 91),Z2745,(R u91 (R u67 Z546 67) 91),(R u91 (R u67 Z546 67) 91)⟩,⟨(R u82 Z1119 82),(R u63 (R u29 Z3140 29) 63),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u98 Z1932 98),Z3803,(R u98 Z1932 98),(R u98 Z1932 98)⟩,Z2333⟩,⟨⟨Z716,(R u63 Z2817 63),Z716,Z716⟩,⟨(R u91 Z1265 91),(R u63 Z3265 63),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R u103 Z2044 103),Z3882,(R u103 Z2044 103),(R u103 Z2044 103)⟩,Z2375⟩,⟨⟨Z818,Z2965,Z818,Z818⟩,⟨(R (R u29 Z1470 29) u31 31),Z3464,(R (R u29 Z1470 29) u31 31),(R (R u29 Z1470 29) u31 31)⟩,⟨(R u98 Z2151 98),(R (R Z4078 u32 32) u96 96),(R u98 Z2151 98),(R u98 Z2151 98)⟩,(R (R (R Z2513 u17 17) u33 33) u50 50)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z2690,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93),Z3112,(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93),(R (R (R (R Z1070 u69 69) u81 81) u87 87) u93 93)⟩,⟨(R u98 Z1836 98),Z3724,(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R Z2271 u107 107)⟩,⟨⟨Z614,(R (R Z2752 u119 119) u125 125),Z614,Z614⟩,⟨(R (R u23 Z1153 23) u31 31),Z3223,(R (R u23 Z1153 23) u31 31),(R (R u23 Z1153 23) u31 31)⟩,⟨(R u98 Z1943 98),Z3829,(R u98 Z1943 98),(R u98 Z1943 98)⟩,Z2359⟩,⟨⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z2897,(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨(R u82 Z1325 82),(R u63 Z3270 63),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨Z2051,Z3886,Z2051,Z2051⟩,(R Z2457 u47 47)⟩,⟨⟨(R u82 Z906 82),Z2992,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u29 Z1507 29),Z3489,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u98 Z2161 98),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R (R Z2642 u119 119) u123 123),(R u67 (R u65 Z118 65) 67),(R u67 (R u65 Z118 65) 67)⟩,⟨(R (R (R Z941 u3 3) u17 17) u27 27),Z3004,(R (R (R Z941 u3 3) u17 17) u27 27),(R (R (R Z941 u3 3) u17 17) u27 27)⟩,⟨(R u98 Z1736 98),Z3540,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R (R u43 Z2196 43) u47 47)⟩,⟨⟨Z402,(R Z2697 u114 114),Z402,Z402⟩,⟨(R u18 Z1087 18),(R Z3123 u128 128),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1852,Z3760,Z1852,Z1852⟩,(R Z2302 u47 47)⟩,⟨⟨(R u15 Z622 15),Z2788,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1224,(R Z3229 u128 128),Z1224,Z1224⟩,⟨(R (R (R u103 Z2010 103) u111 111) u119 119),Z3860,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R (R u103 Z2010 103) u111 111) u119 119)⟩,Z2365⟩,⟨⟨(R u15 Z779 15),(R (R Z2910 u119 119) u128 128),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨(R (R u91 Z1391 91) u123 123),Z3335,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u43 Z2076 43),(R (R Z4069 u32 32) u96 96),(R u43 Z2076 43),(R u43 Z2076 43)⟩,(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z2652,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u82 Z1007 82),(R u63 Z3023 63),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u103 Z1778 103),Z3594,(R u103 Z1778 103),(R u103 Z1778 103)⟩,Z2261⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z2724,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u82 Z1109 82),(R u63 (R u29 Z3137 29) 63),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1903 u69 69) u97 97),Z3774,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93),(R Z2802 u114 114),(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93),(R (R (R (R Z670 u69 69) u73 73) u79 79) u93 93)⟩,⟨(R (R Z1233 u87 87) u96 96),(R u63 Z3237 63),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u103 Z2041 103),Z3875,(R u103 Z2041 103),(R u103 Z2041 103)⟩,Z2370⟩,⟨⟨(R u15 Z786 15),(R (R Z2960 u123 123) u125 125),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u91 Z1429 91),Z3460,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u34 Z2119 34),(R (R Z4075 u32 32) u96 96),(R u34 Z2119 34),(R u34 Z2119 34)⟩,(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z2680,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 (R u23 Z1025 23) 29),Z3092,(R u29 (R u23 Z1025 23) 29),(R u29 (R u23 Z1025 23) 29)⟩,⟨(R u98 Z1826 98),Z3641,(R u98 Z1826 98),(R u98 Z1826 98)⟩,Z2267⟩,⟨⟨Z565,(R (R Z2747 u119 119) u125 125),Z565,Z565⟩,⟨(R u82 Z1120 82),Z3177,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1936 98),Z3806,(R u98 Z1936 98),(R u98 Z1936 98)⟩,Z2356⟩,⟨⟨Z719,(R u63 (R u23 Z2821 23) 63),Z719,Z719⟩,⟨(R u18 Z1290 18),(R u63 Z3266 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u103 Z2045 103),Z3883,(R u103 Z2045 103),(R u103 Z2045 103)⟩,Z2377⟩,⟨⟨Z821,Z2966,Z821,Z821⟩,⟨(R (R u29 Z1471 29) u31 31),Z3465,(R (R u29 Z1471 29) u31 31),(R (R u29 Z1471 29) u31 31)⟩,⟨(R u98 Z2154 98),Z4128,(R u98 Z2154 98),(R u98 Z2154 98)⟩,Z2525⟩⟩,⟨⟨⟨Z300,Z2691,Z300,Z300⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R Z3118 u123 123) u128 128),(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R u98 Z1837 98),Z3735,(R u98 Z1837 98),(R u98 Z1837 98)⟩,(R Z2273 u107 107)⟩,⟨⟨Z615,Z2753,Z615,Z615⟩,⟨(R (R u23 Z1154 23) u31 31),(R (R Z3224 u125 125) u128 128),(R (R u23 Z1154 23) u31 31),(R (R u23 Z1154 23) u31 31)⟩,⟨(R u98 Z1950 98),Z3830,(R u98 Z1950 98),(R u98 Z1950 98)⟩,Z2361⟩,⟨⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2898,(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R u82 Z1329 82),(R u63 Z3272 63),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2052,(R (R Z3903 u32 32) u96 96),Z2052,Z2052⟩,(R Z2458 u47 47)⟩,⟨⟨(R u82 Z907 82),Z2994,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1545,Z3496,Z1545,Z1545⟩,(R u43 Z2179 43),Z2594⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R (R Z2645 u119 119) u123 123),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u91 (R u67 Z963 67) 91),(R Z3013 u114 114),(R u91 (R u67 Z963 67) 91),(R u91 (R u67 Z963 67) 91)⟩,⟨(R u98 Z1739 98),Z3543,(R u98 Z1739 98),(R u98 Z1739 98)⟩,Z2223⟩,⟨⟨(R u1 Z421 1),(R Z2699 u114 114),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u18 Z1094 18),(R u63 (R u29 Z3128 29) 63),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u103 Z1880 103),Z3761,(R u103 Z1880 103),(R u103 Z1880 103)⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R u29 Z628 29),Z2793,(R u29 Z628 29),(R u29 Z628 29)⟩,⟨Z1227,(R u63 Z3232 63),Z1227,Z1227⟩,⟨Z2011,Z3861,Z2011,Z2011⟩,Z2367⟩,⟨⟨(R u15 Z781 15),Z2912,(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R u91 Z1423 91),Z3337,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2096,(R (R Z4070 u32 32) u96 96),Z2096,Z2096⟩,(R Z2483 u111 111)⟩⟩,⟨⟨⟨(R u67 Z139 67),Z2655,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨(R u82 Z1009 82),(R u63 (R u43 Z3024 43) 63),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u103 (R u67 Z1779 67) 103),Z3596,(R u103 (R u67 Z1779 67) 103),(R u103 (R u67 Z1779 67) 103)⟩,Z2262⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z2726,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u82 Z1113 82),(R u63 Z3138 63),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u34 Z1906 34),Z3787,(R u34 Z1906 34),(R u34 Z1906 34)⟩,Z2329⟩,⟨⟨Z700,(R Z2804 u114 114),Z700,Z700⟩,⟨Z1235,(R u63 Z3241 63),Z1235,Z1235⟩,⟨(R u103 Z2042 103),Z3880,(R u103 Z2042 103),(R u103 Z2042 103)⟩,Z2371⟩,⟨⟨Z814,(R (R Z2961 u123 123) u125 125),Z814,Z814⟩,⟨(R u91 Z1430 91),Z3462,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u98 Z2145 98),(R (R Z4076 u32 32) u96 96),(R u98 Z2145 98),(R u98 Z2145 98)⟩,Z2488⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z2681,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u29 (R u23 Z1037 23) 29),Z3093,(R u29 (R u23 Z1037 23) 29),(R u29 (R u23 Z1037 23) 29)⟩,⟨(R u98 Z1827 98),Z3718,(R u98 Z1827 98),(R u98 Z1827 98)⟩,Z2268⟩,⟨⟨Z612,(R (R Z2748 u119 119) u125 125),Z612,Z612⟩,⟨(R u82 Z1121 82),Z3220,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u98 Z1937 98),Z3808,(R u98 Z1937 98),(R u98 Z1937 98)⟩,Z2357⟩,⟨⟨Z720,(R u63 (R u23 Z2824 23) 63),Z720,Z720⟩,⟨(R u18 Z1293 18),(R u63 Z3267 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u103 Z2046 103),Z3884,(R u103 Z2046 103),(R u103 Z2046 103)⟩,Z2380⟩,⟨⟨(R (R Z824 u79 79) u96 96),Z2968,(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨(R (R u29 Z1473 29) u31 31),Z3467,(R (R u29 Z1473 29) u31 31),(R (R u29 Z1473 29) u31 31)⟩,⟨(R u98 Z2157 98),Z4157,(R u98 Z2157 98),(R u98 Z2157 98)⟩,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩⟩,⟨⟨⟨(R u23 (R u15 Z308 15) 23),Z2693,(R u23 (R u15 Z308 15) 23),(R u23 (R u15 Z308 15) 23)⟩,⟨(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R Z3119 u123 123) u128 128),(R (R (R Z1074 u69 69) u81 81) u93 93),(R (R (R Z1074 u69 69) u81 81) u93 93)⟩,⟨(R u98 Z1839 98),Z3739,(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R Z2297 u47 47)⟩,⟨⟨Z617,Z2781,Z617,Z617⟩,⟨(R (R u23 Z1155 23) u31 31),(R (R Z3225 u125 125) u128 128),(R (R u23 Z1155 23) u31 31),(R (R u23 Z1155 23) u31 31)⟩,⟨(R (R (R u103 Z2005 103) u111 111) u119 119),Z3837,(R (R (R u103 Z2005 103) u111 111) u119 119),(R (R (R u103 Z2005 103) u111 111) u119 119)⟩,Z2362⟩,⟨⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R (R Z2906 u119 119) u128 128),(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1331 82),Z3317,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z2054,(R (R Z3925 u32 32) u96 96),Z2054,Z2054⟩,(R Z2459 u47 47)⟩,⟨⟨(R u82 Z910 82),Z2995,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1546,Z3500,Z1546,Z1546⟩,(R (R u43 Z2191 43) u47 47),Z2615⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1427390 ok1427390)
