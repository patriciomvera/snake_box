import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2570496 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1597468) (lf 155655) (lf 155655)) (lf 4362477613) (lf 1728595) (lf 141303956283577)) (node (node (lf 2080497671) (lf 12214640694) (lf 2080497671) (lf 2080497671)) (lf 11437260579666835947558) (lf 977398781112287384) (lf 3350935)) (node (node (lf 88520954929301) (lf 1015886) (lf 88520954929301) (lf 88520954929301)) (lf 9224227824150619963546) (lf 9076870068535266394278) (lf 3178821)) (node (lf 100616656707719) (lf 1859779) (lf 1657395039200706664) (lf 3424627))) (node (node (node (lf 2617434119) (lf 548894) (lf 2617434119) (lf 2617434119)) (lf 132503030800529) (lf 14564368595) (lf 68727329366077)) (node (node (lf 7674638247921714299016) (lf 126456320278586) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524279136309) (lf 1810636) (lf 3359007)) (node (node (lf 50031738724379) (lf 16107044954) (lf 50031738724379) (lf 50031738724379)) (lf 106115557187765) (lf 132506789404841) (lf 3424599)) (node (lf 11342766217) (lf 56630151012359) (lf 64329148424243) (lf 3506557))) (node (node (node (lf 110512261177481) (lf 12482723875) (lf 110512261177481) (lf 110512261177481)) (lf 133602945179827) (lf 122610110881943) (lf 2056431)) (node (node (lf 12013756563) (lf 131954281152576) (lf 12013756563) (lf 12013756563)) (lf 136901614297269) (lf 1585337444088922204) (lf 3244331)) (node (node (lf 86441664369572064459407374) (lf 16108003440) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12953575607) (lf 130307900334283) (lf 3514795)) (node (lf 90068884532266470469812234) (lf 15638012103) (lf 68727329415221) (lf 9664413712))) (node (node (node (lf 11476885643) (lf 15704342563) (lf 11476885643) (lf 11476885643)) (lf 7852236853) (lf 66526426882073) (lf 8658034785)) (node (node (lf 30238650327047) (lf 16107044931) (lf 30238650327047) (lf 30238650327047)) (lf 9150449853405299277976) (lf 1908965) (lf 3473719)) (node (node (lf 1482915) (lf 136355683172466) (lf 1482915) (lf 1482915)) (lf 141300197728417) (lf 68727060930637) (lf 3391851)) (node (lf 12685025453) (lf 7315497035) (lf 16577880247) (lf 117657945423896)))) (node (node (node (node (lf 1335431) (lf 786460) (lf 1335431) (lf 1335431)) (lf 7583703081) (lf 63228026216531) (lf 141303956185305)) (node (node (lf 9664848006) (lf 131953610063926) (lf 9664848006) (lf 9664848006)) (lf 105015777091763) (lf 12765570287955625000986) (lf 3547567)) (node (node (lf 119309428072601) (lf 15369683030) (lf 119309428072601) (lf 119309428072601)) (lf 35738222026797) (lf 1908841) (lf 3211591)) (node (lf 819747502366670982) (lf 1745091) (lf 1657395039200673840) (lf 3309941))) (node (node (node (lf 13355786375) (lf 737310) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 16443416725) (lf 14020102025498824769596)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (lf 66524279136297) (lf 6510338127) (lf 3490079)) (node (node (lf 50029859659787) (lf 827488) (lf 50029859659787) (lf 50029859659787)) (lf 1564735) (lf 136905372803241) (lf 3211609)) (node (lf 15637815465) (lf 127008023060679) (lf 1666395090623021106) (lf 3408255))) (node (node (node (lf 1006739467) (lf 1597603) (lf 1006739467) (lf 1006739467)) (lf 133603213631667) (lf 118211661586583) (lf 2023647)) (node (node (lf 10182981059645284720658) (lf 639043) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 101717107875993) (lf 106993846205060452603936802) (lf 3408175)) (node (node (lf 12886220944) (lf 1876092) (lf 12886220944) (lf 12886220944)) (lf 96718788228421268288241712) (lf 138004481728715) (lf 3342691)) (node (lf 129205167022219) (lf 14027399305) (lf 136905641320661) (lf 131951059927056))) (node (node (node (lf 15944059559947) (lf 16241680498) (lf 15944059559947) (lf 15944059559947)) (lf 16443154611) (lf 66526963769417) (lf 8657838145)) (node (node (lf 84023517546404981246148614) (lf 1015875) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 11584834534455804051482) (lf 57731273482311) (lf 3359035)) (node (lf 1482925) (lf 9445602264933595545776) (lf 132507057873069) (lf 3539307)) (node (lf 15906218125) (lf 15906513101) (lf 2039929) (lf 15369175064)))) (node (node (node (node (lf 1597579) (lf 16241279004) (lf 1597579) (lf 1597579)) (lf 62126769446957) (lf 102158438002440724053245970) (lf 9445854497302812229816)) (node (node (lf 1225005488064806920) (lf 105565599039546) (lf 1225005488064806920) (lf 1225005488064806920)) (lf 100617327796375) (lf 53332555816989) (lf 3326221)) (node (node (lf 7969822190145161576584) (lf 133055269191766) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570860085) (lf 66527500754985) (lf 3440975)) (node (lf 3288670247) (lf 1745101) (lf 132507057660081) (lf 3424633))) (node (node (node (lf 13355901063) (lf 15435874334) (lf 13355901063) (lf 13355901063)) (lf 32439284424723) (lf 12617996333166656897094) (lf 778303)) (node (node (lf 5570256915) (lf 12885540928) (lf 5570256915) (lf 5570256915)) (lf 66524279119897) (lf 6376087583) (lf 3227941)) (node (node (lf 51131384569883) (lf 16107044960) (lf 51131384569883) (lf 51131384569883)) (lf 4362592287) (lf 9150666052578913616040) (lf 3490139)) (node (lf 8560118009301034123400) (lf 963880284776317062) (lf 134706483585203) (lf 3539327))) (node (node (node (lf 5033385995) (lf 14362632278) (lf 5033385995) (lf 5033385995)) (lf 8929043885775664726162) (lf 9076770979996205891734) (lf 1827007)) (node (node (lf 47830433718291) (lf 737347) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184565) (lf 8634112179769926238370) (lf 3522863)) (node (node (lf 811043) (lf 136354877866086) (lf 811043) (lf 811043)) (lf 106115691421873) (lf 8781713157805590528170) (lf 3457383)) (node (lf 4094009387) (lf 8560262142083443769480) (lf 1103514964915290292) (lf 10200793112))) (node (node (node (lf 112711552835723) (lf 102266795671606) (lf 112711552835723) (lf 112711552835723)) (lf 16443220149) (lf 103971162662587912732344344) (lf 3162371)) (node (node (lf 118207768879239) (lf 786510) (lf 118207768879239) (lf 118207768879239)) (lf 138001394393267) (lf 1612345848116068390) (lf 3522875)) (node (lf 1368103) (lf 9445602263833815416992) (lf 1067481769849749676) (lf 3408241)) (node (lf 4228259879) (lf 1504253957890457614) (lf 13872528070710125199448) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 1335326) (lf 1105927) (lf 1105927)) (lf 132504104607917) (lf 963886882651390098) (lf 16846315707)) (node (node (lf 114909770817673) (lf 12482986042) (lf 114909770817673) (lf 114909770817673)) (lf 9076653869361651826838) (lf 68725987057693) (lf 3277079)) (node (node (lf 32437673631771) (lf 827482) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311917) (lf 108807456308923179341512744) (lf 3162451)) (node (lf 7046832169) (lf 56630151028807) (lf 9445818464106941382832) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 16643981342) (lf 84122371432583) (lf 84122371432583)) (lf 92484965266054652776169490) (lf 122610110882003) (lf 2105583)) (node (node (lf 14161191059) (lf 12885729344) (lf 14161191059) (lf 14161191059)) (lf 66524279021593) (lf 1827030) (lf 3162407)) (node (node (lf 17044242358287) (lf 15436914790) (lf 17044242358287) (lf 17044242358287)) (lf 516151) (lf 1630362445917470794) (lf 3408225)) (node (lf 58827831877675) (lf 4899528713) (lf 9224480056519836713138) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 1335392) (lf 13624254603) (lf 13624254603)) (lf 4094074931) (lf 66526426882133) (lf 8658067569)) (node (node (lf 47830433718279) (lf 1876163) (lf 47830433718279) (lf 47830433718279)) (lf 136902151184537) (lf 860261) (lf 3309875)) (node (node (lf 1859747) (lf 136355146301546) (lf 1859747) (lf 1859747)) (lf 106115557171361) (lf 1941613) (lf 3211625)) (node (lf 11879686315) (lf 50033081278475) (lf 16712130775) (lf 102264782405656))) (node (node (node (lf 43432789811215) (lf 12214452278) (lf 43432789811215) (lf 43432789811215)) (lf 34638441930803) (lf 119311441666201) (lf 3260675)) (node (node (lf 819738705199775878) (lf 15704342606) (lf 819738705199775878) (lf 819738705199775878)) (lf 138001260109995) (lf 128108608413863) (lf 3473729)) (node (lf 3691307015) (lf 811075) (lf 16040943847) (lf 3506545)) (node (lf 1360121175547920398) (lf 132505178546321) (lf 136905775554793) (lf 1335324))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 639004) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7583703085) (lf 63227757764691) (lf 136905641238745)) (node (node (lf 43432789794823) (lf 15369420854) (lf 43432789794823) (lf 43432789794823)) (lf 11437260579666835947542) (lf 51133398212635) (lf 3449251)) (node (node (lf 101715631349911) (lf 14362034262) (lf 101715631349911) (lf 101715631349911)) (lf 9224227823600260169882) (lf 9076843046387410583718) (lf 3195205)) (node (lf 127005875314855) (lf 11953940565911115726914) (lf 13577380161132188991536) (lf 3473779))) (node (node (node (lf 4764917767) (lf 1597470) (lf 4764917767) (lf 4764917767)) (lf 132504104607889) (lf 16443416787) (lf 68726792364093)) (node (node (lf 7674638256168252850316) (lf 128655343566906) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737953558569) (lf 1826911) (lf 3408159)) (node (node (lf 32437673615379) (lf 16241279066) (lf 32437673615379) (lf 32437673615379)) (lf 106115557187757) (lf 136904835915977) (lf 3473751)) (node (lf 15637749927) (lf 98530627489893313900199942) (lf 1666395641519816786) (lf 3539325))) (node (node (node (lf 900812294115631238) (lf 12483584058) (lf 900812294115631238) (lf 900812294115631238)) (lf 133603213615283) (lf 119311441649815) (lf 2056415)) (node (node (lf 14161240211) (lf 133053792796736) (lf 14161240211) (lf 14161240211)) (lf 106115288719529) (lf 1585337444088922200) (lf 3309867)) (node (node (lf 106113677861009) (lf 16242221170) (lf 106113677861009) (lf 106113677861009)) (lf 12819325111) (lf 130307900334251) (lf 3539297)) (node (lf 102815948431499) (lf 13490512009) (lf 68727597867093) (lf 9664462864))) (node (node (node (lf 13624369291) (lf 15704809578) (lf 13624369291) (lf 13624369291)) (lf 12416622771) (lf 66526963769429) (lf 8658034753)) (node (node (lf 47830836371463) (lf 16107724912) (lf 47830836371463) (lf 47830836371463)) (lf 1531963) (lf 1941733) (lf 3506487)) (node (node (lf 1417385) (lf 16241361010) (lf 1417385) (lf 1417385)) (lf 141300197695665) (lf 68727060930605) (lf 3441003)) (node (lf 15906250925) (lf 14027432139) (lf 16577781975) (lf 10201284632)))) (node (node (node (node (lf 1597575) (lf 15435874332) (lf 1597575) (lf 1597575)) (lf 4362477585) (lf 63227757748243) (lf 136904835801273)) (node (node (lf 9597698182) (lf 133053121708086) (lf 9597698182) (lf 9597698182)) (lf 101717107957927) (lf 12765570287955624935450) (lf 3383707)) (node (node (lf 6789122479188201341064) (lf 126458199326806) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738222026781) (lf 66528037642343) (lf 3342663)) (node (lf 1035927981128999074) (lf 1679561) (lf 13577380161132188991536) (lf 3342709))) (node (node (node (lf 11208351879) (lf 786462) (lf 11208351879) (lf 11208351879)) (lf 32439284441139) (lf 1761367) (lf 14020102025498287898684)) (node (node (lf 3422740499) (lf 12483264570) (lf 3422740499) (lf 3422740499)) (lf 66524279136281) (lf 6510338079) (lf 3522847)) (node (node (lf 50031738740763) (lf 1876064) (lf 50031738740763) (lf 50031738740763)) (lf 4362592315) (lf 132506789159081) (lf 3359067)) (node (lf 12416524425) (lf 118210990497927) (lf 138005152948403) (lf 3441023))) (node (node (node (lf 2885804043) (lf 639011) (lf 2885804043) (lf 2885804043)) (lf 133602945163411) (lf 122609976533143) (lf 2023615)) (node (node (lf 116560313360530) (lf 1597518) (lf 116560313360530) (lf 116560313360530)) (lf 136901614297257) (lf 106994141352965631956762658) (lf 3440943)) (node (node (lf 319523) (lf 128658296356966) (lf 319523) (lf 319523)) (lf 11806492703664705601592) (lf 138004481728683) (lf 3359079)) (node (lf 837764100167843978) (lf 15638143177) (lf 136905641320629) (lf 133050571571216))) (node (node (node (lf 24740957921293) (lf 16644333688) (lf 24740957921293) (lf 24740957921293)) (lf 12685090997) (lf 53332287234073) (lf 17249018097)) (node (node (lf 100615582834835) (lf 1597564) (lf 100615582834835) (lf 100615582834835)) (lf 11584834534455803985946) (lf 57731273482279) (lf 3391803)) (node (lf 1876141) (lf 9445602264933595545760) (lf 130307900154029) (lf 3309933)) (node (lf 8707709976289488486540) (lf 15906480269) (lf 66528306077785) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 16643981340) (lf 1335443) (lf 1335443)) (lf 62126769446953) (lf 102158438020455122562727954) (lf 9445854497302006923448)) (node (node (lf 114909770817679) (lf 13087752250) (lf 114909770817679) (lf 114909770817679)) (lf 7010591510958326464662) (lf 68725718605853) (lf 3457297)) (node (node (lf 1269787) (lf 136353804124246) (lf 1269787) (lf 1269787)) (lf 68723570860077) (lf 57731273269289) (lf 3457359)) (node (lf 3825541159) (lf 1876173) (lf 9445818464107210014928) (lf 3449251))) (node (node (node (lf 13356032135) (lf 15704342558) (lf 13356032135) (lf 13356032135)) (lf 63225878470707) (lf 12617996333166656897046) (lf 210015311609918)) (node (node (lf 5570453523) (lf 117660629778496) (lf 5570453523) (lf 5570453523)) (lf 35737953443865) (lf 6376054863) (lf 3260709)) (node (node (lf 10478164998020038606868) (lf 16241279072) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 4228341815) (lf 1925227) (lf 3539291)) (node (lf 1400875) (lf 1035937878814244998) (lf 133605898215603) (lf 9663922192))) (node (node (node (lf 80396297311661228071944203) (lf 737315) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 8929061900174174208146) (lf 9076798002144061472918) (lf 9445859000902036996286)) (node (node (lf 17044108140551) (lf 1597530) (lf 17044108140551) (lf 17044108140551)) (lf 136901614280857) (lf 8929260084949279064226) (lf 3244337)) (node (node (lf 1368227) (lf 15436054630) (lf 1368227) (lf 1368227)) (lf 106115691389105) (lf 9224444023324234301610) (lf 3506535)) (node (lf 3020251149) (lf 1663051) (lf 1117027413064843444) (lf 10200834072))) (node (node (node (lf 112161729912970) (lf 105565330604086) (lf 112161729912970) (lf 112161729912970)) (lf 16443154581) (lf 136903762043093) (lf 3187075)) (node (node (lf 118209782161559) (lf 827470) (lf 118209782161559) (lf 118209782161559)) (lf 138001394393259) (lf 1612345298024710182) (lf 3350935)) (node (lf 3691323431) (lf 581699) (lf 1080994217999302828) (lf 3441009)) (node (lf 3288653839) (lf 1504253957890424846) (lf 13872528070710125199416) (lf 136349643374616)))) (node (node (node (node (lf 2617319431) (lf 12214255646) (lf 2617319431) (lf 2617319431)) (lf 132503030833297) (lf 1089987672217763986) (lf 16846250171)) (node (node (lf 114910844690577) (lf 12483035194) (lf 114910844690577) (lf 114910844690577)) (lf 9076653868811560468630) (lf 68725718556701) (lf 3244315)) (node (node (lf 50029859676187) (lf 1876058) (lf 50029859676187) (lf 50029859676187)) (lf 68723839311901) (lf 108807751488355205353373736) (lf 3293523)) (node (lf 7046897705) (lf 56630687899719) (lf 9445818463007429755056) (lf 3375485))) (node (node (node (lf 92918464454791) (lf 1015838) (lf 92918464454791) (lf 92918464454791)) (lf 92487031301390908245950482) (lf 119311441748167) (lf 2105567)) (node (node (lf 10403111059) (lf 15369502784) (lf 10403111059) (lf 10403111059)) (lf 94298575369917379513745432) (lf 12987084341976450695256) (lf 3211559)) (node (node (lf 10551960982613777399830) (lf 15704342629) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 4228309023) (lf 1630362445917470762) (lf 3440993)) (node (lf 3959775243) (lf 7047159881) (lf 9224480055968940048562) (lf 13087408144))) (node (node (node (lf 10403045515) (lf 1876131) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 66526963769431) (lf 8658067553)) (node (node (lf 47832447000599) (lf 15436636262) (lf 47832447000599) (lf 47832447000599)) (lf 136901614182553) (lf 893029) (lf 3326259)) (node (node (lf 434221) (lf 15704490090) (lf 434221) (lf 434221)) (lf 141300197728441) (lf 68727060930667) (lf 3309929)) (node (lf 12684992683) (lf 58829174300683) (lf 16712130743) (lf 105563317338136))) (node (node (node (lf 5301739535) (lf 117659958689846) (lf 5301739535) (lf 5301739535)) (lf 31339772796951) (lf 136903762043033) (lf 3285391)) (node (node (lf 963853893275631750) (lf 16107044942) (lf 963853893275631750) (lf 963853893275631750)) (lf 7010609527555859234970) (lf 131407143526567) (lf 3506497)) (node (lf 6912663591) (lf 1630403) (lf 131957436268774) (lf 3539313)) (node (lf 1360121175547887630) (lf 131955422757064) (lf 136905775554777) (lf 12214255644))))) (node (node (node (node (node (lf 1138823) (lf 14362001436) (lf 1138823) (lf 1138823)) (lf 4362477609) (lf 63228026200147) (lf 136905641238713)) (node (node (lf 5301854223) (lf 126456051843126) (lf 5301854223) (lf 5301854223)) (lf 11437260579666835849238) (lf 50033349713947) (lf 3482023)) (node (node (lf 119307817394327) (lf 14362083414) (lf 119307817394327) (lf 119307817394327)) (lf 1548349) (lf 9076870068535266164902) (lf 3293509)) (node (lf 127004935774343) (lf 1646787) (lf 1657386792527921200) (lf 3506547))) (node (node (node (lf 9597689991) (lf 639006) (lf 9597689991) (lf 9597689991)) (lf 1080969475564863656) (lf 16443449557) (lf 14020102025498824900700)) (node (node (lf 7674638256168252850312) (lf 131953878499386) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737953558553) (lf 6510338139) (lf 3440927)) (node (node (lf 50029859659795) (lf 16643981402) (lf 50029859659795) (lf 50029859659795)) (lf 103916332548268) (lf 136904835915945) (lf 3490135)) (node (lf 12416589993) (lf 98531217785703672605851654) (lf 1666395641519816754) (lf 3359103))) (node (node (node (lf 900812294652502150) (lf 12885426211) (lf 900812294652502150) (lf 900812294652502150)) (lf 133602810945683) (lf 122609976631495) (lf 2056383)) (node (node (lf 14161436819) (lf 136352327729216) (lf 14161436819) (lf 14161436819)) (lf 106115288719513) (lf 1859683) (lf 3326251)) (node (node (lf 10805772432) (lf 16644874360) (lf 10805772432) (lf 10805772432)) (lf 1581121) (lf 130307900137643) (lf 3162467)) (node (lf 129205167038635) (lf 14564335817) (lf 68727597867061) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 16107044899) (lf 13624500363) (lf 13624500363)) (lf 12685058227) (lf 53332287332377) (lf 8657969249)) (node (node (lf 47832447049751) (lf 16241942642) (lf 47832447049751) (lf 47832447049751)) (lf 32439015923739) (lf 2007269) (lf 3522871)) (node (node (lf 1482921) (lf 16644014200) (lf 1482921) (lf 1482921)) (lf 141300197695649) (lf 110016382146554406048989228) (lf 3457387)) (node (lf 12684992653) (lf 15906480331) (lf 16577781943) (lf 10201333784)))) (node (node (node (node (lf 1204363) (lf 15704342556) (lf 1204363) (lf 1204363)) (lf 7583834161) (lf 63228026183699) (lf 9445854497302812360920)) (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 101717107957911) (lf 12765570287405265141786) (lf 3293449)) (node (node (lf 7969822190145161576596) (lf 128657222615126) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311931) (lf 62129454243913) (lf 3359055)) (node (lf 1035920284480454790) (lf 1745097) (lf 132507057856721) (lf 3252619))) (node (node (node (lf 13355835527) (lf 827422) (lf 13355835527) (lf 13355835527)) (lf 63225610018867) (lf 48934106587159) (lf 14020088509751603462204)) (node (node (lf 5570224147) (lf 12885450816) (lf 5570224147) (lf 5570224147)) (lf 35737953542169) (lf 6376087639) (lf 3178789)) (node (node (lf 85232590957988797898440714) (lf 15435874400) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 4362592311) (lf 8855486620552901755048) (lf 3391835)) (node (lf 15637881001) (lf 127007083520135) (lf 134706483716307) (lf 3473791))) (node (node (node (lf 5033287691) (lf 1335374) (lf 5033287691) (lf 5033287691)) (lf 133603213598867) (lf 9076798002144061571270) (lf 1958111)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 136901614297241) (lf 106994141370980030466244642) (lf 3457327)) (node (node (lf 352291) (lf 131956831289446) (lf 352291) (lf 352291)) (lf 11806492703664705601584) (lf 9224444023324234498250) (lf 3408231)) (node (lf 1053936882281627786) (lf 14564270217) (lf 134706483601589) (lf 9664692240))) (node (node (node (lf 9887797121270329483274) (lf 1015843) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16443187381) (lf 66526963769369) (lf 17249018049)) (node (node (lf 118207768879251) (lf 14362001486) (lf 118207768879251) (lf 118207768879251)) (lf 11584834533905444192282) (lf 1612345848116297798) (lf 3440955)) (node (lf 1876149) (lf 9445602264933595480224) (lf 132507057627309) (lf 3285391)) (node (lf 3288686631) (lf 8707854109071898132620) (lf 66528306077753) (lf 128653061865496)))) (node (node (node (node (lf 1597587) (lf 1015836) (lf 1597587) (lf 1597587)) (lf 91882494649641645356941328) (lf 133605092925651) (lf 9445854496202495295672)) (node (node (lf 114909770817677) (lf 12482887738) (lf 114909770817677) (lf 114909770817677)) (lf 9076653869361651925158) (lf 68725987057749) (lf 3178773)) (node (node (lf 17044376608787) (lf 14362312790) (lf 17044376608787) (lf 17044376608787)) (lf 68723570860061) (lf 66528037642313) (lf 3490127)) (node (lf 2751782921) (lf 1026937276964864194) (lf 9445818464107210014896) (lf 3539321))) (node (node (node (lf 7305658333200028598407) (lf 16107044894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225610002451) (lf 12617996333166656798742) (lf 2105595)) (node (node (lf 10403094675) (lf 12885639232) (lf 10403094675) (lf 10403094675)) (lf 66524816023593) (lf 6376054815) (lf 3309861)) (node (node (lf 10478164998020038606860) (lf 16643981408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 516155) (lf 59930565173291) (lf 3318163)) (node (lf 3959791659) (lf 5973286983) (lf 9224480056519836844242) (lf 10939924496))) (node (node (node (lf 10403029131) (lf 1335386) (lf 10403029131) (lf 10403029131)) (lf 1482805) (lf 9076798001593970114710) (lf 2105473)) (node (node (lf 30238650343447) (lf 786499) (lf 30238650343447) (lf 30238650343447)) (lf 106115288604825) (lf 8929278099347788546210) (lf 3162419)) (node (node (lf 1400995) (lf 131957099724906) (lf 1400995) (lf 1400995)) (lf 106115691323553) (lf 9224435015574619766954) (lf 3539303)) (node (lf 4094042157) (lf 50033081294923) (lf 16712130803) (lf 10939990040))) (node (node (node (lf 1171471) (lf 12214362166) (lf 1171471) (lf 1171471)) (lf 9002857885867424759956) (lf 119311441764505) (lf 3195139)) (node (node (lf 118209782145171) (lf 1876046) (lf 118209782145171) (lf 118209782145171)) (lf 105015911276715) (lf 128108608643271) (lf 3375425)) (node (lf 6912548903) (lf 614467) (lf 16175194347) (lf 3457393)) (node (lf 4228210727) (lf 12322848423038629232654) (lf 13872528070710125068344) (lf 10201563160)))) (node (node (node (node (lf 1543626759) (lf 12482723870) (lf 1543626759) (lf 1543626759)) (lf 106114751733905) (lf 7852433491) (lf 70926889558125)) (node (node (lf 6493974569610265067656) (lf 12483076154) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1515577) (lf 68725718491165) (lf 3391773)) (node (node (lf 32437539397651) (lf 15435874394) (lf 32437539397651) (lf 32437539397651)) (lf 68723570810909) (lf 136905372803303) (lf 3359063)) (node (lf 11879653543) (lf 56630687948871) (lf 1990771) (lf 3391869))) (node (node (node (lf 110512261111943) (lf 12214255651) (lf 110512261111943) (lf 110512261111943)) (lf 92487031319405306755432466) (lf 119311441748119) (lf 2105535)) (node (node (lf 12013723795) (lf 126456722931776) (lf 12013723795) (lf 12013723795)) (lf 106115288719541) (lf 1585320401457348696) (lf 3326247)) (node (node (lf 10551960982613777399822) (lf 15705350250) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 516127) (lf 1630362445917274154) (lf 3473761)) (node (lf 7181131819) (lf 14027399367) (lf 2007157) (lf 9664315408))) (node (node (node (lf 11476787339) (lf 15435874339) (lf 11476787339) (lf 11476787339)) (lf 4094107701) (lf 53332287348761) (lf 8658067521)) (node (node (lf 30238650327059) (lf 15704342595) (lf 30238650327059) (lf 30238650327059)) (lf 7084382990303170461848) (lf 958565) (lf 3408183)) (node (node (lf 10773348927599370633250) (lf 136355548954736) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 106115557105825) (lf 68726792478797) (lf 3342697)) (node (lf 11611234445) (lf 129206375243915) (lf 16577880295) (lf 13087473688))) (node (node (node (lf 2080497675) (lf 12214550582) (lf 2080497675) (lf 2080497675)) (lf 31339772698647) (lf 136903762026649) (lf 3293443)) (node (node (lf 1253401) (lf 16241279054) (lf 1253401) (lf 1253401)) (lf 9224227824150620029098) (lf 127008828350631) (lf 3522881)) (node (lf 6912532487) (lf 1663171) (lf 1974385) (lf 3359091)) (node (lf 1360121175145234446) (lf 114912656949392) (lf 136905775456473) (lf 12482723868))))) (node (node (node (node (node (lf 1204359) (lf 737308) (lf 1204359) (lf 1204359)) (lf 3288670225) (lf 63227623530515) (lf 136905641107641)) (node (node (lf 9664848010) (lf 128655075131446) (lf 9664848010) (lf 9664848010)) (lf 11437260579116744491030) (lf 12765570287955625001034) (lf 3514795)) (node (node (lf 101715631349897) (lf 14362124374) (lf 101715631349897) (lf 101715631349897)) (lf 35738222026805) (lf 9076870067985174806694) (lf 3342661)) (node (lf 127005875298439) (lf 1679555) (lf 1657395039200706608) (lf 3539315))) (node (node (node (lf 11208302727) (lf 14362001438) (lf 11208302727) (lf 11208302727)) (lf 1080961228892078224) (lf 14564368533) (lf 14020102025498824900668)) (node (node (lf 7674638256168252833928) (lf 133053390143546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 66524816023607) (lf 6510338135) (lf 3473695)) (node (node (lf 32437673615371) (lf 1015898) (lf 32437673615371) (lf 32437673615371)) (lf 105565801316524) (lf 136905372803273) (lf 3539287)) (node (lf 11879653513) (lf 98531217821732469624815622) (lf 1666395641519685682) (lf 3383707))) (node (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (lf 102816619585683) (lf 122609976631447) (lf 2023663)) (node (node (lf 29139004497941) (lf 12885917760) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184567) (lf 63229100089443) (lf 3359023)) (node (node (lf 12886220952) (lf 1015909) (lf 12886220952) (lf 12886220952)) (lf 35738222010417) (lf 131407411962027) (lf 3309923)) (node (lf 129204227498123) (lf 15638077641) (lf 112434528969722038816768052) (lf 128652524994576))) (node (node (node (lf 7453250302387237781643) (lf 16107462768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12148170901) (lf 66526426865689) (lf 8657969217)) (node (node (lf 84022336846697872777953286) (lf 16644595832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11584834534455804051498) (lf 1892455) (lf 3211577)) (node (lf 1876137) (lf 7121298999747529801888) (lf 132507057873101) (lf 3506539)) (node (lf 15906349229) (lf 13758980237) (lf 16577650871) (lf 10201374744)))) (node (node (node (node (lf 1335435) (lf 16107044892) (lf 1335435) (lf 1335435)) (lf 7583703057) (lf 102157552558725185994768402) (lf 9445854497302812360888)) (node (node (lf 1225005488064806924) (lf 12214829110) (lf 1225005488064806924) (lf 1225005488064806924)) (lf 105015777091751) (lf 68725987057755) (lf 3457291)) (node (node (lf 7969822186296669536392) (lf 131955757547606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064504349) (lf 66527500755017) (lf 3408207)) (node (lf 1384489) (lf 1876169) (lf 132507057856689) (lf 3375481))) (node (node (node (lf 11208417415) (lf 1875998) (lf 11208417415) (lf 11208417415)) (lf 63225878454323) (lf 48934106488855) (lf 1056831)) (node (node (lf 3422773267) (lf 13087801408) (lf 3422773267) (lf 3422773267)) (lf 66524816023605) (lf 6376087631) (lf 3195173)) (node (node (lf 10403070090) (lf 15704342624) (lf 10403070090) (lf 10403070090)) (lf 532543) (lf 9150634525732254580904) (lf 3473755)) (node (lf 15637749897) (lf 127008023044231) (lf 134706483716275) (lf 3506559))) (node (node (node (lf 2885902347) (lf 14362001443) (lf 2885902347) (lf 2885902347)) (lf 6863008549520194945170) (lf 9076798002144061571222) (lf 1958079)) (node (node (lf 30238247673875) (lf 14362894422) (lf 30238247673875) (lf 30238247673875)) (lf 106115288703129) (lf 133606435250403) (lf 3506479)) (node (node (lf 417827) (lf 133056342933606) (lf 417827) (lf 417827)) (lf 11806492703664705568816) (lf 9224444023324234498218) (lf 3424615)) (node (lf 1417261) (lf 15638012041) (lf 136905641074869) (lf 10200776728))) (node (node (node (lf 95117487743115) (lf 1335420) (lf 95117487743115) (lf 95117487743115)) (lf 12685058197) (lf 66526426767385) (lf 17248952513)) (node (node (lf 100615582834823) (lf 737358) (lf 100615582834823) (lf 100615582834823)) (lf 103916399648939) (lf 1612345848116297766) (lf 3506491)) (node (lf 1026919682631073954) (lf 9445602264933327044768) (lf 1080994218402152620) (lf 3375473)) (node (lf 3288686607) (lf 1504253957890457670) (lf 66528305946681) (lf 131951596797976)))) (node (node (node (node (lf 873787397950750854) (lf 286750) (lf 873787397950750854) (lf 873787397950750854)) (lf 106114751766673) (lf 133605092909203) (lf 16846315755)) (node (node (lf 97317584773257) (lf 117660227125306) (lf 97317584773257) (lf 97317584773257)) (lf 9076653869361651925142) (lf 68725987057741) (lf 3211543)) (node (node (lf 17044376608779) (lf 786522) (lf 17044376608779) (lf 17044376608779)) (lf 68723839311925) (lf 66528037642281) (lf 3539279)) (node (lf 3825606697) (lf 1630279) (lf 9445818464107209818288) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 16241279006) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 63225878437907) (lf 12617996332616565440534) (lf 2105591)) (node (node (lf 12013707411) (lf 12885688384) (lf 12013707411) (lf 12013707411)) (lf 66524816023577) (lf 6375989279) (lf 3326245)) (node (node (lf 10478164998020038557708) (lf 1015904) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4228341791) (lf 58830516477995) (lf 3375457)) (node (lf 7181017131) (lf 7047028807) (lf 9224480056519836844210) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 786467) (lf 11476770955) (lf 11476770955)) (lf 3825639475) (lf 1777753) (lf 8658067577)) (node (node (lf 47830836387863) (lf 1597536) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184553) (lf 827491) (lf 3277107)) (node (node (lf 1466531) (lf 133056611369066) (lf 1466531) (lf 1466531)) (lf 106115557171377) (lf 9224444022773874507946) (lf 3178857)) (node (lf 7315267629) (lf 58829979639883) (lf 16712130791) (lf 100065759117336))) (node (node (node (lf 2080514063) (lf 13087719478) (lf 2080514063) (lf 2080514063)) (lf 1499191) (lf 136903762043081) (lf 3227907)) (node (node (lf 118209782145159) (lf 15435874382) (lf 118209782145159) (lf 118209782145159)) (lf 102816351084699) (lf 128108608643239) (lf 3408193)) (node (lf 56628540153895) (lf 680003) (lf 16175194343) (lf 3482023)) (node (lf 1360121175547920422) (lf 132505178579089) (lf 13872528070709319761976) (lf 245788)))) (node (node (node (node (lf 2617368583) (lf 12885426206) (lf 2617368583) (lf 2617368583)) (lf 132504104607913) (lf 7852466261) (lf 68727329366109)) (node (node (lf 7674566190327676371080) (lf 15369453626) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737953558581) (lf 1810644) (lf 3522845)) (node (node (lf 50029725442067) (lf 15704342618) (lf 50029725442067) (lf 50029725442067)) (lf 68723570745373) (lf 132506789404873) (lf 3408215)) (node (lf 12416524455) (lf 47834057990151) (lf 64329148555315) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 12215148598) (lf 110511187435657) (lf 110511187435657)) (lf 102816619602099) (lf 122610110881991) (lf 2056439)) (node (node (lf 14161207443) (lf 128655746220096) (lf 14161207443) (lf 14161207443)) (lf 101717107974297) (lf 12987084341976450695256) (lf 3162411)) (node (node (lf 10551960982613777367054) (lf 16107044965) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 12953575611) (lf 1630361895557480490) (lf 3490145)) (node (lf 7181000715) (lf 14564270279) (lf 68727597867123) (lf 117657408552976))) (node (node (node (lf 13624270987) (lf 15436374118) (lf 13624270987) (lf 13624270987)) (lf 7852204085) (lf 66526426882121) (lf 8658034801)) (node (node (lf 47830836371475) (lf 15705071722) (lf 47830836371475) (lf 47830836371475)) (lf 9150418326558640242840) (lf 1876195) (lf 3424567)) (node (node (lf 1417379) (lf 16107143280) (lf 1417379) (lf 1417379)) (lf 141300197728433) (lf 68726792478765) (lf 3359083)) (node (lf 15906218155) (lf 112163810721930) (lf 16577880279) (lf 10201186328))) (node (node (node (lf 43432789794827) (lf 12214599734) (lf 43432789794827) (lf 43432789794827)) (lf 93694038668630720082395158) (lf 136903761928345) (lf 3326211)) (node (node (lf 48932092846103) (lf 16643981390) (lf 48932092846103) (lf 48932092846103)) (lf 9224227824150620029082) (lf 9076870068535266394310) (lf 3547567)) (node (lf 88859811120682653817520134) (lf 1728707) (lf 62129722695729) (lf 3391859)) (node (lf 1450033) (lf 131955422724240) (lf 136905775456441) (lf 12885426204))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ee24b3c20f0f85 0xfba3dcc20f041a 0xde427649698952 0x544277496b86e6) (w 0xf141ca496d8296 0x1d2e3d3874a92df 0x1bd44b8c7a70d41 0x1b2a4bac13b12e7)) (q (w 0x142c49a49778f26 0x11b43f54979925a 0x25f63d386f492f7 0x24b237ec6890df9) (w 0x1bea4a8c95112f6 0x25ee354834f0d0e 0x1e424bfc11305fd 0x1e4c3b949818f26))) (q (q (w 0x133c27f47738f22 0x11e623c83949307 0x1cea4c2c7a70d8d 0x130c3c8c7910f26) (w 0x262628585f0930f 0x4fc4c5c9710e6d 0x1a2c3d28632931b 0x26463d387a4931f)) (q (w 0x265631989938e6e 0x1e9c37449978986 0x266634287508dd3 0x67c14b499b89e6) (w 0x26443c7499d8536 0x17ca4cfc6331323 0x25f436349a18f1e 0x26960d185309347)))) (q (q (q (w 0x1dba4b7c3e312dd 0x26a63d289a78f4e 0x26ae075824b052d 0x7da4d6c6890d55) (w 0x6cc18049af82f6 0x26ce12482969363 0xd3a4dac9850edd 0x1ebc31949b7841a)) (q (w 0x18cc34487b09373 0x1ddc35349bb8d56 0x33414b49bd8d9a 0x21cc19d881e937f) (w 0x129425389029383 0x241425689169387 0x4ac09e49c39386 0x12942558828938b))) (q (q (w 0x245c258882a938f 0x6f40fc49c7938e 0x5a4e5c81d1393 0x1b524e6c157049a) (w 0x8ec35686d58f2e 0xa9c14049cf82ba 0x274e186834893a3 0x189a4eac26d0ba5)) (q (w 0x275e32b85c50622 0x18d42cc83e90b29 0x145c2c149d98c82 0x1dcc2c149db8412) (w 0x195c2ad850b0bee 0x27761de83b28ee7 0x25fa4efc9bd0279 0x1a9c1a5813d060a))))) (q (q (q (q (w 0x1b3434586850dea 0x35409f46c78d8e 0x98c127497f8676 0x278e37486f493c3) (w 0x4fa4f2c47b0c25 0x279e198834d12e6 0x1ce24f4c2cf02dd 0x13044f5c79d0f3e)) (q (w 0x233c428801693db 0x27c6345879a93df 0x1cfa4f9c32b0699 0x27de37d89f58e82) (w 0x27ee4f989f98982 0x1eb4389c7770e25 0xdba4fec63307e6 0x1d0438a49ff843e))) (q (q (w 0x1b7a500c6cf0e2b 0x27c435046838d06 0x27c64c584c08d43 0x280e3ce879f0ded) (w 0x1caa502c3331039 0x282639b8a078f4e 0x1baa505c6870ddd 0x283e3518a0d8f3e)) (q (w 0x24da505ca0b0e61 0x215400b4a118cba 0x281c3cd485591a6 0x22bc423801691a7) (w 0x216446b8016908f 0x224c421801690b3 0xe0c34087069087 0x1eac31948938d6e)))) (q (q (q (w 0x22be16a89e88f57 0x1b3223ac47508f1 0x216c00b44798d0a 0x27a62f3829690b7) (w 0x1b8a509c22905d1 0x285635482850d0e 0x1a94390c7930e41 0x1c7250cc435142f)) (q (w 0x286e3c7871d8f4e 0x1dea50ec6830d49 0x5a50fc5890d12 0x1eb243bc877107e) (w 0x18cc3668a218eee 0x1b42511c1fb0d9b 0x1c9c0fd8a258d12 0x1c463908710944f))) (q (q (w 0x22cc43d82a71225 0x28ae38e87369453 0x1aa2516c79f0f39 0x11ec3084a2f8d0e) (w 0x28ce0d1816e9463 0x27ee40f89fb1055 0x21fc45b82a71269 0x1a1c39f84c0946b)) (q (w 0x20fc19188ae946f 0x1b3a41fc8711106 0x1a1e35481fb0d0e 0x1acc11e867b0dad) (w 0x2424428816e8cf7 0x2524437816e90a3 0x57434086b690df 0x1ade2f086528d03)))))) (q (q (q (q (q (w 0xc8c1b481d905f9 0x13942e58a32915f 0x25260a986110c26 0xbf2519c4e50b6d) (w 0xd3251cc2ff00c2 0xcb443f4a3b93ee 0x283436e4a3d916e 0x153a51fc28705d2)) (q (w 0x1e9c3864a41899e 0xfcc522c7371487 0x1e7c3964a478982 0x257a38fc71f1493) (w 0x1a9a525c9530a3a 0x293e1f98a4d8e26 0x20c4332851d1069 0x195c49a4a519056))) (q (q (w 0x198441c4a538cb6 0x199449a4a559056 0x10244144a578cbe 0x231252dc83714b3) (w 0x24d252ec8b70cc2 0x198e52e86690cc6 0x4fa36fc9770dbd 0xcd440e49779432)) (q (w 0xc2c40a4a5d867a 0x25f43d24a5f861a 0x296a3d2c633069a 0xcbc40f497d8c32) (w 0x142c2784a5b867a 0xcc44bd813e94c3 0x232c426801692f7 0x20dc2638832909b)))) (q (q (q (w 0x2996263892e94c7 0x245a533c2670195 0x16d2534c8090236 0x4fa535c4df09ca) (w 0x29b619e81fb137a 0x6324eec9dd0b31 0xf1c297418d82a6 0x94a297c5970b2a)) (q (w 0x1eba537c2690b56 0x1aa635487af8e82 0x2572538c9bb027d 0x295e52b89310cc2) (w 0xd04190823f05f9 0x1384272860e94e7 0x3ac123829694eb 0xf141e5859881d7))) (q (q (w 0x29e6342877494ef 0x44031855309a9 0x24dc249891694f7 0x79c2a94a7d9012) (w 0xfa42b94a7f83b6 0x1e9c3af4a8189c6 0xc540de82ea8ebf 0x2a1603b882a9507)) (q (w 0x1e02543c9b50b05 0x1bb637687818f26 0x272544c17b0501 0x732545c05700ba) (w 0x1e9c3be4a8d80c2 0x1e9e0b183268efb 0x2a32547c5590b29 0x67c0c54a8d82aa))))) (q (q (q (q (w 0x2a4e501834a9523 0x2a5643e817b1239 0x17da54bc26b0649 0x138c2b84a998f1e) (w 0x98c13582fe8ae3 0x2a7637a834a9537 0x278e1a589e305d1 0x19c254fc6df03f9)) (q (w 0xc3568aa18f2e 0x6dc0df8aa382ba 0x2a9e23685f4954b 0x1dfa554c5bf1071) (w 0x6f40fe4aab8f3e 0x1dfc3cf874c955b 0xf361e680428eff 0xd32554caa91075))) (q (q (w 0xa557c1f91346 0x1dc2338c6730ce2 0x16f43134673945a 0x1bac3cf86c88ee3) (w 0xa9415387f28dd7 0x62e0a9818a9563 0x26c2559c32506d1 0x5ec0fe49b1860a)) (q (w 0x1a2634486f0956b 0x13ca378c2ab154d 0x137c2694aa782f6 0x1ba43cd4ab782b2) (w 0x8cc181889a8dd3 0x18c2ab4ab98452 0x189a55ec0611577 0x17c2ab4abf8ab2)))) (q (q (q (w 0x269c386405d80ba 0x1dd434286f88e1b 0x1be603a81f88d0b 0x1dd62eb85d509a5) (w 0x134e2f085e509a5 0x1ab24d3ca8703f1 0x2b060ae87190f2e 0xba2561c7770ec9)) (q (w 0x1e7c3b04ac58466 0xb9a563c6dd0ec3 0x26d40fc4ac98d12 0x1c043cb8718936b) (w 0x83410587c88e33 0x2b2e2ad862a8f93 0x2312566c1b30605 0x156c2c34acf8556))) (q (q (w 0x1d3e3c9874e95a3 0xbb23c9ca8703f5 0x18344624a878dd6 0x7da569c5bd0b7e) (w 0xefc1ca46df8dbe 0x184c13685d095ab 0x11842fa4ad78c1a 0x14242de860c95b3)) (q (w 0x2b76284861295b7 0x183430881ad0a59 0x2b86561853c95bf 0x1b42571c61b0a99) (w 0x67c0c646d1943e 0xa6c572c297143f 0x1f743ea801695cf 0xdbc135836c8fab))))))) (q (q (q (q (q (q (w 0x1a2c3cd862a8fbb 0xc55087008d17 0x8c45514aa18706 0x139456b4ae98456) (w 0x92414d4aeb8c1a 0x2bbe124830295db 0x572578c64f0c82 0x7841b548939126)) (q (w 0x193c31c8af386de 0x1b7e36f828695eb 0xe52268c4df09a1 0x231a020c1670082) (w 0x12fa57bc65b0cd2 0xe442504a3b9476 0x1d043bc449f893e 0x18340d686108943))) (q (q (w 0x19ee33d815c8ef3 0x28e2520c5791481 0x12fa57cc63d0c6a 0x4ea57dc13b1316) (w 0x16ea57ec4b501ae 0x2ada57fc6190492 0x1e7c3514b0189fa 0x2c16507813c9607)) (q (w 0x17d2583c6691261 0x16fc4c8c6331322 0x26564ca84be9613 0x121c585ca490f51) (w 0x196c2478b0d8c66 0xf645504b0f894a 0xef42824aa187aa 0x283c1754b11878e)))) (q (q (q (w 0x4fa589c11915fa 0xd2a50ec283143a 0x1caa58ac65d0636 0x1652345c4870d16) (w 0x14e2395c66f043e 0x14742cc4b178ab6 0x4ac19b813a9633 0x1cb6581872c9637)) (q (w 0x2c0e095848b1636 0x122a58ec5d70c1d 0x1cba58fc3d70236 0xe523b2c7650eee) (w 0x2c8653b85950ada 0x25bc1ca83e90aa1 0x9c417e4b23878a 0x46409d4b2584d2))) (q (q (w 0x261c2fb4b27866e 0x194a4c3c50b08da 0x2cae30c8b298686 0x29c05180250089) (w 0x2cbe247848a965b 0x2cc62448a09097d 0x21431986a90279 0x1286250873e8d53)) (q (w 0x160239fc2490b6d 0x286409d450d8a1a 0x185c0e48aee9433 0x2cd629085009667) (w 0x63259bc21d06dd 0x1ebc3924b39833a 0x1ea431947af8c66 0x2cf624c89949677))))) (q (q (q (q (w 0x2cfe0c082c90531 0x1ea25a0c48f1329 0x1e76319879d0f3e 0x2d0e24787a98c4a) (w 0x189a5a2c7070705 0x61459a4b478f36 0x1d420c2c16f0ae6 0x18aa3a8c6331442)) (q (w 0x2886186834b1406 0x1c9259ac33f0601 0x7244e647258e82 0x2d2e34487b09693) (w 0x18aa5a6c63305da 0x1bfc3724b4f8dd2 0x18cc14187b10dcb 0x1134018844e96a3))) (q (q (w 0x2d56131861096a7 0xa1a5abc31505d1 0xecc2264b598dca 0xd0c5994b5396a6) (w 0x2d6e017818c9667 0x2d325aec295052e 0x5945ad4b5f8256 0xb9a5adc295052e)) (q (w 0x13025a7c30d169e 0x26a43194b619412 0x1d143cb87009353 0x142c27647018706) (w 0x2d960d2829896c7 0x2d9e39d87210865 0x184a5b4c2c30529 0x2dae2928501033e)))) (q (q (q (w 0x2db629281830a01 0x2dbe2e582410b6d 0x2dc62c086730c49 0x13fc28080330761) (w 0x141a5bac50916e7 0x18324d2c4ff134a 0x13025bbc51d0cd6 0xd0c5764b798e6e)) (q (w 0x2dee09582ec95db 0x18a25bec1a30a59 0x9042dc4b7f8b7a 0x4ac2454b818b96) (w 0x1c1638283829707 0x174a5c2c4b10c65 0x2e1e2da85bb04d2 0x4fa30fc61f0975))) (q (q (w 0x1aae37f80cd0d56 0xe0a5aacb550b71 0x1d0439847198e32 0x1d065a586328e63) (w 0x153c2a6806507bd 0x2e263a082e89697 0x1c1e38385610705 0x123c5c289930981)) (q (w 0x2e1618283689327 0x2c2e3198b0b0911 0x4f25c5c51d0b25 0xe5c1f94b8d80f2) (w 0x2e46152834e971f 0x2e4e14b802f0529 0x293e03c8a4f0279 0x2ada5cac2c70c21)))))) (q (q (q (q (q (w 0x2dc5334ab78702 0x299e1bd8b00816f 0x94a268c15909a1 0x54c0c4425382ae) (w 0x10661bf84188313 0x13522e8c4e50ba1 0xdec1d844d582b2 0x9460ab82508763)) (q (w 0x72a20dc37f0835 0x5540e641cb82aa 0xf7e1be83de839b 0x93a1d9c37b0765) (w 0x13944ea424f82ae 0x174e27285d293ab 0x14b24b7c37d12dd 0x1384298452d89c2))) (q (q (w 0x15ce27185728a63 0x27822b7c4e30add 0x55c53749e182ae 0x2a460a98a9094df) (w 0x134a3bac1590ee9 0x178457f44d382b2 0x290630b8a4095ff 0x2dda580c667160d)) (q (w 0x17845764b078bae 0x262632f898895db 0xe9a28cc4d90a31 0x5340e043a786e6) (w 0x146e26c851a8383 0x8f226ec4dd0b8d 0x53c11d423d829e 0x8e60a782388477)))) (q (q (q (w 0x104a2b2c4db0ac9 0xddc207441386ee 0x10461bb8410881f 0xe920bfc14b02fd) (w 0xdcc1d143a586e6 0x132e0a884ca8747 0x1332264c1510991 0xb1441f44cd82a2)) (q (w 0x20fe255897e8b8f 0x2952075c34301d5 0x1984378497f94a2 0x29462588b1a8de3) (w 0x2db258dc0ef167d 0x17845954b3f8bb6 0x2cbe2528b2e9657 0x274a4edc65f13b5))) (q (q (w 0xcb44e849d38656 0x22be19f88ae93a3 0x130a4a4c5d51291 0x175c5b54b6d8cca) (w 0x2dde25589c496d7 0x272a4e7c14f139d 0x56453d49cb94ba 0x28fe1998a3e94f7)) (q (w 0x2872552c14d1549 0xdd45504a1d8676 0x2c4e19b8b129543 0x2d0251dc6691475) (w 0x12945984b41894a 0x293e25b8a4e9663 0x264a4eec37b13b9 0x19844c349938956))))) (q (q (q (q (w 0x28861958a20930f 0x1b1a0c2c0090309 0x19f400146c78662 0x19fe33f80028cfb) (w 0xa33ac6750005 0x19e400146778cee 0x14e34780528007 0x57233cc6ad02b9)) (q (w 0x1ac40ae468f8d5e 0x1abe359815c8d5b 0xe0a0aec6b502b9 0x1ec431943838e06) (w 0x18ce3d686328d63 0x1a4a34ec79f0d39 0x1ddc02946938eee 0x1a7e37f869e80a7))) (q (q (w 0x1ae2359c7970e89 0x1e5c35f46b58f2e 0x19d63cc86748d73 0xe0a347c7990d1d) (w 0x1e3433b43838f32 0x1ab63c686ac8cef 0x1aba001c76d0005 0x1cd434646af8eda)) (q (w 0x1afe39a871a8d1b 0x1c1233ec7350cf9 0x1bcc34846ff8e6a 0x1af637986bc8d23) (w 0x1b6a362c6f30d89 0x1bcc33f46db8de6 0x54e0a980168cff 0x5a0b0c161002d)))) (q (q (q (w 0x55400b415982b2 0x55e0ab801682ab 0x5a0afc15f002d 0x217c00b46f39032) (w 0x1c1643480168e07 0x5a38dc867002d 0x21ac00b47358ff2 0x1db643180168e8b)) (q (w 0x5ba00bc7b5002d 0x3c0b740098012 0x4e009816e801f 0x132a0b7c84902dd) (w 0xde426444cb86f2 0x13361bc84cc8993 0x1322265c4d70995 0x135c26644c989ae))) (q (q (w 0x1dde46c885a899b 0x1352268c38109a1 0xe043ba44d589be 0x134e1c084d28eeb) (w 0x5ba0acc38102b1 0x208c379416f91b2 0x1c0e46d87028de7 0x1c6a382c8e50e09)) (q (w 0x200439a471b91c6 0x1d1647387448e6b 0x5a3b6c8df0ed9 0x19744e940178f76) (w 0x1e5e19b8b768f1b 0x2c0a3ccc3351505 0x18453d479f8962 0x1ec632d8b408f5b)))))))) (q (q (q (q (q (q (q (w 0x6123dac65b1325 0x61c127418589c6 0x55c1d784188f77 0x292438747f9818a) (w 0x200650682e88e1f 0x278240cc12116ad 0x240ab4849851a 0x1444449485b801e)) (q (w 0x287c14d485f8a1e 0x1c05f8ae690c7 0xbfc0ed81cc90cf 0x34061830310d3) (w 0x23664c786f490d7 0x4f246dc9a90b0d 0x19f436c48df8e5a 0x17d450d843291c7))) (q (q (w 0x200640086a291cb 0x239e2db84230b75 0xfd44c9ca4d0279 0x286e2bb865293a7) (w 0x164c2cc81e30ae1 0x38c06f867e943f 0x234c2454a7b827e 0xc5424981210c56)) (q (w 0x2b9e2e48b069507 0x1a16186868513e5 0x1062581c493163d 0x19cc3134b41818a) (w 0x2dde46c834e96af 0x16e25cbc5bd0e7d 0x264c1f84b998802 0xa745c2407980f2)))) (q (q (q (w 0x236e2ad88da9327 0x2bc25c2c19d0529 0x21a6327824910d2 0x1152578c41708a9) (w 0x28bc09d4b9b875e 0x28b43144b9d9372 0x2a862068aa0973f 0x18925d0c8d30911)) (q (w 0x1e6c31446a18d42 0x2e7e5cf86a29747 0xd2a472c0db11c9 0x2e843144ba591b2) (w 0x12225d0c3150242 0x2e9e31488190b42 0x15325d4c2290b4d 0x77c2b94bab8ab2))) (q (q (w 0x36c2194bad8aae 0x26fe11489be975f 0x1d6a472c2ab11c9 0x1794329475b8dfe) (w 0x1bfc3b54bb18aee 0xd045d845658aca 0x2e862498ba08ed7 0x2ece2b185611125)) (q (w 0xdbc1b581e1044d 0x864191836c976b 0x27f61ce89fc976f 0x16024d4c9a90b01) (w 0x1a2440c4bb98ab6 0x19fc38583a49777 0x2ef62b48594874b 0x2e9e2498121174d))))) (q (q (q (q (w 0x2efe08d84930911 0x1042433c0c510cd 0xf5c58644118e32 0x16240cb85f28e33) (w 0x156c3124bc18a2e 0x113405f841a9787 0x147c27f4bc588a6 0x2f1e1d485770bc6)) (q (w 0x13fa5e4c4c50b49 0xf1c2ca4bcb8752 0x15e44c14bcd8b2e 0x19bc11185989307) (w 0x2f46267854c979f 0x60c14c4bd38af2 0x2f5e13d823897ab 0x2e6a5e4c2291791))) (q (q (w 0x27ac25f4b9b81ee 0x12fa5edc62917b3 0x2f0a5eec34b13ee 0x2dc0874bc38b7e) (w 0x2f862de85b697bf 0x2f8e28383c10a01 0x2d6a5b3cb67097d 0x114a5f2c5d313aa)) (q (w 0x4ea2f1c5e3075e 0x1bd41a74be793e2 0xc3446c89f297d3 0xf7c006841897d7) (w 0x2fbe1ce843097db 0x18a250dc5dd1435 0x3144354bf18bde 0x2fce182862890d7)))) (q (q (q (w 0x15ca4c1c5dd1305 0x2b8e2ab8ae3038a 0xcfc19181c50601 0x2fde2b0858097eb) (w 0xe2c2bb851f143d 0xd0c124829497f3 0x13145f04bfb8bc2 0x2ff624c84c097c3)) (q (w 0xdba5ffc4971689 0x16f458e4c018446 0x28b41a58629053a 0x13043a187390dfa) (w 0x26e2601c66b0a3a 0x1c342c34c05946e 0xb1c33683688e1b 0x27ae4f5862a980f))) (q (q (w 0x140427f80330311 0x302e22b86109813 0x30361a58995053a 0x194a607c29d069d) (w 0x3022608c5d70af2 0x18f45b58613051e 0xa3e327864b0a02 0xe52609c5270729)) (q (w 0x2f2a23bc47708e6 0x178a5e5c5d70a46 0xefc5b945e381ee 0x1bf46074c1589fe) (w 0x11fc23e8394981f 0x305e2ba865288ff 0xb641b74c198cd6 0xe342938ad69837)))))) (q (q (q (q (q (w 0xb643094ad78cd6 0xc341a54c1d8cda 0x308618689f2983f 0x308e18080c104a1) (w 0x15e455b4c2585fa 0x1eac3c085a2984f 0x2eae1e98baa9853 0xa6421184f908a1)) (q (w 0xb3407986130c22 0x189456d85809857 0x1ce4516873d14f2 0x30b6160861095b7) (w 0x1742617c40108a1 0x1a142c44c3184e2 0x2a862028aa08d0b 0x13fa594c61b1651))) (q (q (w 0x10245f74c33887e 0x30b23d7c7af17df 0x18a2616c5d50b96 0x2dac6044a939526) (w 0x2fe61e28bf8986b 0x1d9a61bc0d50275 0xd0c17f4c3993ea 0x90c2dc4c3b8492)) (q (w 0x1c042664c3d8b96 0x16d45a085b68e03 0xcfc19183689683 0xd0c1248b5c987f) (w 0x133c2bc8bca9883 0x133c1478c109887 0x13343598678851f 0x2e9e18a8ba6988b)))) (q (q (q (w 0x183a623c5670729 0x77c0e54c498b7a 0x173e2e786109897 0x632626c4230729) (w 0x2eba627c5290a3a 0xb3461a4baf88ba 0x2f417f4c518c26 0x4f408b8a7a98a7)) (q (w 0x315613882fe94f7 0x12842c34c5784d2 0x316e095814098b3 0x12fa62ec5bf0c51) (w 0xe0c3844c5f8f22 0x14440bb84ee98c3 0x318e072813e82ef 0x160a632c257139d))) (q (q (w 0x183c1b4850903fe 0x31a6163836a98cf 0x1e2637f878909b9 0x31ae4dc87310915) (w 0x986130841f0f11 0x107e20a85c90b69 0x98631582610c49 0xa3a3c4c5bd17e5)) (q (w 0xa3e30b866b0a3a 0xc0a5f9c5bd0b71 0x9142dc4c6d849a 0x18ec28e8c50848b) (w 0x16e2637c64d0c92 0x16da3c4c2ff0f12 0x12842614c718452 0xf2c4d24c738b02))))) (q (q (q (q (w 0xb6c30949a589fe 0x162263ac5d70a4a 0x10242194c778942 0x31ee50582ea98f3) (w 0xa5263ec0db0509 0x3543cf4c7f8452 0x287606a8a1c8f3f 0x2c0a640c7150ecd)) (q (w 0x237c58f4c8391be 0x321634482ea91bf 0x3e2643c6e50509 0x147427f4c89805e) (w 0x323616b86129917 0x12fa647c1ff06d1 0x17424f5c49913d6 0x324e3078c91884a))) (q (q (w 0x2f6a62ccc5916d9 0x9e411c4bdb8932 0x13242d185a5080e 0x1a0433c87490daa) (w 0x131427742799766 0x15e42ee8652880f 0x170c5d946d58c2e 0x145413c4c958b8a)) (q (w 0xc7c18e83150a2e 0x18942fa85f11312 0x18bc2df86291786 0x1ce451687370efa) (w 0x162213cc73b1302 0x122218fc62f0a2a 0x176c3094c978242 0xbc05f81529933)))) (q (q (q (w 0x3276247888e9937 0x28ea64fc1b303f1 0x223251dc31b0932 0x9740ae4ca1856e) (w 0x329623687b09947 0x329e24789f91841 0x1e32654c4cf0aad 0xc54315478d91b2)) (q (w 0x19c434a80c89957 0x145428b8bb28193 0x32b605789ce8d2b 0x2f7623682b717b9) (w 0xd2a4d1c9a303f1 0x32c61578caf862e 0x32ce10082050cf1 0x32d609281290cf9))) (q (q (w 0xab618382ad0695 0x32de100820502b9 0x220c009800f10ed 0x32ee2488b309973) (w 0x16d265cc0091971 0x133c65ec4250842 0x33062108418997f 0x2e2a65fc5dd197d)) (q (w 0x35c4bb4b8b8cd6 0x330e12182fc92ef 0x155c2a783e507bd 0x331e52283f0998b) (w 0x327622b8c9d097e 0xdba65cc8831971 0xdaa664c21d05aa 0x19a44dc4ccb859e))))))) (q (q (q (q (q (q (w 0xf3c5964ccd8662 0x2eb2667c0a7035e 0xe525d6cbd1099e 0x172c2db4cd18796) (w 0x17ac3124cd38486 0xc0406082fc99ab 0x3366090879899af 0x336e16782d51971)) (q (w 0x337608d84b10279 0x2b2a66fc0af1549 0x1ba618a87990dd2 0x13ba670c17103f5) (w 0x8cc2d24ce38e9e 0x339e3bf85a299cb 0x7ea670ca2519c1 0x6f44da4ce98da2))) (q (q (w 0xf8c1fe49b595a2 0x784132832699d7 0x33be05e815699db 0x16ec2da8269049d) (w 0x113c1df83b299e3 0x744551445588aa 0x141c0d1818899e7 0x218c4f44cf589fe)) (q (w 0x33de337859890c7 0xb9a67cc1bd03ed 0x312c2a64cfb8dd6 0x14b43074c4b8aae) (w 0x5f40ba8aa299fb 0x340624c86e899ff 0x169a681c20f0f6d 0x2d5c2c14d058466)))) (q (q (q (w 0x184c30885090b7a 0x341e53a894496af 0xe8a35cc6b90cf1 0x7da630c37318c2) (w 0x8cc1404d09944a 0x2e461068b909a17 0xde61bc84d71545 0x114a686c219187d)) (q (w 0x7ea687c3cb0782 0x15d46254d1180f6 0x188631082e69a27 0x7f268ac1e70ae5) (w 0xb42834cfb99f6 0x6cc2a8402b8056 0x6d40dd8aa2805b 0x31fe0b88c7e9a2f))) (q (q (w 0x289434481f705ce 0x346e0bd892c9a33 0xb9a68ec51d0a01 0xcce199822b0622) (w 0x189a623ca77188d 0x1ac5514d1f8ab6 0x131c2d2406980d2 0x5b4668860e80d7)) (q (w 0x15ca668c24f13c2 0xb740b181a50b32 0xe544b783cb0c1e 0x153c2ab84e308fe) (w 0x334417a8cd3067e 0x16dc2da80c506fe 0x334632785d5197a 0x34862a783e50aad))))) (q (q (q (q (w 0x1467a843b0761 0xe2c2b3852d0396 0xbd4127816902ca 0x348e062864f1a42) (w 0x348c2a683dd0395 0x93c4f081690c1e 0x193c6688d2105ea 0x17542db85b5018a)) (q (w 0x334621c8b4085eb 0x269e333820d134d 0x348e03d80850f65 0x348c41280770f79) (w 0x2d0423d81469a4b 0x34942ea8cbd014a 0x2bdc4cb4d2780ea 0x1dbc2c44d29916e))) (q (q (w 0x83436881f89a57 0x1b4622b8d291602 0x23c448087b111dd 0x34b606a8a709a53) (w 0x349c28489c70da1 0xf2c29681af0352 0x34c657b85889a5f 0x7f2697ca5b1a5d)) (q (w 0x5ec32e8d338d9a 0x2224460894d12be 0x296c69389c71a5e 0xf2c29681a9035e) (w 0x270619789c09a4f 0x6cc17783691a4d 0x93c0d4860b05ea 0x3141e5852d02ca)))) (q (q (q (w 0x349e2ea85b70b6a 0x24c2639c66518e5 0x1ec64af89210f62 0x34be19e83391035) (w 0x35469ac08514e1 0x21fc49b87e50cb2 0x34a43d88c731056 0x21fa639c5591a5e)) (q (w 0x327443f4d1b9a36 0x18bc19c887910fa 0x199466384c2993b 0x29f432c8b0c9a6f) (w 0x1ec469b8937122e 0x1d422b8c9d1a52 0xf4c1ee8157006a 0x10ec4e38c730aaa))) (q (q (w 0x10045a0847b087a 0x6bc5be850908ae 0xe542db80c50a5a 0x16d41bf8cbd0796) (w 0x25ea3d8c4e10baa 0x1ec2586c0d5041a 0xce454447b19a4e 0xce432d87aa9513)) (q (w 0x1eaa639cb6d12be 0x24c449b83390cb2 0x1b8c34189f518e6 0x216a544c4571512) (w 0x31ce1318bf505ae 0x31cc4e089b710e5 0x1bf450384890226 0x19945b687430e6e)))))) (q (q (q (q (q (w 0x222443f888f091e 0x278414e888310fa 0x31cc5c888bc9107 0x1bf450384890226) (w 0x19945b687430e6e 0x254c3f5848f0672 0x24744968939129a 0x2d0423d88831512)) (q (w 0x183c14e89e1138e 0x10041bf82290f62 0x115c2db85b5018a 0x200a3d8c5d5197a) (w 0x22545b6c8250232 0x20d408c880e993b 0x334436a4d27914a 0xbd42ea8cbd0b6a))) (q (q (w 0x1fac5808b0c9a53 0x22f403a894d1062 0x220c63980351512 0x115c114829d1522) (w 0x2a22441c9c708f6 0x25343f788c1054a 0x1d44e086d11112 0x2df40d4803506d2)) (q (w 0xec441860f0a12 0xbbc17b81c510b6 0xdfc1148cd31692 0x11ec2db80c50802) (w 0x271c2da843b087a 0x15540d9839307fe 0x2d041fd83e907c6 0xf1417a85d5197a)))) (q (q (q (w 0x33f21ffcd290f62 0xffc12789e102ca 0x31469487b1078a 0xffe2ea85b70b6a) (w 0xbd41ff8cd11831 0xbd62ea85b5197a 0xffe2ba85690a9d 0xc0421dc06307bd)) (q (w 0x141d88cf48da3 0x2b7c1ca841f07be 0x7142ab8d2107fe 0x1844131885b13c2) (w 0xbd430684e10ef2 0x16dc2da837f018a 0x1ee469847b18baa 0x25ea441c8c1116e))) (q (q (w 0x29e444187c91602 0x220e4e3813f0d4e 0x20a4544cb0f1055 0x2c0669288831076) (w 0xb740668103014e 0x1944194833f1a1e 0xf1c1e78509053a 0x1ec41c68b410da2)) (q (w 0xf4c0f381e903c6 0x100469085570a9e 0x216c4f081c507fe 0x13843bc861104c6) (w 0xdfc06282f50c1a 0x1ec62ea85b70b6a 0xb640508d251105 0xa740af80f900b6))))) (q (q (q (q (w 0x140974883819a 0x19645a848839106 0x220c41a881b1076 0x34bc066829d138e) (w 0x27840f383010452 0x27040508b009107 0xf4c1ef832300be 0x1004441855503d6)) (q (w 0xe2c3278509053a 0x343c06683c7079e 0x7141ff857915be 0x1844131885b13c2) (w 0x16d41bf80c50ef2 0xbd430684e10b6e 0x220e3d8864d0baa 0x78c0f086d10aa9))) (q (q (w 0x1641ef46d1838a 0x1b4444181e90aaa 0x15e456f838b0c9e 0x27840e283ff0f62) (w 0x1de4308826310b6 0x16dc2da837f018a 0xbd42ea860d09c2 0x220e33285808da3)) (q (w 0x2c0603a80a11a49 0x2b7c1c686d11681 0x7141ff87b10af2 0x278413184e110b6) (w 0xbd430887790c1a 0x16dc2da80c506fe 0x10ec2ab42f58baa 0xc0217bc2f71a42)))) (q (q (q (w 0x10ee690854f1a2a 0xc34368cac90d61 0x22c4042881e961b 0x18e417b843a98e7) (w 0x17542db82f50c7a 0x1c344b442f78c32 0x155c2a783d30ab2 0x2d84245470d8cca)) (q (w 0x2d86318862f0922 0x250c00780090e09 0x3c00488428e0b 0x281440d4843913e) (w 0x32f638783f0940b 0x34ba668c45b1661 0xcdc4384cfd858a 0x4c4214d0f8676))) (q (q (w 0x2d861eb8b609087 0xc0417d861904a1 0x343e6878a049a2b 0x20bc004800f0de5) (w 0x211a694c82f0026 0x22ec004800f0026 0x16dc47389d4908f 0x33f667e8a5a9a63)) (q (w 0x16542cc83e90ae1 0x317e62f85f49a6f 0x34e618181db05fd 0xec269dc3351121) (w 0x10246684d3d97c6 0x124440a4cd18c5e 0x83c62c4d3f891e 0x32ea62cc6310c5e))))))))) (q (q (q (q (q (q (q (q (w 0x11b43e74cbb8c5e 0x11b43f14d419026 0xcbc69d4d43924a 0x226c24887fc9a77) (w 0x351e52183f09a8b 0x352634087490995 0x14126a5c3d707e1 0xce443f4d4d8af2)) (q (w 0x201c24c89269a9f 0x18bc62f4d519a7e 0x15dc2684c5f8c62 0x186c0e64d538aea) (w 0x355e19c887a9aab 0x2d9e318862f16cd 0x2e626acc32106d5 0x354453e4b998b7a))) (q (q (w 0x222419d883494fb 0x11b45548c5e9ab7 0xdba6aec839106e 0x20ca6afc66d05ae) (w 0x13542804d618ab6 0x358e31f861b0c32 0xfa41e3858d07f5 0x3596247883a8b1b)) (q (w 0x154c2a88617156d 0x359e247882a8aa3 0x2df26b4c83b0c56 0x35ae30786110796) (w 0x10941c68b7d0c25 0x16025becd6b0ba2 0x123c4144d6d8cb2 0x153c032854c9adf)))) (q (q (q (w 0x20c26b8c6390c6a 0xf4c5e98d7389de 0x1e6c503874b090e 0x1334414848f0c52) (w 0x20cc32c859d0c2e 0x18a26bac9c70802 0x169c3be879b1ade 0x100432c8d75106e)) (q (w 0x179c079829902e2 0x1d1c3e8882708e2 0x20841c187290dfe 0x5721c1c341105a) (w 0xe441fe44718d1a 0x2c9403082fe8d1b 0x1944321826904e2 0x35d628585828e53))) (q (q (w 0x2f5a6bbc5af156d 0x16525ebc2570156 0xfc26bcc51d0aee 0x35f64dc8d7b8e2a) (w 0xa626bfc4af07ae 0xb2c64c4d818882 0x361611f8d2e9b07 0xe526c3c3d70915)) (q (w 0x339c2764d8987f2 0x19642ad89a899cf 0x330623b8cc09353 0x16dc06282890c22) (w 0x19142a083e50f62 0xa26327863d0c96 0x20721f2c1bd0a75 0x199c10683430d0a))))) (q (q (q (q (w 0x142441a8341103e 0xefc4c145419076 0x3462546858796 0x2d246948183049e) (w 0x208c2da85bb0b96 0x133c2ee85790c2e 0x93c0068d129b17 0x34a429085010306)) (q (w 0x155c5d681df1692 0x15e430b882317a6 0x1fda6c6c4cf0bba 0x20ec2ac8d8f9506) (w 0x364e03281ca9b23 0xf7c1c887f9170d 0x17740328617105e 0x10623fcc4cf1046))) (q (q (w 0x1bca6cac3b1000e 0x2d2a6cbc3af082e 0x239c6cb8d950716 0x151403287f90b76) (w 0x17742bc86171046 0x28040fd47f9899e 0x207c106870c9697 0x2fb45c34d999056)) (q (w 0x1774417838d0752 0x185c2bc87f91a42 0x9246044d9b899e 0xffc2988d91103a) (w 0xe54473854f1a52 0x208c41785791a42 0x195c2ee84cf0c2e 0x18926cec8391076)))) (q (q (q (w 0x34bc4c7879b1ace 0x15cc29085010306 0x173432b8d9d02c6 0x10542da883b0b7a) (w 0xf7c25780050762 0x15646cd83951052 0xf4c3fc854f1a42 0x15e430b882f1046)) (q (w 0x20e441284cf0bba 0x16d42e68d8c8ff3 0x185c1c888e7082a 0x27ea6b3c4cf0bba) (w 0x29f440f8315041a 0x34c44f483410fee 0x5942988c090482 0x20ec41484af0bba))) (q (q (w 0x27ee41c88350cbe 0xd0469189a7103d 0x6a40d782990142 0x60c2808509035a) (w 0x174c69485b7049e 0x20d45c3844913f6 0x359c1ca856707d2 0x15c1d88a5d103a)) (q (w 0x14006805d0392 0x20942ee882f1046 0x6cc5e981df0ab2 0x15e430b87f90aae) (w 0x359c5c34449899e 0x177441783af1b2e 0x269e30b87f9099e 0x177430b8d95170d)))))) (q (q (q (q (q (w 0x90c0e549fb899e 0x2f4c0ef81851acf 0x239c1c885790aae 0x27ec2ee84cf0c2e) (w 0x20bc22489a70762 0x7fc05041858ff2 0x11260fe81f71a4a 0x269e0508d2307e5)) (q (w 0x11e441d86570c65 0x72402b8a5d0892 0x155c0d9883900ba 0xf0c1de86170ff2) (w 0x2f8c0b883a91386 0x133c2ee8579030a 0xa5c1a18d1293f7 0x1f4423088e51036))) (q (q (w 0x31464d80b9021e 0x2eb44ea86570802 0x2d042de883b170e 0x209c4e189fb0de6) (w 0xea41d683c317c6 0x6141c5838d077e 0x20bc41188390ff2 0x133c2ee85790c2e)) (q (w 0x19ac5b58d288173 0x2f4c2ab8bad03be 0x185c1c583bf17da 0x172c2e484cf0af2) (w 0x17246cb8d950172 0xcc6c541858172 0x77c69485250a02 0x17742bc861717a6)))) (q (q (q (w 0x72a3fcc0b9099e 0x149428080331692 0x17742bc88231a52 0x1bca472c0b9099e) (w 0x140460480330496 0x2eec38b49d58bba 0xe5c41589690fee 0x207452e8229104a)) (q (w 0xf4c41488e5038a 0x208c1ca8d210ff2 0x172c2e48579105e 0x133c30b85bb0172) (w 0x58c4ea47f98bba 0x15ca4b4c4cf0af2 0x23945b5854f0cd6 0xefc29189691a52))) (q (q (w 0x6142dd87f90716 0x17742bc86170b96 0x61641d80b9099e 0x43c3928baf0fa1) (w 0x281430489b91056 0x98c133881b0f62 0x16dc2bc8cd30482 0x185c26785b50802)) (q (w 0x147441a86590bba 0x36541c883de84cf 0x185c2da85791896 0xbda304c4cf0bba) (w 0x34a43048249038a 0x2dcc292851d04ce 0x1bcc1d680290062 0x365c06288271386))))) (q (q (q (q (w 0x20ec0c285b50b6e 0x17742bc86171046 0xec2014c0b9099e 0x304430684450a46) (w 0x6143368d98830b 0x208c2da82891982 0x20941cb85dd105e 0x155c690800d000a)) (q (w 0xffc41a85790a9e 0x185c05c8029038e 0x1c344154185899e 0xf0c05087b3041e) (w 0x6142e48395077a 0xffc02c81e3106a 0x71c2ab854f1a42 0x208c1208b3f1a52))) (q (q (w 0x1744128397105e 0x15e430b80b90052 0x19ac21d4267899e 0xefc2918c350c7a) (w 0x155c6908063072a 0x17242e5824f1692 0x15e430b882f1046 0x3400284cf0bba)) (q (w 0xa2613380b90052 0x6cc5a48b4f1039 0x27042ac8d211ade 0x35c42b9882b103e) (w 0x1ec432a866b0cda 0x8a41338289030a 0x133c2bc86171046 0x2e401480051076)))) (q (q (q (w 0x269c5008448830b 0x2a0452e819d0342 0x77c0e480571a52 0x99e0b888250366) (w 0x34841ca83a917d9 0x15e441788230aae 0x185c0c288e70b76 0x99a144c5dd099e)) (q (w 0x2f4c02e8397138e 0x34a4292850100ca 0x172c0148289038e 0x2e430b81850b6e) (w 0x99e2bc85dd099e 0x19ac1ca8a7716d5 0x14040ce82670ace 0x71c5e98d290a4a))) (q (q (w 0x239c2e5828900ca 0x2e401481850b6e 0x15e430b882f1046 0xe52014c4cf0bba) (w 0x2eb205cc5670a3e 0x61605c85310716 0x9042db88e70b96 0x71c5e98cf51a52)) (q (w 0x20bc411800500ca 0x177428381a30c2e 0xa44c184cf0af2 0x177466981ca84cf) (w 0x17746b385b68513 0xbdc2e6818485ef 0x77c2a28d290512 0x68c30b882f1046))))))) (q (q (q (q (q (q (w 0x133c2bc85dd0a0e 0x61613380291306 0x80c10480cf0cf5 0x1b940fb82850502) (w 0xb8c2f98795144a 0x206c0e58d2f0556 0x5c44168817030e 0x72a067c8390366)) (q (w 0x1b321d6c2970686 0xf9c4128449095e 0x208c28f839507c6 0x43c3e843b1905e) (w 0xec441a89a5019e 0x34bc01580271052 0x260c284859d19ea 0x6145e881b302e2))) (q (q (w 0x195c13985bd04aa 0x326c1d688391076 0x208c41785cd170e 0xa2417b826904da) (w 0xa4283826702d2 0x185c26785790bba 0x33d42a08296819f 0x174c003851d0c0a)) (q (w 0x33c21185b10832 0xa42838c9b1306 0x99c26785790bba 0x1eec37942739046) (w 0x1cca17bc0c50513 0x9c2438449144a 0x20ac3798d650056 0x20a413984af082e)))) (q (q (q (w 0x148c1ca83e3104a 0xbdc2db88e70ba6 0x5c441788230802 0x2f441e982670366) (w 0x29740ee8617030a 0x68c0678d29038a 0x133c2bc85dd0a0e 0x33d20c2c0291306)) (q (w 0x141c14480070496 0x6142dd42738bba 0x33c69481c504e6 0x141c0d1861704ce) (w 0x260c26785790bba 0x83c3c940cf8052 0x17405087b31a4a 0x260c284827314ba))) (q (q (w 0x1774014850702e2 0x133c067854f0ab2 0x1ae20c2c5790c2e 0x12c0e082a10552) (w 0x1b940fb81fb0502 0x83c2c1877b144a 0x33d401580a10f66 0xb8c124881b1a5e)) (q (w 0x174c2db8229030a 0x14c41c683c7079e 0x14cc41688171072 0x141c0d181710a12) (w 0x156401489830bba 0x5a441d88350cb2 0x15cc0f481e3039e 0x133c067854f1a42))))) (q (q (q (q (w 0x2a220c2c5790c2e 0x10042ab83d31a5e 0x17742e485b51052 0xa44c18523072a) (w 0x185c2bc80cf1a42 0x99e411882f099e 0x99c1248d911039 0x239c20f89c31052)) (q (w 0x19640c28523072a 0x260c4178823106a 0x34842a785dd0052 0x185c067855707a6) (w 0x61641d84cf0af2 0x105441489c31b1d 0x195c12185b5103a 0x20e469488e70b9a))) (q (q (w 0x61428e83ff0172 0x68c41788231076 0xa44c185dd0a0e 0x153c2ac855707a6) (w 0x15e430b84cf019e 0x116c30988388053 0xb1c61f40b988ae 0x24dc3308964819f)) (q (w 0x284445b418594a6 0xa945bb426795ee 0x266c31942738cd2 0x4846354289898e) (w 0xc8c59a42f7866a 0xec61638c98875b 0xf0e22d84610fc9 0xf0c3f9845d1269)))) (q (q (q (w 0x241423687e08893 0x16c406282528a3f 0x147c489452384d2 0xf5c4ad45418892) (w 0x17361e780a08a8b 0xa6414a80bd04a5 0x20e4236882a8bbb 0x182640f87d10cda)) (q (w 0x179c41c845b104d 0x2ff43fb46b98bb6 0x1e5607988268f27 0x1ec610f82191a51) (w 0x34dc3078425188d 0x185c17a47bb8c26 0x177417882948ff3 0x208e69786450c7e))) (q (q (w 0x34da472c5d50b75 0x184c2a049698a52 0x267c4c4499b88ae 0x18f431b8b5c934b) (w 0xd9c31e8370934f 0x87c10c8cb886cf 0x275602c807286e3 0x13524fdc9bb19b9)) (q (w 0x137c3ba44d58702 0x134e26f84d28eeb 0x2f4a500c37f1935 0x186c5fa4a058c2e) (w 0x294e30b8cbe9423 0x336a544c5771715 0x19b41d84af7858a 0xf0e1e1851e8763)))))) (q (q (q (q (q (w 0x2e6a28fc5db1701 0x19bc5db4b358bca 0x1dae337876a967f 0x306a20fc5d5083d) (w 0x19746104b418cda 0x2e062588b82969f 0x31b2568c65915a1 0x4c42d4b838c32)) (q (w 0x2e2e30c8cd290b7 0x2b2a5cdc65718b9 0x12b463c4acb8cb2 0x2e562ed8b94895b) (w 0x1eb25d6c6411ac5 0x12bc58f47ad89be 0x2ebe2588bbe963f 0x2c0a5c6c4b71719))) (q (q (w 0x12c44e24b03895e 0x27162578bee8963 0x2b5a5dbc5e11881 0x195c6584ad7871e) (w 0xab619582ac9777 0x33325dfc4b518c5 0x5441bc4bd18956 0xde633284c082a3)) (q (w 0x28825c3ca6b170d 0x18644344a218cb6 0x10461bb841090d3 0x1eba5dcc6651771) (w 0x179c43147af895e 0x1ba632c86e890c7 0x2e42571c61b15c5 0x19946804b91865a)))) (q (q (q (w 0x2fb653a8d6a97a7 0x26924b4c16312d1 0x195c58449a58cbe 0x2c860b58b209613) (w 0x26525b8c65916e1 0x12dc03c4bef8cca 0x2f0632f8bc080f3 0x2a4a5fac4731855)) (q (w 0x175c6284a938cba 0x2ece26d8bb297fb 0x2f7260dc4a5194d 0x136434a4bdd8cc2) (w 0x308626d8c948d2b 0x2faa557c32f155d 0xcac5864beb8656 0x52e0a58cfe8657))) (q (q (w 0x25da42fc4d910bd 0xcb41394977896a 0x1e4e332879284e7 0x1e2256dc65915b5) (w 0x19645ab47898c32 0x2d5e19a8d18961b 0x21e04380050111 0x15342a7806507bd)) (q (w 0x2cfe19f8b3e8113 0x2e2a42dc16f10b5 0x19b45ca4b8b8baa 0x1436332850c972b) (w 0x12c2615c65917ed 0xcec5df4337866e 0x2efe25483f08963 0x2f0a1bcc4a906f1))))) (q (q (q (q (w 0x199c5c84bc38cbe 0x25a633589689723 0x1c625f7c4a917dd 0x179c5fa4719895e) (w 0x306e3348c1a97eb 0xcaa5f5c65d17d5 0x19644da432b8cba 0x300e3348c02936b)) (q (w 0x129c1ce807b07e5 0x210e44f8842986b 0x227e47385d30b6d 0x13ba620c31b1525) (w 0x18bc4f54c47898e 0xaf41b449eb8c62 0x2a0e1eb8a8298a3 0xf7a62ec39d09e1))) (q (q (w 0x123c6684c6387c6 0xe4c271808898d7 0x63263cc4df18db 0x1652129c253000e) (w 0x254a64ac4e109c6 0xa5a64dc901073a 0x594132818d0bca 0x32c61d98452994f)) (q (w 0x2f6e318862f17b5 0x135265fc43d01f5 0x2f8c298454b8a96 0x142c4b24be38a02) (w 0x364c2a64cc192a6 0x7640e54ccd8a9e 0x33465208a0500ca 0xa5a669c2710c1d)))) (q (q (q (w 0x336e2ed860f04d2 0x33fe2a78d210ae5 0x2400780130e89 0x34f42834745928a) (w 0x245c25689049a03 0x16fc48a4d199266 0xf5c29f4d239222 0x123c30c8d5c9a7b)) (q (w 0x20ec19a881d1052 0x359e05d812e9ac7 0x1126b5caa917b5 0x11cc5ca4d8b879e) (w 0x19bc10c80ce9b1b 0x183c2128c309b1f 0x87c2948c070762 0xca46c2824910b6))) (q (q (w 0x176c163866f14ea 0x364652e8d2f1b1e 0x15d457f886b197d 0x120265fc6191aa6) (w 0x32fc3298a770882 0x109408285d10c32 0xdbc2ed83b10c1e 0x301c19082c70cde)) (q (w 0x364e19e87b0997f 0xa540178c4f197e 0x176c1638d91052e 0x36561948a5d1a5e) (w 0x2ec17d8d5505fd 0x11045944d55801a 0x3ec22184ff09aa 0x172c1b581051aaa)))))))) (q (q (q (q (q (q (q (w 0x6342bb8d950642 0xec43078cbf043e 0xa5c14a802f189e 0x176c1638d8f1b22) (w 0x34bc52e866f0652 0x364619e86f2997f 0x5a45398a8d05fd 0x35ec3674a8d8642)) (q (w 0x88c0a2836a9af7 0x34bc15e866f06d2 0x36561948a5d0642 0x209c204845b16cd) (w 0x20dc41c88291056 0x1ca45958a7d067a 0x3654079810104ea 0xbc0c685771b22))) (q (q (w 0xa5c14a80cd1aaa 0x36140b48165197e 0x19bc52e832106d6 0x40669782bd0652) (w 0x1c05d818d0525 0x20ac63588269b2b 0x20dc41d88391052 0x1846ca812e98d7)) (q (w 0x18fc2f28a7305fe 0xc8415e8d850202 0x34bc52e832902ca 0x123c14e8c5e8203) (w 0x20ac1b48aa908da 0x20ec3e888391052 0xca419e87b1106e 0x1ec60808cbf0cde)))) (q (q (q (w 0x2ec00982c3052d 0x36160e281c9025e 0x1fdc415846d13d5 0xcf441d87d11072) (w 0x3cc25c4d958ab2 0x68c2ca8d951b2f 0xd6414b8295176e 0x361417e830506ba)) (q (w 0x2cac44f84df099e 0x19bc19482490bc2 0x186c0808cbf1a5e 0x27a26c2c57514ba) (w 0x4046c94d9581e6 0x3c0098d909b27 0x178414a4d998012 0x2c6c3e84d9b8492))) (q (q (w 0x2aa45ed846d0d72 0x1fdc4158d9b106e 0x60419e883b1072 0x34bc52e83291b22) (w 0x116c3ca87d09b23 0x20dc5548bdb08da 0x20ec41c87f71056 0xa646cec33d0f2b)) (q (w 0x35a26cfcd2f0652 0xcf4414882b13da 0x367c0d185950ab2 0x29f42ba86310c5e) (w 0x20dc204868a9ad3 0x15641e9883b1052 0x153c2ab833d104e 0x18bc6b484d30bce))))) (q (q (q (q (w 0x297430d8d2f0c62 0x2cca269ca7d0aea 0x34bc0e484d31b0a 0xca41b48305197e) (w 0x325452e8c3f1b32 0x40433785751b26 0x68c2a1859489a7 0x227c6c28d9b1706)) (q (w 0x3644123861b0bc2 0x325461f8d9909a6 0xda418281010aea 0x32fc6c983290cde) (w 0x34ba345ca5d1a5e 0x1ae46b54d699b3a 0x20ec3fb882b106e 0x1a2c6b48297067a))) (q (q (w 0x36642698d91048e 0xca41b48c3f060a 0x40465f8d2f14ba 0x19bc2ba8d93192a) (w 0x36646c28a1089a7 0x33f41ac82c30f62 0x29740808d2f09a6 0x19bc2ba8d93192a)) (q (w 0x2cfc1618d9889a7 0x15d464a84d306de 0x34bc52e866f0652 0x34a2269cd930202) (w 0x2cfc161868b867a 0x2974337832906de 0x35a66c981011a5e 0x34c26b5c61905f9)))) (q (q (q (w 0x1d9429f4d858492 0x10040898b308ecb 0x9242f085b905fe 0x18bc62f85bd0f62) (w 0x35946978a5d0652 0x20e4415846d1052 0x20ac6b187d1197e 0x33f41ac833d0fa2)) (q (w 0x1ec66b48cbf053a 0x19bc3d88c3f0d15 0x1a2e6c9810114ba 0x186469b81a31045) (w 0x13423d8c1630c82 0x366c411c89f0306 0x2b32598c2490bc2 0x8a4245853f0226))) (q (q (w 0x298c41285a507ae 0x18c419481831062 0x168a566c8371066 0x20c44138a630812) (w 0x2b346cf85e50bce 0x1e6c503875f0efa 0x2cc441b8aa90c52 0x20a441d87f70926)) (q (w 0xda418287b1067a 0x18bc269868b0586 0x34bc52e866f0652 0x4066c98101197e) (w 0x317a269c45b1055 0x142c2c445a397e6 0x2edc0ce8d9a8d17 0x3c00981588f63)))))) (q (q (q (q (q (w 0x216a566c4df0012 0x4c0a94bf3847e 0x32fe0b7800f18bf 0x359640984931249) (w 0x4ba6b4caa9106d 0x364666b830100c6 0x2b8a6c9c50b0be5 0x2b8e1c0837d070e)) (q (w 0x45608b81150cfd 0x3666317820f0b0d 0x34a46cecbf31519 0x18d46cfc21d042e) (w 0x1ecc0a1836b06ce 0xc1418d881f1b32 0x1ce453c8a2d1596 0x207469783290e7a))) (q (q (w 0x14cc67e882f066a 0x20bc6cf4d998ab6 0x18c431784c09b3f 0x114a6cccd991b43) (w 0x116c2ab882714ce 0x19b4508883900c6 0x18e431d84570c36 0x1ae419a881d14b6)) (q (w 0x33fc0c18ab694cf 0x368e124861b17e6 0x19b441384d31071 0x115c0198a5b08a6) (w 0x299c6d140338c76 0x18e401986f30392 0x33f435c80eb105e 0xa4419a881d0492)))) (q (q (q (w 0x1eb42a640339a5e 0x30fc50881e300c6 0x20bc6d18a5b0c36 0x20740e48d2f0492) (w 0x15841c144d3866a 0x2dc4182844f0ab2 0x11a42858369104e 0x2aa40ce845b08c6)) (q (w 0x20c45be818d1072 0x134c326857914b6 0x33f44178329000a 0x8fc11486b908ae) (w 0xcd440e8249106e 0x20cc0198d2f0522 0x31da1c1c7d10afa 0x20e43c981ff0a16))) (q (q (w 0x2fcc4188b7d187e 0x1bcc58d818714b6 0xca431780330706 0x20cc2be882f0c62) (w 0x1f4467e86b901d6 0x2074697823f0492 0x1c9421b4033866a 0x169c4188785073a)) (q (w 0x20a425c84091822 0x18c419486110b7a 0x209419a881d0c36 0x296a1c1c827106e) (w 0x20e41c187858cda 0x334079882708b6 0x8a412480330532 0x34bc35c84570652))))) (q (q (q (q (w 0x20cc19a881d19fa 0xce41587d11b32 0x68c1388bb716f9 0x1e1405c86111822) (w 0x72441c82fd0972 0x3bc41386f308b6 0xcc14b82951b2a 0xca422b86b901d6)) (q (w 0x15f467e882f1a5e 0x1f446cc88330c36 0xce19a881d1056 0x102441b85e10b71) (w 0x1a5c07340b98802 0x14408f80230cea 0x32ec5b38431090e 0x12fc39b8a070e3a))) (q (q (w 0xbf2073c62f0c62 0x1e24182812f0392 0x16f42f08bdb01d6 0x100420480b9106e) (w 0x205c410827701ce 0x209c19a881d0c36 0x34bc3e88cfd1b2a 0x12fc39c8a2d0652)) (q (w 0x35a205cc62f0c62 0x20a2073c5e10bb6 0x1f446cc88330172 0x47e13c88388173) (w 0x18bc52d866d0976 0x20b440b88210c62 0x34bc05c8249106e 0x2df21c1c335103a)))) (q (q (q (w 0x176c0778299030e 0x2df42bc84d28d2f 0x207411f8249105e 0x134e69785db066a) (w 0x3cc41384ad1051 0x1bcc2698299019a 0x1c7441c85db0d2e 0xe0c25f873704f2)) (q (w 0x92411f8247106e 0x366441980330172 0x18c4194862f0afa 0x20bc19a881d1a5e) (w 0x20ac41688171042 0x2f6a019c7d119fa 0x2e669786b901ce 0x20d41c1c10114b5))) (q (q (w 0x19cc56840338066 0xcc3fb44d39596 0x154c61385548067 0x85c10e8bf28ce7) (w 0x182413c84be8d2f 0x18bc60383691072 0x208469786310652 0x20d41a2882d102e)) (q (w 0xe6c21a47858202 0x170439b8bb30e3a 0x2f6c25f89eb0806 0x209c418845d16ce) (w 0x33407b87950a4a 0x60401d82990362 0xc8c05c8bf3031e 0x18bc34b8785060a))))))) (q (q (q (q (q (q (w 0x208441786310652 0x40441a80fd102e 0x20746978249106e 0xcc41587f7066a) (w 0x19b45cd88388737 0x1c761b3836f060a 0x2e6c3148c491071 0x18bc182835f0172)) (q (w 0x1824336811e86bf 0x142438e835f06d6 0x1ce453c8a2d0b12 0x5146d0820f0e7a) (w 0x18bc3fb839b0f66 0x20b440b88210652 0xd1401980fd1056 0x20dc52d8101106a))) (q (q (w 0xcd440e8d2f0492 0xa741638d5c823f 0x20746978249023e 0x296c019882b066a) (w 0xe6e09782fa823f 0x2416181810529 0xc1419083230172 0x34bc19487f70736)) (q (w 0x1bcc4178335103a 0x296c41586f3023e 0xc040318672823f 0x161c41985590c36) (w 0x368439e8a7915a2 0x34bc194862f0492 0x40441a8335103a 0x2d84412439b83fe)))) (q (q (q (w 0x44c30d88291066 0xca41cd82fb05fa 0x1fdc52d8335103a 0xd7a1cdc82b023e) (w 0x368441b8739145a 0x34a40ce81a91b36 0xe6c190832306ae 0x207469783290fee)) (q (w 0xd7e52d882b066a 0x31645ed831f1841 0x1cf4304883914f2 0x3684107836f1abe) (w 0x208419487b3028a 0x20d41a280fd102e 0xcc41587f70202 0x34a4161818f060a))) (q (q (w 0xcd440e83230642 0x2cca1cdcd2f14b6 0x20cc41b855300c6 0x2f6c2ac855b1552) (w 0x18e4304866d13d6 0xcd440e8d2f0c6a 0x1c760808835068a 0xa40f884c51ae5)) (q (w 0x145418f82490b6e 0x30843a58a79106e 0x1cdc39e82790b7a 0x18bc23684bf17b6) (w 0x205c4108d2f0c62 0x63c18280b9105a 0x186c19183211a52 0x40441a855b1066))))) (q (q (q (q (w 0x7c619a881d14b6 0x3ec2aa83dd08ed 0x14946cd8299156e 0x14308860f0346) (w 0x4da18fc61b0022 0x1a7c063869100da 0x11943d18bb3168a 0x16f45ed862908d6)) (q (w 0x20cc0f88839063e 0x15642ad85610ac6 0x208441783290c5e 0x40441a882d102e) (w 0xb0c0c780b9008e 0x207419183211a52 0xc1438e8d2f066a 0x2092036c0fd14b6))) (q (q (w 0x18ac3d089f506f2 0xc141cd808d00da 0x296c08088350c5e 0x20ac3fb835f023e) (w 0x9246b5406d8066 0x12fc13c8837018f 0x1b4603883908da 0x18c4194862f0fee)) (q (w 0x208419a881d1a5e 0xcc415882d102e 0xd7c52d8101106a 0xa741638d6280db) (w 0xbec31f80bb052e 0x2074697824719ae 0x2d9a08fc329066a 0x209c181845d12fa)))) (q (q (q (w 0xa5c06680f50176 0xc8c05c8d290586 0x1fdc08f83050642 0x34bc194806d048e) (w 0xcc4158335103a 0x19b45be406d94b6 0x7c42de88390b72 0x209c22e89eb17b6)) (q (w 0xa5407a80bf0306 0x34a416180b9052e 0xbcc19083230fee 0x4044178329060a) (w 0x2074697824714b6 0x11b42d140b9866a 0xa7416388391aba 0x47e6978329052e))) (q (q (w 0x17842ed85e718d5 0x44c06180bb023e 0xcc415832905fe 0xcd440e8d2f048e) (w 0x33c14e8d62823f 0x186c0e681d9187e 0x3405c811f0c6a 0x20ac19a881d1a5e)) (q (w 0x2e60368a5b0066 0x18bc2368bd91785 0x2b6c1bc40cf8c62 0x127c1f6882508ee) (w 0x4403280570136 0x7342b780fb044e 0xa540ec802f033a 0xb1c603836b052e)))))) (q (q (q (q (q (w 0x34bc19480cf1072 0xcc07e882b105e 0xbcc31f86350172 0x186441b806d05f2) (w 0x207430d88330ab6 0x296c0808835066a 0x13146c2883680af 0x1d7c516853b1786)) (q (w 0x207469787370e72 0x1962ad8839066a 0x2fcc4d381870529 0x141c418409b8c6e) (w 0x2aa42d28989098a 0xa6441b82290062 0x26c0c08d9b052a 0xca40e481c50de6))) (q (q (w 0x20bc19a881d1a5e 0x18e431b8101106a 0x47e52d866d1072 0x189441b84c5172d) (w 0x20cc2ad80cf0a76 0x1df45168981023e 0x1cdc39c873b0ebe 0x182433684bf1072)) (q (w 0x34bc318862f0c6e 0xd1407e8335103a 0x6cc52d8101106a 0xc144f68aca823f) (w 0x22bc694819d06d2 0xca43178295151a 0xcd440e8d2f0c62 0x47c52d8101106a)))) (q (q (q (w 0xcc03680b900ae 0xec209bc8331056 0x1ecc0d48c5908ae 0x7646cf883917e6) (w 0xbbc41b8369019e 0x207469783290492 0x20cc2ad882f066a 0x20e20f8c101106a)) (q (w 0x17842ed8837019e 0x34bc41981f1026e 0x47c52d8101106a 0xcc03680b900ae) (w 0x1e444c440cf9056 0x39c4188839097e 0x18bc2f285db0d72 0xa5a073cd2f0c62))) (q (q (w 0x47e1248d9b005e 0xbc0c08bf3052d 0x117452c8b66826f 0xa6406680f7104e) (w 0x1bcc08f8837026e 0xca406781c9038a 0x20bc19a881d1a5e 0xcc03680b901ce)) (q (w 0x20ac52d8101106a 0x12fc03288328173 0x20e4694846d038a 0x2e415e82c70586) (w 0x1b40d9805701ce 0x18bc52d8101106a 0xcd440e8d2f0c62 0x1602019c0331056))))) (q (q (q (w 0x1a045ff405794f2 0x20ec6b7803280cb 0x126441540339056 0x2c00886f280db) (w 0xf1c1e286128173 0x92411f85d0819f 0x33fc0f1854e81cf 0x9e610787b283e3)) (q (w 0x2fca179c0f513d1 0x179414b82990306 0xbee3b78ad085f3 0x2e6a18fc1831a01) (w 0x18a21afc6570f3a 0x1e6c1cdc4891732 0xfb64dc898f0e62 0x14a4232cc930761))) (q (q (w 0x271c0198c0488d7 0x1fdc41d84990cb6 0x263c5d1449f9056 0x15be01488328aab) (w 0x168e320863f1915 0x2b32304c2330505 0x1cfa318c2c10596 0x1a461a1861918aa)) (q (w 0x1a7e4dc871507e9 0x1f5235bc6170d6d 0x243f4800f0026 0x21ac2dc46b98fd2) (w 0x243b6471d8c32 0x1cee49e8013001e 0x1db6009800902a9 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(20,133606435250206),(21,9076870067985174356103),(22,8781713157805590528043),(25,516126),(32,7822338328240803946633),(41,128451098641342737766514699),(43,1914100217960824936),(46,9224444022773874024587),(50,170157800778040556971716553478144728039458),(52,16616688715103144019930474951534026758),(53,13651113095330943262770),(54,68725718106141),(60,2914918864105475620881),(67,1179791),(68,9224444023324234498252),(77,5213143826227269775101199046213767),(91,14228545685),(92,13087424542),(99,8965973407118686347434),(100,1703885830509216127492984450138118),(103,9445854497300463296696),(115,1103498469489172659),(117,9076640358562769608851),(128,16174817343),(138,123615100178952994481725446),(143,74357903879706262973636743),(155,4990037320587101400437779282059399),(165,255045873673483131460744527882),(168,29922832695026112912244742),(169,873790146729820294),(170,873792345753075846),(171,873796743799586950),(172,124804368777350),(174,14905419600110310195234),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(187,13208413748962376736809),(191,10847144912192706764806),(194,2031745),(196,100066833784966),(197,126456052383911),(198,126455112851590),(224,10994736881380184383498),(229,102266125508746),(230,128654404575370),(248,75566719235055623102406826),(284,11289668611578937106450),(285,11289920813158069854226),(286,11289920815357093109778),(290,75566940623010502354051219),(295,837769598330101906),(296,1089971177462849682),(297,73148498426727470214742183),(304,4237315833064303522959802078134545244209348674),(307,1572993),(313,3579091724402445123609),(316,79172420902942),(324,316947410622438425180156444710),(327,75264598474127207284064472),(342,11806492703664504217625),(377,7932955736791659724947),(378,633900867165418175694641053878),(379,38689094629935189449990173),(380,571997213932168743173653627030),(381,1855551773537558576),(399,609138438938087858915889193094),(405,4612109392530448465962),(409,11585118260682304167978),(411,1288079525166702606),(431,37783396492988639789695036),(435,869298094524989600),(440,8892199938323725557814),(444,1585329197751697487),(449,1974335),(461,34714522255851535716016129114319134854796508889114),(465,12027664488512367419398),(466,2068998919981883390543564107759622),(467,12027736550504451858438),(470,9224241334398806737050),(472,1121523865061171383),(473,126457260597382),(481,117657945710681),(486,977373487780929670),(495,13691871370),(498,1630362445917470779),(502,2787928028044289053966714838805934705851465754),(511,9224457533572756381866),(515,1612413468148555814),(519,12470404365078758055954),(520,282280555275775397087943393298),(521,12470512453668838203410),(524,117661972979858),(525,133055135768722),(527,9224493566767822201045),(541,5071196684071531843221825726529690),(548,136349643120727),(554,74357424408490929508499590),(562,5192913427032258923279994532061364),(565,42540346794248265431551108533418623145),(568,9777224747619054845986),(570,8412692696941886718105),(571,9187505488733838868674),(572,3481903),(575,9187505488733100589209),(591,30),(592,3023201),(598,12618090910408166268950),(600,1288077325875011598),(612,194620672491619),(613,194621209362531),(614,194621209395299),(616,15705358563),(617,4612194984015327363120),(618,16242262243),(622,13724918087124272185396),(646,13577312604388663763017),(652,13282160193960348811304),(653,13282196226605859799080),(655,9224493566766748197045),(657,134704335896755),(662,1080992019110232232),(663,5192910949640875522083311016345768),(664,1117024664621220008),(672,136353804386393),(674,1053910488633172043),(677,138004951490731),(680,8781713157805858963626),(682,38690238436155800974508092),(690,2271899778577775247328590166507564),(695,133606165790750),(696,130307833036972),(697,131957301805228),(710,15906709713),(721,9261387053816065310918),(739,7121294494496553648182),(742,70427603743407104456769676),(743,77380440041889244422537397),(744,134706416484532),(745,136355885252788),(750,609139646351094299023111520422),(753,8523395679932774801543),(772,93695994050526330485137430),(783,871548477895348381176258347096),(784,777464127920110809494598336554),(792,1121521114201645228),(793,233105055793214),(817,16644571265),(824,14351864145614343323654),(825,9224462037722743783594),(826,14499438098204019736582),(827,14647012050793696149510),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(831,15089733908562725388294),(832,15089887040847405711394),(833,3449143),(834,1094503917571219657),(835,1292567181137330190),(836,3547451),(837,13577380165530571038768),(838,117112015749264),(839,14499591230488700059682),(840,609139949910719279037230235802),(841,3481873),(842,2535600816102142132265419658395682),(843,68915893003520062491336849),(846,3416349),(847,38689094571379048176926734),(848,10589007627788848300124),(852,4722789864669488341018),(853,15975560463057412153358),(854,14647165183078376472610),(855,14794739135668052885538),(856,237503102304318),(857,3187043),(858,3186983),(859,77380218644942008853446839),(860,810742502202212376),(862,3350823),(863,3318099),(866,3350827),(867,412463770937166564409070143658697628573710),(870,166584602312766),(872,38689094494810157191938090),(874,9445827469656861687998),(877,3350835),(879,18740379571081232725098518),(882,3547447),(884,37783101309053561691414554),(885,2580783),(886,3039547),(888,13872496542762679066649),(889,80273610948638),(892,1360165706708418602),(894,3547457),(895,14942313105852063088706),(896,282282369181081207639739269186),(897,1035908187906162790),(898,8929034874177625145458),(899,1010196855158188369478356107330),(902,41543202663664419171143770981282660400),(903,2842959),(904,2810191),(905,3481935),(906,3514703),(908,38689574245281106435366974),(909,1080944184179867760),(910,609140252769575154231828430995),(911,2842967),(912,3449175),(914,3514711),(916,1103504516803109003),(917,8892402629997260972201),(918,2842911),(920,3514715),(922,80273610948636),(925,1053941280395296874),(927,75566940623010503427842231),(928,173181672079422),(930,1116991675178483832),(933,3383655),(935,3449191),(936,197370927890494),(941,13318999627365622546498),(943,3383659),(944,3416427),(946,1562807901146923050),(949,9224457531373464854711),(950,68915929865476964667949194),(952,14020628948305098670140),(953,309521583996834513706558095408),(954,16712130787),(955,125903880405126),(956,9445854497302812229801),(959,3039591),(960,3449203),(966,316950432457200961457880498224),(969,12987070839973862948894),(971,10551974509357457203214),(972,11585118287070851473434),(974,209465555796030),(975,27808651491856697866313753),(978,4722789856972907184176),(979,105565801316521),(980,38690238436163497690366014),(981,230906032537662),(983,316947410474810426097557692478),(984,73450729899649374644265137),(986,563003285842673695),(988,105562780868657),(989,2854834347528022537257920719341585916918890668),(996,131951059542065),(1002,684627416971264024),(1006,9445602264933125718176),(1020,77380440032896890051510454),(1024,10588710354475488264218),(1036,94905288935628472513347613),(1041,41543405515000276848358277720684437671),(1055,10551974489564368805902),(1057,837768498281513018),(1059,864790096045736000),(1060,837771247530205330),(1062,80273610948686),(1064,963869287847886934),(1066,80273610948698),(1068,80273610948704),(1069,1026919683100868776),(1071,2454431560583041301546289728946210),(1073,69521167583577419113742470),(1075,9076834028190623522963),(1076,73451062139201084953149578),(1077,9224425995178809450643),(1079,98967590600828),(1083,819735405792378934),(1089,1657386792527921249),(1097,2028448957264014187371642338213922),(1103,75567014418993997520732338),(1111,77380476696670666726195373),(1129,3121499),(1132,176480206962750),(1133,38690238422652149052194864),(1135,17780331217934466262879277735416643598),(1137,11326598117525976858630),(1138,9224493566767822160050),(1139,9224480055968940073138),(1188,77380440028378443594170535),(1192,1117019161626460249),(1203,79172421287985),(1204,9187564047075141615785),(1205,196819561537603),(1206,196819561537571),(1207,1026940026280878283),(1208,3383583),(1209,2629919),(1210,11843233067773446012950),(1211,26599578080276728162492430),(1212,1117019159009239136),(1213,316941062212147251711515475982),(1215,128101762514974),(1216,3449209),(1217,1094503917638443206),(1218,3383599),(1219,36574175471427285135327257),(1221,2892063),(1222,13023824688490857283598),(1223,227057741840446),(1224,38690090862203211029659704),(1225,9445602264932789231673),(1226,4722803383716721393726),(1227,576514084926324798),(1228,3481959),(1229,77380329298373305923993689),(1230,9076653868811560493206),(1231,207266532540478),(1232,15200693644017212915768),(1233,1445689568467959822),(1234,36574286196931022201487422),(1235,9482662382968356880552),(1236,4612194984016132948030),(1237,74357903879704613638840467),(1238,3547423),(1239,11142297325370740178986),(1240,9224227823598648664107),(1241,74357903879706262973636758),(1242,37783101309037069017153550),(1243,11806492730053186011192),(1244,235304079048766),(1245,157788509290558),(1246,2482463),(1247,9076653869361650884631),(1248,12886392895),(1249,1753183),(1250,103367400792108542938767439),(1251,95),(1252,11142315339769518096398),(1253,11142671148878353645582),(1254,8965991420966902775942),(1255,282280554095039643588122443794),(1256,11437526296992653131814),(1257,232756606401022289577106423822),(1258,112163810541709),(1259,14020088512500382261301),(1260,1130536013192077488),(1261,1657391190910009385),(1262,633898146676441622812617474182),(1263,11179150281119902154766),(1264,837771247731761298),(1265,316932297389292601655242932250),(1266,77380440041898040649777305),(1267,316941062212165266110024957966),(1268,7932955736791659724950),(1271,963850593868234838),(1272,1292603468309839964),(1273,11806492703664571375664),(1274,3514721),(1275,2892097),(1276,1445725855640436828),(1277,38689094625415644018089998),(1278,38689426680333516788973582),(1279,77380144655278989221634208),(1280,116009685147786),(1281,3121473),(1282,1094504467595583690),(1283,3383643),(1284,2892123),(1285,2842939),(1286,3416379),(1287,2580767),(1288,1058452027854921882),(1289,11585361456711785209882),(1290,10588710352276196474902),(1291,2810143),(1292,232759326963731768409197854742),(1293,77380476921880338063147198),(1294,28411823044005510452027406),(1295,77380144857965164930662604),(1296,37782916796576828725092408),(1297,4722789855322700038158),(1298,3547439),(1299,1544768760270077966),(1300,9150548936445525671993),(1301,2892119),(1302,3416445),(1303,3514655),(1304,77380440041904637719543961),(1305,9224480055969141506226),(1306,1116998272918749241),(1307,1932114615396450396),(1308,9224227824150620029067),(1309,309514329740854961845161033757),(1310,105565330866239),(1311,18136064257745605194104854),(1312,1094504467595583658),(1313,3383631),(1314,2892111),(1315,38689205319407381053489166),(1316,3416411),(1317,1121524408642306150),(1318,2744607),(1319,2914900849706966138897),(1320,1288079525166702614),(1321,1094503917571219669),(1322,16644055070),(1323,16644964481),(1325,1572927),(1326,1523775),(1327,4362575931),(1328,13208413754460270542886),(1329,1089999759597133854),(1330,1053905541636317280),(1332,6442704923),(1333,1126035163082170578),(1334,3468204079532310970382),(1335,1130538209128112274),(1336,4722789855321559056398),(1337,9224241334399477915818),(1338,1153058410315161784),(1339,9445818464105934692528),(1340,3481969),(1341,67962582286409492337425954336621699086),(1342,93),(1343,9224444022772263788717),(1344,131957301846188),(1345,2596457946922180315549132560752669),(1346,6442590223),(1347,11179006164283834056730),(1348,1121528814205984976),(1349,6494024117452704669832),(1350,619040748924436592453989343410),(1351,9445818464106941120621),(1352,126456253825191),(1353,37783211921949166332772408),(1354,126456051744807),(1355,103916332589228),(1356,15200693644016407478328),(1357,9224227823600730022042),(1358,15200693613227263098936),(1359,1400653571791568910),(1360,2332724719933924086383570313297926),(1361,2028404384168011861222355525255174),(1362,264949393987766173110248816646),(1363,1612345298024710199),(1364,136347294523422),(1365,3416435),(1366,11142315339769518014478),(1367,4722659249833994698766),(1368,1116976274834137143),(1369,633883637795511625313502494892),(1370,11142297325370740129806),(1371,16242229475),(1372,619027449891708434967584759859),(1373,75566645434563577821487243),(1374,9224444022773874122891),(1375,14020592919508079771708),(1376,12507342870528068485154),(1377,3481963),(1378,94904919870141509616984090),(1379,2974007),(1380,15975159623998677336106),(1381,14020088508102268911676),(1382,124806650757288),(1383,9150449786876590481433),(1384,1657393389933256752),(1385,5192905995159823431473937142145088),(1386,8412692695292619317442),(1387,9187586567272771813577),(1388,113643749955257344492765209),(1390,9445854497300932919401),(1391,5192913427032332746305430307406024),(1392,1914089222441615402),(1393,1080994768224805051),(1394,609136019573621941037096419462),(1395,9187573055923462799573),(1396,16616688732438838669006218255830958086),(1397,77380440041903539349029076),(1398,1094477526070509718),(1399,75566829699320892081127578),(1400,74357904023836845151535251),(1401,9445602264933327020192),(1402,1076466426163077280),(1403,869296444452053046),(1404,1157528470878044299),(1405,2596388618048186536242780907454486),(1406,10551929457416385806361),(1407,1094498968359362743),(1408,936845488912662543),(1409,104576695564619044209549341),(1410,11621872138888931393550),(1411,1121530463808970968),(1412,37783396492988639521259576),(1413,38689094629935189986885658),(1414,42540346794240405310488505228536021040),(1415,4612122917624525439038),(1416,9076870067984033980582),(1417,26296350451642499535708185),(1418,11806479192865823457309),(1419,13356005721448725102666),(1420,77380440019383342121746608),(1421,9076653868810956382343),(1422,9445854496202495418552),(1423,104576031414278396255133725),(1424,5192893617573409715541315226566829),(1425,4827795386404672313381509469323434),(1426,9224475523229637058730),(1427,10551960980964509982742),(1428,77380329325406451110731959),(1429,9445827471305524863159),(1430,515043509127709532471063355532),(1431,12765709902292852490266),(1432,41543405507569914906256401267074433193),(1433,8966176068551893532811),(1434,8523395679382683443335),(1435,77378373754333814680977553),(1436,126455716831366),(1437,228707009282110),(1438,38690238350587407786033181),(1439,1085473625619144864),(1440,9187347847900856320153),(1441,316950433269051374728880283710),(1442,15052993570294320398402),(1443,15200693646216236204092),(1444,73450914385104509913620614),(1445,1508739963251113998),(1446,38689094494809606832078874),(1447,1441220604597854256),(1448,38689094494807957900247062),(1449,609136020754362200886062153922),(1450,5192915903819179486774791354597557),(1451,8782892482311267358370142206951466),(1452,15975159621249294188566),(1453,74357424264358697190727858),(1454,74357424264358697190703272),(1455,316941063171404971190765568031),(1457,13208413754460270772294),(1458,74355948493303753804660886),(1460,74356059205296692592451750),(1461,77380440005868694613459113),(1462,5234974747),(1463,75567051312482144939860149),(1464,4612208498113818460252),(1465,609138438975003871660595544258),(1466,609138438938087858917030248553),(1467,4722789856972907151408),(1468,1855553421731151964),(1469,94904034426425421198606367),(1470,42540346794248265394824277761535148199),(1471,14020628948305098539068),(1472,12765561280205473407007),(1473,8965973406567789445267),(1474,74355948497810652570984617),(1475,75567014418993997520994514),(1476,38689094494810157191938074),(1477,1121529913046163637),(1478,10551893428619366842385),(1479,1504311683257589774),(1480,1441214007528054809),(1481,9076653869361651925127),(1482,1121530462130938039),(1486,4722789855321559089174),(1487,10589007627788848169020),(1488,316950433268988321034756644893),(1490,4722789856972907184184),(1491,517286693199637728055689100903967705489437),(1492,1666430276203339858),(1493,9224444022773873745995),(1494,9261310487122358526118),(1495,12765709898993713274909),(1496,77380476912867640646025399),(1497,2535581007851665260734022372622370),(1498,633897842784590576046266646672),(1499,8966153550553824026792),(1500,13577366650333239771233),(1501,11806479223652350410805),(1502,77380144857965714686214317),(1503,1504255607157899278),(1504,13873608934620694192169),(1505,114852565094406983399596124),(1506,74357867130349248629604550),(1507,1085494518957662409),(1508,1666456668710273139),(1509,9187550532427432255689),(1510,9445818464107209760944),(1511,8892402627796627103889),(1512,235301998436383),(1513,37783101309056310470483994),(1514,74357461157846844609732758),(1515,1378133375638200343),(1518,299610809426589934044477620249),(1519,65289816507437976279761032),(1520,9224480055965718061155),(1521,614092617278964055144869986470),(1522,614092617463395456637170278578),(1523,316941969976585256241717264406),(1524,15200693613227263066160),(1525,563001634830377008),(1526,633900564823282805945486737575),(1527,4169401060405654708286),(1528,940873120095347681622732800057),(1529,8412557571359201657000),(1530,633900564269749864498915106969),(1531,13577380167729594302541),(1532,9445818461907851092169),(1533,1094477526137757862),(1534,633900564528080852622534967449),(1536,77380144655278989221560465),(1537,41377110001486067257503549450413916220),(1538,576514084926357566),(1539,9187347847901661814960),(1540,74357719601440902302056616),(1541,9445854497302811967577),(1542,3568467722285838189353734650862015277534003260),(1543,15975713604136642002992),(1544,77380476948898637292486846),(1545,75264524651118265860980930),(1546,609138438975003871660796985538),(1547,77380476935391137213694142),(1548,75567051312481046032531646),(1549,4612122917623384465456),(1550,9187586561773535764633),(1551,96718788498638895332155448),(1552,2535600817311215543840439949131810),(1553,5071201621322844979779662545051818),(1554,619043166665386350070759588010),(1556,38689906390261073732845630),(1557,1657393389933232205),(1558,9445854495651665469621),(1559,9076770979995400192083),(1560,134706416484541),(1561,609138438975003871661199663319),(1562,12322888965331752706065),(1563,86441664369585258934517785),(1564,2974049),(1565,9224466514930870706330),(1566,75567051312482143866151093),(1567,9445602263284059603117),(1568,37783211921949166332739613),(1569,9187573052624927908041),(1570,282282369181081190045405478946),(1571,13208386729564038815782),(1573,75566645434563579969224842),(1574,9039931532844889342146),(1575,1121528814004134022),(1576,77378373754336014643929264),(1577,75564874335441877667602579),(1579,9224475523229637058714),(1581,708130115585585138057613590542),(1582,13208337187767973437478),(1583,564559297457987292910505246854),(1584,247614002861602096447494873094),(1585,14027415690),(1586,282280554205729115229634494482),(1587,4103685607050573144770240365492100334479089772),(1588,77380439803184168843010208),(1590,1126030764498788578),(1591,75264524642109967832907929),(1592,9224480056519836844083),(1593,12885426191),(1594,9445854489054595588249),(1595,1589841044790116400),(1596,137454927306981),(1597,12802319643320634392602),(1598,93694961032856553415557145),(1599,9076653869361650884647),(1600,2974031),(1601,20771357884727134605769876034910633998),(1602,15975159623998677270554),(1603,15975159621799385546774),(1604,819746951604134034),(1606,77380440041898040716959913),(1607,9445602264933595545649),(1608,134706416525492),(1609,633900564823273794347313070260),(1610,1153054011731779760),(1611,104575551798932480008347677),(1612,9445854489604351525047),(1613,126452159406151),(1614,12482887707),(1615,1360181099871207438),(1616,9150404751430072582169),(1617,122105197404643204859756578),(1618,4612231007314721095705),(1619,470474343462647373064106590342),(1620,75566829915520065695465642),(1621,114852675792881974466011165),(1622,282280554095039643588122443803),(1623,96718788498638895332130869),(1624,609136020754362200885390655622),(1625,14315123796898967068706),(1626,122407096840658888262115334),(1627,14905419607257672720418),(1628,819754099772031030),(1630,1562800753046274062),(1631,8412526040113757872262),(1632,1117019159747502185),(1633,75566829699321442105467050),(1634,9224444022773874245770),(1635,1589822350810497038),(1636,77378373754325567739732113),(1637,77378373754336014509539481),(1638,75566645439072129009533100),(1639,70427603630808318149271692),(1640,8966180598543021457585),(1641,77380440041898038904946869),(1642,940873120095347690419899826265),(1643,9224227824150619963539),(1644,11585118287072999202845),(1645,633900564306530746712261566614),(1646,10551947471814895312910),(1647,2170465435547780526149606068936710),(1648,1950150452033486862),(1649,1896072624640639014),(1650,13651113095330338922551),(1651,35063091988392191936053318),(1652,38689795660237241277792270),(1653,114912589840528),(1654,105565801308337),(1655,873796744135131270),(1656,619044377546731985943639015570),(1657,16616688737389691836617105506075492358),(1658,74357719596934552016568454),(1659,8892402627796627103920),(1660,11142315339769518096422),(1661,18740564079055465978576910),(1663,75566719235055623102365866),(1665,837748703111888945),(1666,13651113095329265180727),(1667,1153056759906500728),(1668,1950092726733455398),(1669,93695994050526330485137446),(1670,9445818439364909662381),(1671,12483739711),(1672,11142189238979213443089),(1673,75566756115028022226534538),(1674,470474041341868429699888398482),(1675,2028404386283927206967234424619014),(1676,12618662935181344309270),(1677,126456051793959),(1678,75264709154593298808848550),(1679,114852675792886373922201660),(1680,9224444022773874532522),(1681,1089988765688963158),(1682,1179663),(1683,131953878499355),(1684,98967590600734),(1685,1855553422804975664),(1686,38689094494807406533615630),(1687,1491007),(1688,75567014418993997520773298),(1689,4722789855322297384974),(1690,4722789864669488341014),(1691,77380144857965164930400428),(1692,9224227823600260194458),(1693,12886425663),(1694,13355924648408021327914),(1695,6510321755),(1696,1116976276981882908),(1697,1116976276981891161),(1698,102260823253050),(1699,1860038328452726798),(1700,282281160255261575416230772770),(1701,12322906978081263181838),(1702,9076856557736384053414),(1703,12214599743),(1704,794717),(1705,16175194339),(1706,57430913249737598987067539),(1707,117659958689855),(1708,77378373754335464955224224),(1709,131953610063935),(1711,9187347847900856393888),(1712,1053911039865626654),(1714,136347831435357),(1715,10403111050),(1717,8965973407118686306474),(1718,1657393389933265000),(1719,68725987057694),(1720,1157554862378729611),(1722,111225898316026438285582384),(1723,134705611301043),(1724,9445854494553496412336),(1725,1364642369441972238),(1726,4722789864670293901326),(1727,4722848418062855028750),(1728,609133904949705917202643214502),(1729,9445854489604351516841),(1730,619044982120398827690309132471),(1731,104576031423286146071388186),(1732,72846193301957052991029393),(1733,1049431082355728518),(1734,9187577545228230860983),(1735,9187564022332975931565),(1736,9224286372045354655914),(1737,113643749955257346237980728),(1738,7932955736791659724953),(1739,122607828672663),(1741,8965973406568729206950),(1742,41543121516684871114658007259651866792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570496,get4 s2570496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c3becacd113d 0x244264785858e 0x1e2647a8013001e 0x1e4647b817b10f1) (w 0x1ec1eb8cc70979 0x1e8e08c88068f2b 0x30223d6c13d066e 0xd0414a47b38a3a)) (q (w 0x205e06d8a3e8fd3 0x1edc44a84910f29 0x228c3fe889b1132 0xf5c48b4795938e) (w 0x4ac3d1482f91e2 0xf9456382808f47 0x8cc19c84c702f6 0x24f62bb8c0891eb))) (q (q (w 0x146c1f0841d0eb5 0x16a42d283b70332 0x7dc27784f30a7e 0x11e426381bd11ea) (w 0x2aac3708ac31332 0x5ec11982810dba 0x28ac25e43e18672 0x107606d845d095a)) (q (w 0x12f607280d50fc1 0x216236ec6611809 0x1d6e00780130012 0x1fda47ac3351a15) (w 0x1ff24bec1210256 0x35c43d49898236 0x21e225ec4bd0fae 0xcda4f5c8871a96)))) (q (q (q (w 0x27b619a81f9137a 0x23d23adc92b0eb5 0x4c3824a3f82f6 0x1dc0bd8a6c8e0b) (w 0x1edc450881d01aa 0x8a45ae4a598fb2 0x2b1e03b89ec94cf 0x140256dcd090d61)) (q (w 0x2144c64b618aee 0x12dc4e9498d86f2 0xcd432c863293a7 0x2e5e072828496cf) (w 0x2da61a085e116d1 0x31425ccc341180d 0x46461b4b9b8682 0x2e2619a8b889747))) (q (q (w 0x18d46c286010e7d 0x71406346018c6e 0xd6c15e878517b3 0x2f6e31e86370c6a) (w 0xd2a5ffc20d0699 0x8c41434c27854a 0x189a624c3350152 0x1d242de86810ac6)) (q (w 0x18d426284cd0b6e 0x1fa2628c6550c6e 0x19ac6bc47e9858e 0x19b42928c8c98ab) (w 0x31ae19788b698b3 0x99c645c9c71371 0x35540a94c6b98d6 0xbc13881690e52))))) (q (q (q (q (w 0x19241368295052e 0x23c265dc65104d2 0x2145364cc7810a 0x24c432c893699fb) (w 0x20ac67e88f09a03 0x271c635836903fe 0xa540b882710c76 0x19241348297019a)) (q (w 0x316a635c65104da 0x271c4158917010a 0x21409f4c5b866a 0xcd4685c9c71a13) (w 0x28bc62d88f09abb 0x33465d889b18d6 0x194432488d7052e 0x1eca62dc26d04d2))) (q (q (w 0x5ec2d2892d098a 0x7fc4998cfd0466 0x19641b485cb1262 0x18ec4e38267030a) (w 0x594328864d0c92 0x21fc13682710b7a 0x35743518aab18b6 0x99c4dc4c6b926e)) (q (w 0x35763968bae9977 0x28bc6b1ccc70279 0x20226b4c9c71372 0xbfc44d8d738232) (w 0x9a43218d690226 0x9c43288c5b1a9e 0x11e464f4d699056 0x4fc44d86a7164a)))) (q (q (q (w 0x190c4e3808518d6 0xda40ff8c5b1a9e 0x18ec138826d0ca2 0x226a635c8f11ad2) (w 0x5cc0d982fd1a2e 0x1a9c23c81fb03f2 0x384404891719ba 0x235403b8c6b01ba)) (q (w 0x95432188571252 0x316c6a7887f04d2 0x340411187c303fe 0x9b432883691ad2) (w 0x31ae415863b04e2 0x17d42f983bb0a31 0x1eea1ddc935146a 0x1d741dd8c550a3a))) (q (q (w 0x5ec3408931125a 0x7fc0c88201041a 0x24a449581f903fa 0x192431d88d710ae) (w 0x16f412a81690c9a 0x1ac451288b704da 0x31ac13387ab1302 0x271c62d887f1a9e)) (q (w 0x14663928d188777 0x82e105807712f5 0x226a3aecb151011 0xeec0d982fd066e) (w 0x28bc478882b010a 0x194432189c71372 0x99c6a7827104d2 0xeee62d891718d6)))))) (q (q (q (q (q (w 0xca62dc4091a09 0x13ac47a4c6b867a 0x1ac43c786e50be6 0x1e2a682c335131e) (w 0x96c11d84dd0db6 0x12fc2de8c0a8477 0x138430644dd8c52 0x1ee446046db89ca)) (q (w 0x5ec4a5478b8f92 0x1ee60fd89c9110e 0xf923c6c65d0f19 0x341274d178ab6) (w 0x27c0d382249ad3 0xa9c5bb409f8146 0xdfc1c48b86844b 0x70c06343898702))) (q (q (w 0xb6c3c44b778646 0x18dc4d94d7985a6 0x151c0e649b38c7a 0x367e10b836c9b33) (w 0x236a6d0c39d07e5 0x31ec2454da38cb2 0x36960b88be298f7 0x2eda6d3c1bd158d)) (q (w 0x18041248a8d1662 0xcbc6ab88971166 0x36a631e8635066a 0x19546d5c9c7131d) (w 0x195428585809b5b 0x227c12a81509b5f 0x8a41028201009a 0x7dc0fe80ab003a)))) (q (q (q (w 0x28a40bd828513a2 0x131431b863510f6 0x227a026c8b30bd2 0x18dc31a8d3116b6) (w 0xcac44b4b5b8c7a 0x1345ad82290492 0x36bc487866f1166 0x271c3588a250dca)) (q (w 0x17a46d48dad0ede 0x131448a85330caa 0x131c48884e70a6e 0x14de4cf85f2809b) (w 0x2eec032c0651809 0x241c466846308d2 0x24544828913109e 0x1ac437e866f1166))) (q (q (w 0x26524cfc9c70caa 0x2d6e48289c70caa 0x1acc2f885bf0999 0x26426d7c67910be) (w 0x12546d782af0b8a 0x26044cf8b5b092e 0xcbc10282010f56 0x19544278907119a)) (q (w 0x245448289c71226 0x348a4cfc66f1166 0x17cc11485bd0b6e 0x1eac372898113a2) (w 0x18dc4e386550d62 0x274633788b30c6a 0x2d6e2df85c51889 0x3116314862b03ae))))) (q (q (q (q (w 0x243a6d7c4950dfd 0x31c691499f933e 0xd242f981b3060a 0x260443d889703ee) (w 0x27443c684790dfa 0x195431986b10f56 0x22cc48a863d138e 0x5d428882b50cde)) (q (w 0x19bc4598913098a 0x1921a4c99f121e 0x1bf41a683170632 0x213c48388cd0d62) (w 0x22cc48a89c70caa 0x118c1a4899f0cde 0x244c487890508d2 0x19451d880480cb))) (q (q (w 0x22cc48a8905138e 0xcbc4cf890f0cde 0x196487866f1166 0xd2632a8dab0de9) (w 0x7144f78b1b0135 0x18d4484854f1ae2 0x18dc07586390c7a 0x29e434589128137)) (q (w 0x1944e386550c66 0x11a42df87008f1b 0x17de2fb85f308c6 0x3114380c48f1205) (w 0x65c59d8a2d109e 0x18cc53c8bf70bee 0x24544e387ab1302 0x244c032850b120a)))) (q (q (q (w 0x1e3446689070caa 0x118c23486fe9213 0x7540ae8b5b134a 0x17dc0cb890904ba) (w 0x29e44c0878d17ee 0x241c46686330f56 0x1942858655109e 0x245448289c71226)) (q (w 0x16f439f8d2280cb 0x1923c6c6370c6a 0x19541a7406598d6 0x267e140887a9213) (w 0x27be48a89c71351 0x28ee489850b00ca 0x19bc4598b4f1229 0x3ac47384189637))) (q (q (w 0x2c6c44b824915fe 0xa7451482b70fc2 0x244c31b86351212 0x307a20cc66f1166) (w 0x188c60249098caa 0x274258dc9c70caa 0x17cc3c6887b02f6 0x271c32a87ab1302)) (q (w 0x2d6e32a834a93a3 0xbf40638229133d 0x2c6c026853d0366 0x27442758b5b060a) (w 0x24144898909112e 0x18cc561866f1166 0x245435886fd0dca 0x18f431a89c70caa))))))) (q (q (q (q (q (q (w 0x131c4888a3b121e 0xbaa026c4c500ca 0x14d40eb832b195a 0x189c2f784c283af) (w 0x27d4358868903ae 0x195459d8a2d1372 0xabc1a382b5054e 0x28040308b2483af)) (q (w 0x26cc57f889f0d22 0x225c6cd873f0492 0x13414e8a2903ae 0x22cc35886fd0832) (w 0x19bc4e38905122a 0x18d44838a3b121e 0x131431e86550c6e 0x19426389111226))) (q (q (w 0x14cc26389111b52 0x13627384c500ca 0x34aa032c04b0381 0x271c335890f131e) (w 0x23b20ebc655009a 0x13ac0fb81b30e1a 0x241431c863509d2 0x1314026866b121e)) (q (w 0x19543588a2503ae 0x22cc106890d138e 0x134335890f0cda 0x271c32a88da83af) (w 0x19ac157c90f122a 0x2d120ebc1d7009a 0x75a15ac497092a 0x243c33688b3041a)))) (q (q (q (w 0x22cc197804d0cd6 0x31c2026c04d0cda 0x6cc67f41d78b7a 0x1940fd432b839e) (w 0x724592406583ee 0x26cc6cd889f1402 0x361439f824915fe 0x106623484c2868f)) (q (w 0x35c2274c4971b5d 0x18d41a3453d8ab2 0x20121a3c63d0c6e 0x3bc14c45ef8636) (w 0x17bc1a64691830e 0x3522386c3490caa 0x33e246dc5bf0b8a 0x160c284850102e2))) (q (q (w 0x132c3598cb29213 0x213c48385bf0b8a 0x243a265c913009a 0x1ace32a866b17fe) (w 0x1e6c314841909d1 0x132c65b898f0e6e 0x271c482834d1776 0x241c46686b31226)) (q (w 0x132e1a48655109e 0x7dc0fc801f02fd 0x24542f784ca803f 0x162c2b085f68997) (w 0x274666a84ba8d67 0x244462883130d01 0xa0447a82290456 0x142428b850102e2))))) (q (q (q (q (w 0x213c26486b30e92 0x242c26286390c6e 0x1e3c3cd86b10dca 0x19b44898dad0ede) (w 0x134482866f121e 0x245432a88cd120e 0x28a626588b3138e 0x153c46d85590f51)) (q (w 0x1af400f81b3036a 0x1d2428a851709d2 0x13243598a290e8e 0x18e431a884f121a) (w 0x1e3c5b38479098a 0x19b44898dad0ede 0x241c32a804d120a 0x271c337890f119a))) (q (q (w 0x7e26588b3122a 0x11e400f855b1211 0x18e432a863716ce 0x271c026890b098a) (w 0x22cc48a866f121e 0x7e6d6876f0996 0x158c31385ed0b15 0xa84340458b8626)) (q (w 0x14f42c146bd8552 0xa54018850919de 0x18dc28385010532 0x14f631c863d0caa) (w 0x15644eb89db0d01 0x5c40fb81b30a9e 0x21ec5b384790a7a 0x13243a4858b0d7a)))) (q (q (q (w 0x233c4278907121a 0x131431c86550c6a 0x24544e3804d1216 0x19b4489866f121e) (w 0x1e6c3b784cb1166 0x2b4400f829d1b5a 0x243c48a8dad0ede 0x7e26588b30cde)) (q (w 0x118c3d485610dfd 0x244c32a878d0bea 0x2334483891509d2 0x33fc0d98ada8ac3) (w 0x5c42b08c0902c6 0x1acc28485150a02 0x1d1c6d6876f0f1e 0x241c466890d0992))) (q (q (w 0x18e432a86370c6a 0x271c026890b098a 0x19bc4878915120a 0x132c459866d1226) (w 0xaba2b0c01f112e 0xabe26588b30cde 0x21ec2c185630d79 0x241c280853d0a12)) (q (w 0x195431b88cf109e 0x13448584c50c72 0x244c337890f122a 0x19229ec29d0cda) (w 0x18e431a81f70656 0x1dbc29e81710d9a 0x15843a486c51b5a 0x7c157890d0992)))))) (q (q (q (q (q (w 0x271c02684c50caa 0x7e26588b30cde 0x1ea2032cbf70bed 0x15fc27484bb0bd6) (w 0x13243a380650a2a 0x13432a8907119a 0x243c48a8905138e 0x22cc33689130cde)) (q (w 0x1dbc39b801f0996 0x243a032cdad0f1e 0x267a157c66f13de 0x5741b38259058a) (w 0x150427483050286 0x1efc4c887a90c4e 0x5c4101820f11b6 0x142428a85170a02))) (q (q (w 0x156c35886e5055e 0x213c48388cd00ca 0x131431c86550c6e 0x24144e3804d1216) (w 0x244c337890f122a 0x7fc26588b30cda 0x1966d6879b003e 0x15fc27484690be1)) (q (w 0x26a157c9d7188a 0x1f841578897157e 0x1a0443d825d0562 0x1d2410186bd11b6) (w 0x233448684c90e8e 0x131432a884f120e 0x243c48a8905009a 0x22cc33689130cde)))) (q (q (q (w 0x36b43cd878f0996 0x7c0328197053a 0x13a40ea8ca2809b 0x14542f687a90c4e) (w 0x1342ad89a9032e 0x19544278907119a 0x243c48a8905138e 0x22cc33689130cde)) (q (w 0x1946d6879b0996 0x22ca00fcc6b003e 0x5ec277404d8e1a 0x136026891480cb) (w 0x26e4888d2319c9 0xabe31e86370d21 0x132195c75109dd 0x14ea265c8b3041a))) (q (q (w 0x14242c444e99586 0x18e432a86370a02 0x153c2ac85868a2f 0x145c0b881f70366) (w 0x1ac451286390c6a 0x271c32a863314f2 0xb141e185f48a2f 0x195431b8295053a)) (q (w 0x118c25d453d8c7a 0x161c5e085151766 0x125434a45618b12 0x8b42c485870ac2) (w 0x2454482884f119a 0x1eac4c0863314f2 0x24442d289b913ea 0x19544e38b3b1556))))) (q (q (q (q (w 0x132c33689131a46 0x2144134561803e 0x5c40fd88ed0b17 0x8a42b0887b0a7a) (w 0x133c4888d230b4a 0x19b4489801f0a2e 0x2cec55586b1144a 0x271c32a87ab1302)) (q (w 0x162c5df45178996 0xe2c5ba4561920a 0x77c2ac85730b02 0x15841e985570a9a) (w 0x18dc31a88cf11da 0x1c4c53c857d0c72 0x15864e386550c66 0x95c23184691765))) (q (q (w 0x162e2bf85f30be2 0x125412c8ac1081d 0x162c3d48627091e 0x348c61485a50166) (w 0x80c2b084cf1222 0x28b44c085170412 0x233459d87ab1556 0x7c32a884f120e)) (q (w 0x244c48a8905138e 0x3182059c4cb0cda 0x1432207c46308d2 0x318444b82290c42) (w 0x348c2e1878d0b6e 0x7b420789a50b7a 0x18dc31a89070d16 0x244c2858bf7138e)))) (q (q (q (w 0x132c48289150cda 0x5ec43d817d0caa 0x15341e98bbe8a2f 0x220c2c4855903e6) (w 0x26645b184ef0a2e 0x18cc3448a790e26 0x18e432a86350d62 0x142c48289c7003e)) (q (w 0x242c265866d1226 0x318430f850c8a2f 0x103e20789a50b86 0x2ecc44b825d05cd) (w 0x14f42c584630492 0xe6461089a50be6 0x1a2c0f6840f1106 0x5ec0be817510f6))) (q (q (w 0x2fdc5b184ef02e2 0x29e44cc898113ea 0x18cc3d589b90d12 0x213c48388cd0d62) (w 0x24144e3801f0caa 0x19b4489850b122a 0x242c28b8ab70996 0x1c044e8401f8166)) (q (w 0x26e451689f51352 0x271c32a855b1676 0x19b44898915120a 0x7c48640b38996) (w 0x14c45b9401f8166 0x243c337804c8167 0x271c5f5404d803e 0x18f431b89aa82fb)))))))) (q (q (q (q (q (q (q (w 0x1e6c5f889948733 0x1a0415a840f931e 0x1cdc5dd834b0832 0x23341a482b5931e) (w 0x271c32a884f120e 0x263c2078a9c8693 0x263c37a82b4881f 0x244c1a48914856b)) (q (w 0x80410289050cd6 0x243c33788b3009a 0x19bc45985ef003e 0x31ac00f890f122a) (w 0x1360938670803f 0x29c21a4c51d1639 0x4644024419819a 0x156c2748b668997))) (q (q (w 0x145e64286b089d3 0x2a3a298c4ab1749 0x115c573453d8a12 0x270c0958b888ac3) (w 0x30122c5c8271206 0x29241cd45eb8932 0x1cdc1bc439b945a 0x18422fbc9710bdf)) (q (w 0x19c230fc5cb05a2 0x28dc377462181c2 0x46424c82e90c7b 0x196c2558335062a) (w 0x42c01383cc8d17 0xf36135826f021a 0x4f2359c72d163d 0x282c5c046c592e2)))) (q (q (q (w 0x1c3619a8ac48d9b 0x30123a8c9bb1719 0x8345f5478d8922 0xbd42ac87708f7f) (w 0x303217ac6171482 0x146a3b8c6b10dfa 0x146e27784f3076e 0x1b941188c491711)) (q (w 0x5da3f0c3350d62 0x19f433c8747099a 0x133c17a41778ce2 0x126431e82ea85eb) (w 0x18f632d83350232 0x201246dc6171951 0x18f648289c70c7a 0x133c668858f1279))) (q (q (w 0x267e1548aa29213 0x5da31ec63d1229 0x8ac172814101c2 0xa844cf4177866a) (w 0x5dc143828101c2 0x26e4517817b0fc2 0x1eac3a786b10dca 0x5de0da81bb066a)) (q (w 0x15e446d83d307e1 0x18f40d981771216 0x241c46688ed010a 0x1c54489887b109e) (w 0x241432d89c71372 0x14cc2ce8335122a 0x18f618a880482ef 0x5de44b891502ee))))) (q (q (q (q (w 0x6f419a84cb05d5 0x8c45a6499f921a 0x267a4d5c3350246 0x1ac434481770c7a) (w 0x271c48a89050cb6 0xa1a0bbc897066a 0x5424cfc1fd0272 0xc4c4cf817902e6)) (q (w 0x26ac5a682e7024e 0x1a243728a250666 0x542199c3350d62 0xa1c15480dd01c2) (w 0x1ac4372817b1a0a 0x23d20a8c233066a 0x1d2435e868102e6 0x162c18881510992))) (q (q (w 0x1b9442789070a66 0x6d40dd83350d62 0x54641382330666 0xccc0a881bd1219) (w 0x2444691809b0466 0x244c3d5878102ee 0x209c44b887b066a 0x2454482865b138e)) (q (w 0x132c31e82ea8137 0xcd432d86b10d12 0x189a0a8c897122a 0x1320bbc3e517c2) (w 0xb9409e404d8246 0x146a154c9c7066a 0x133431384ef0afe 0x1d5c33c874704be)))) (q (q (q (w 0x3840cb86710cfa 0x7ec15482870502 0x17a44278907119a 0x28bc0da81bb037a) (w 0x1ac43728a251372 0x1eac3a7898f0f36 0x271c0bd87e1066a 0xe8a0cbc9050cb6)) (q (w 0x133427784f30a26 0xba43a3870915d2 0x214265867d0cea 0x5ec3f081970102) (w 0x241c46682f51216 0x167443d801f109e 0x24340da81bb0366 0x1e6c3588689037a))) (q (q (w 0x271c3d5874f131e 0x18f419a89050cb6 0x271c4828151122a 0x13433c4151912e) (w 0x196c119858a832f 0x26c0a889110c7a 0x225c48a887b120a 0x374310409b904e)) (q (w 0x97e26684ee82a3 0x6ec0bc817315d1 0x11a425d42a9836a 0xbd6247862885cb) (w 0xcce19a81bd0da1 0x19f21d1c2091841 0x93a234c08100fa 0x12f441344cb818a)))))) (q (q (q (q (q (w 0x353426a85028a27 0x162e4de81f88a07 0x1886247812b0735 0x18f62f08d31052d) (w 0x188235ec6690a61 0x188619a812b1426 0x154a368c5db16dd 0x304a384c1d903c6)) (q (w 0x15b62cb85990ada 0x15b43abc3f71b11 0x213e0de82e68fc3 0x319243dc24116b9) (w 0xcd417582e7015e 0x1dc65bf8770920f 0x242e5f6826916f9 0xa52488c4c70b51))) (q (q (w 0xcda489c26504d6 0x33414c49ab810a 0xbaa4ddc13f02e2 0x1bae0de89c90dd6) (w 0x9940b283cd0525 0xf363dd85948527 0x249211ec8e30479 0x7e23ddc965091e)) (q (w 0x572471c34d1362 0x10ac25c49b1996a 0xc0c0ed83269387 0xc9e328864305fe) (w 0x4b633b869b0259 0x1a6e09f89bd03f9 0xc024dec67d196d 0x27e24f7c1e703be)))) (q (q (q (w 0x4f2505cb150932 0x236458a4a1392e6 0x236645b8a3d146a 0x17142e180490191) (w 0xc6c54981350266 0x12658a86f70d3a 0x326324863b0ee1 0x28b4324863b09b9)) (q (w 0x4ce4b887370d46 0x4d61b98377086d 0x8f2064c79d0191 0x2da11ec14f015e) (w 0x18ec308810f0b92 0x133c69043778c92 0x13762b58552886f 0x2a9a34ec31b1005))) (q (q (w 0x14a41e64771873a 0x27e64fc8b148f3b 0x322514c29f0cf1 0x16cc3fc4a358636) (w 0x28d43fb4a3b8b62 0x79c0f08c54946b 0x2a3e53e8c04947b 0x1372549c21b0fc1)) (q (w 0x34d44784a9d838a 0x14d629a85a4954f 0xeb23cec21f0f39 0x3a55fcc3f03b2) (w 0x18ec55f4ac18e52 0x68c14c4abf8c86 0x1c5421783f2958b 0x10be4dc899714e2))))) (q (q (q (q (w 0x2bea58dc185151d 0x18ec3ce4afb8236 0x27ec48b479d8c92 0x19443218a38963b) (w 0x2d6e24785549473 0x192431d80cf0b99 0x2ac465087d68b9b 0x2ac456787da8faf)) (q (w 0x2b3e429812c9563 0x10ac25e80db0fa1 0x2dbe06b8d0896c7 0x2dce32886491725) (w 0x1db25bac20d0f49 0x1b6a3b6c16f001e 0x4ba5bfc6490c76 0x12b25c9c013001e))) (q (q (w 0x5ec5114a17942e 0x2eee3c6880c9447 0x7ce11281f314e1 0x308a112c49115f5) (w 0x1944321816903be 0xbf451c81cc95f7 0x1c125e0c6510c86 0x8342c347059286)) (q (w 0x2fde0a9829497c3 0x2092606c009001e 0x304e47789010f6a 0xfc04b87e10a59) (w 0x4bc1bb85c90022 0x190c17e8cd704a2 0x58c0b486510c9a 0x192431d861102d6)))) (q (q (q (w 0x11442e683b2983f 0x4bc003886b0116 0x307c03081d903ba 0x279423d86510c86) (w 0x2c3260fc63b0c92 0x200c47d831b041a 0x192431d89011162 0x2f842508378961b)) (q (w 0x2141eb89d297c3 0x274e490883512aa 0x274c1bc84a11105 0x7ac1cb8559161a) (w 0x16c4037809708a2 0x335c128812f06ee 0x5a4328864305fa 0x142423d86110226))) (q (q (w 0xdde31d864913ca 0x23bc2d8c78d1005 0x16241068c729847 0x1cf45218a7907e6) (w 0x1cf64e983790e6e 0x21ac22883971846 0x14741bb8061025e 0x44c3288643183e)) (q (w 0x19244f2850908f6 0x32a030c9c10c76 0xe3401f810f016a 0x2d421480ca86ef) (w 0x23ec2ad8b0c816b 0x1352065c90111f2 0xe5c22885070b5a 0x165c29680cb0e7a))))))) (q (q (q (q (q (q (w 0x43c01c80990312 0x1840f081e706ee 0x44c0b189c10c9a 0x184405a89e50a12) (w 0x5a4324863b08f6 0x1cf663b837880c3 0x214460831b13cd 0x1cf44af8835101e)) (q (w 0x14b406585cd03fe 0x172467a8a930a12 0x5a432682510b5e 0x18ec308816b02c6) (w 0xf5c59740cb8c92 0x20944148833140e 0x13045f387371076 0x44c4e08061019a))) (q (q (w 0x200c18d8b5a80c3 0x173647789011162 0x364412885af0aad 0x193432182fd19ae) (w 0x13d422842518ca2 0x26404b85970a5a 0x192431d8377021e 0x3b40b181690c9a)) (q (w 0x18c2a7812f0186 0x7141288a7f03ce 0x5a405a864d0c86 0x24bc04288de812f) (w 0x20ac48b88f11012 0x2794308809700c2 0x18ec25c8a7d08f6 0x52408982670c92)))) (q (q (q (w 0x123c3e040619382 0x83439e40978f9a 0x257c18d8132816b 0x20d4407808519ba) (w 0x2da05ac0b51242 0x1aac3a142518852 0xdde04c84c1021e 0x1aae328864313dd)) (q (w 0x1ffc46085f719b9 0x2d440f88b518e6 0x2e40428376816b 0x3c4076844b0196) (w 0xfdc0878089019a 0x35dc04c80950126 0x2d410d851d0b2e 0x270432686430b9a))) (q (q (w 0x9442de89e50a12 0x192431d847b0c22 0xc6c5cf8cdc8133 0x245c4788809010a) (w 0x26449b882b116e 0x29f423d86110b7a 0x2704324863b0972 0x52419386ab04ce)) (q (w 0x20ea030c16900c2 0x282c40240999ade 0x1fda05cc8b3122a 0x31cc042883b13f2) (w 0x203c18d895e8197 0xdde51a883a81e3 0x44c5bc8971027a 0x22d43c687fe87ef))))) (q (q (q (q (w 0xfde06583f70bef 0x21ae407811b1241 0x237e1bc89f7136d 0x3140ab81c300cd) (w 0xe5c228803506fe 0x24c1f883f307a6 0x31542cb818b012a 0x1934324863b0436)) (q (w 0x4f2033c6ab02c6 0x237c033883510d6 0x32c5bc89711486 0x2e461183f7064e) (w 0x2302049c1691382 0x1c4c39b806706f2 0x1ffc66e86a712e2 0x24c40f88b518e6))) (q (q (w 0x29f461183f7064e 0x5a413389c10172 0x2145098b1480cf 0x22dc478880914d2) (w 0x52403389371056 0xa740848103020e 0x1864e089c300c2 0x35e430885bd0b99)) (q (w 0x19e23d86490c76 0x30c049c3b308a1 0x256097800701da 0x315c05cc85b064d) (w 0x149c28e8ac1012a 0x184428480b50a52 0x1924321863b13ca 0x2d623d8b7f0ca2)))) (q (q (q (w 0xb4c16d8b930171 0x11ec5bf8067016a 0x19e13384b914fa 0x20ac4788a690d51) (w 0x27040308067016b 0x374024406184ce 0x25c409e813b0102 0xa9c08d8b150dea)) (q (w 0x23fc464884b1006 0x240441288791162 0xa9c4fc404991de 0x19e3da8925100e) (w 0x223405cc31b081d 0x3372033c0670ff6 0x249c40a80cb93e2 0x1fda033c08500ce))) (q (q (w 0x41e41d88390172 0x29f402485f700ce 0x2364404404984ce 0x99c0308049126e) (w 0x3372024c9c101fa 0x19e24880618d66 0x190c3b68b930605 0x106c22841098ca2)) (q (w 0x6345fa818b89f2 0x68c128810f0072 0x279412486110532 0x12e46ca847b01e6) (w 0x18ec16680eb0292 0x52602486510c92 0x18f21fbcce10531 0x19443218249099e)))))) (q (q (q (q (q (w 0x17360b881fc881f 0x31c57686c70366 0x1aa632886430492 0x924354829d1b29) (w 0x3372354c0f30ca2 0x2e448046ab935a 0x29f447888ff1006 0x24944fd88128d67)) (q (w 0x1bd408986c48d8f 0xa7415f834b064e 0x9243548d95060a 0x2e449343278ca2) (w 0x1e3440a40b9900e 0xd7a05cc0b90f6a 0x24cc49b88090636 0x21436383270172))) (q (q (w 0x20aa05cca7d0cc6 0x29f435980b9020e 0x12e40a48a5b0cc6 0x12444f840498092) (w 0x17dc45b410799ba 0x296c0a486630092 0x5260958b9c8093 0x3682193c78d0ff9)) (q (w 0xfda2fbc17b1696 0xfde53886b1019a 0x10ba354c6510c92 0x2e22217c81d010a) (w 0x7bc19b46b38452 0x26e45f58517145e 0x2f42362c12b061a 0x313c30946c7945e)))) (q (q (q (w 0xa5c14a8b73020a 0xb3432886490c76 0x274e1a484d091b3 0x1ff40428d450195) (w 0x32e33488951132 0x1bbc4f981ef05d5 0xc2c2488a370df6 0x2144778b6d1006)) (q (w 0x1b1c3d641ef8cd2 0x34ec06581ef83de 0x28bc65d46c78092 0x23c448b89ab0df7) (w 0x12469d86c71136 0x124433483768d8f 0x2e921bbc8290fee 0x27be41c881b054e))) (q (q (w 0x2e9414e86b31b29 0x25f4185837713de 0x207441486690fee 0x34ec32886c71056) (w 0xcda1bbc4b90092 0x207c63988b50df6 0x12469d83771122 0xdde28e86128093)) (q (w 0x1b1e1c0837b09fd 0x321a37dc2431781 0x19a419886b103e6 0x194432188e283e7) (w 0x1944324869091c7 0x27be5f98b5c8d23 0x27ce0028007025d 0x1e36481878d1009))))) (q (q (q (q (w 0x20161a589b701e1 0x4440858427016d 0xe40778b730217 0x42642d81088073) (w 0x6c429285291299 0x42a0d8c17102f6 0x3bc5b98299004e 0x165a085c6510c92)) (q (w 0x1c0a4fbcbcd19d6 0x4c566800f0f66 0x27e632686490012 0x30324fdc5290c25) (w 0x282e328864910b6 0x7ca509c15717ed 0xcc469a88ff054e 0x1a7448041f38cd2))) (q (q (w 0x19a419885b08d3b 0x44c4714a3591de 0x28bc37e8a25027a 0xcc45e888e38d62) (w 0x1441f84a378cd2 0x2344171831b159e 0x267c0278ace80a3 0x32413d827d0932)) (q (w 0x38409e80510a62 0x1c5451286e501ba 0x2f443588a71145e 0x21417186690662) (w 0x32643e892711a2 0x4f4602848307e1 0x9ee5e88a2f0e2a 0x9f619880850cd2)))) (q (q (q (w 0x632064ca350192 0x9c12484290316 0x1844088810d0346 0xa6414b80eb13ca) (w 0x11ec06480f3059a 0x12432886490c76 0xcc413d40c98972 0x23fc04289250cd2)) (q (w 0x14449340c98192 0x3845178715027a 0x14c40f98bd101ba 0x21f419880850cd2) (w 0x17a451a887d054e 0x14651a827d0192 0x1c2c0e08ab5074d 0x4a465a867f0d86))) (q (q (w 0x1aba075c373024a 0x3a434c8927062e 0xc040d981fd0042 0x289409e81130152) (w 0x34d41008205145e 0x190c51b8bd10d62 0x19a419880fd0ca2 0x24641828277010a)) (q (w 0x3a6215827d10a6 0x80410282b5124d 0x214c48c8669146e 0xcc404280e911a2) (w 0x12e40648a3500a2 0x28d4042827a80a3 0x14602883310cd2 0x32615f82411b29))))))))) (q (q (q (q (q (q (q (q (w 0xcc43588c0f0d51 0xcc406540e9810a 0x32c19881ee8197 0xb245ea405180a2) (w 0x28e45b981548197 0x446328864305fa 0x1b12092ca9f050d 0x2dd2094c3310cba)) (q (w 0x31fc0fe418b8cce 0x19240de833303df 0x7ce3588a250ca2 0x194432481ef05cd) (w 0x9ee267831e83df 0x21419888e31371 0x9f6028826711e2 0x32d40ae829f195d))) (q (q (w 0x28bc37e80e1027a 0xcc44dc86b11a6a 0x9f41008205010a 0x215c4948267126e) (w 0x21fc478891711aa 0x806028889b00a2 0x23c2073c0e70c21 0x3a6028826701d2)) (q (w 0x802102c027189d 0x42c62740e981d2 0x18ec16689e50532 0x42e07986510c92) (w 0x226c47883310171 0x3a410689310216 0x14410084b90092 0x3a61198b888173)))) (q (q (q (w 0x245c05c8129126d 0x20bc497405180a2 0x42e60a8c6e8173 0x3312100c5f712a5) (w 0x309213ec64d0c86 0x1222153c6510c86 0x365215ac48b1542 0xb34308810d04a2)) (q (w 0x1944324863b08f6 0xb6c4fd425181e6 0x3012166c6490c76 0x5ec62e42db8cd2) (w 0x77c57d82fc863f 0x190c31d85951a6e 0xb6a1d3c6510c9a 0xb6e028832f0132))) (q (q (w 0x10a647c855b11f5 0x3c00480130e69 0x14c60de8d3c8907 0x3c00480130e35) (w 0x214c46888928bef 0x2384449465d9232 0x34da34cc865127e 0x247a357c59503ce)) (q (w 0x3332361c95b091e 0x1934321854f03b6 0x16dc06289e08d8b 0x1c2e32486430b6a) (w 0x190c2da84cb0b6d 0x18ec51844cb8c92 0xdf4689471b8c92 0xd2239ac3810022))))) (q (q (q (q (w 0x192408548938b96 0xa9a085c51d0c9a 0xb6c41548e3838a 0x352c45a405180a2) (w 0x1c544588c7305b7 0x9824fdc8bf1372 0x16741db84bb13a2 0x2adc2ac84ef09e6)) (q (w 0xf542ab8551098a 0x231c24783f107a6 0x31cc45a81fd0366 0x28943cd89991162) (w 0x263c319871513ea 0x193432189b90d62 0x5ec45b88ad1172 0x27044fd8873117a))) (q (q (w 0x22d2130c26700a2 0x1c5416d49d187ae 0x31cc45889c11372 0xb6e02888bf00a2) (w 0x183a4fdc229050d 0x27ec17e4a358b96 0xfc45d58882946f 0x26e44c787150ede)) (q (w 0x22c44e0864d0c86 0x2ff463785091182 0x193431d84b908f6 0x31cc16d8261116e) (w 0x238c4484a9380a2 0xb4c1828233108e 0x2b4c4f28b5b0b4a 0x1eac3c086490c76)))) (q (q (q (w 0x238e23d88731186 0x5e415a812b01d5 0x158c2a981b303fa 0xfcc1e983b50ab2) (w 0x23045df8bef1106 0x123c47185090a3a 0x10ac23d8c75118e 0x1934321863b0972)) (q (w 0x207c45b88451172 0x131463988b10a66 0x28944dc87310e2a 0x230c4c7876f0d62) (w 0xb6c1308a93099e 0x22d402889c110e6 0x2e3c28340eb80a2 0x155c0d981fd02e2))) (q (q (w 0x192432183f107a6 0x26e438a88b10c9a 0xed64e086b1144a 0x44c0a080e10569) (w 0x2d6c172830505fe 0x28bc3288643091e 0x16fc4dc89f50e62 0x8a41198891116a)) (q (w 0x230c46385bf0b4a 0x1e041da84c5099e 0x22dc42288b90f56 0x22c440f88731382) (w 0x34821dac8c518e6 0x3ac1da45639692 0x3ae16d826100a2 0x42e085847b18dd)))))) (q (q (q (q (q (w 0x2efa075c26701d5 0x31cc319871313a2 0x14445888b714b6 0x22ca130c051117e) (w 0x3ac02489c304a2 0x1ebc45a404980a2 0x230c45888bd08b6 0x16fc5a14251918a)) (q (w 0x190c2a788c70ab2 0x2d7c44842db8c9a 0xb2415f885b038a 0x5c414d82990452) (w 0x289416d81b303fa 0x207c63988b50d62 0x231412888b301e6 0x19244618ab70092))) (q (q (w 0x3ac45b88bb0ca2 0x1ea2128c05104c2 0x154c20885590b86 0x12241e983d5015a) (w 0x231c2478b2f05ca 0x7f409581b30282 0xa6412481711122 0x193432486431b2a)) (q (w 0x3cc2ce88b90ca2 0x1cdc45988b5103e 0x29243198479131e 0x2b64dc8a2f1676) (w 0x22d440f89ab1161 0xc0a1dac9b9145e 0x9240e2886313e6 0xb2442383b51122)))) (q (q (q (w 0x3cc4588643015a 0x270c32888b30192 0x94402488c518e6 0x98402880eb116e) (w 0x6f45bd40ad94b6 0x2b613380ac84a3 0x2c7a130c55b16e1 0x14d40fe43b58922)) (q (w 0x1eac51287a90f02 0x231446186b10b7e 0x116e36682508823 0x5c420882491122) (w 0x19246ca82990452 0x22d440f80f30ca2 0xe5c22b8c2e8823 0x230c34f8b09161e))) (q (q (w 0x8a422d4535918a 0x190c6c28d311122 0x1d945c0445b8c92 0x79c2ca469f837a) (w 0x6cc0ff82fd0d9b 0x190c31d81fd03f6 0x1d966bd86510c9a 0x23045df8c81162d)) (q (w 0x2bb40b884f70eca 0x131434f88910492 0xafc423853508b6 0x123c208829d0592) (w 0x207c63988b507ae 0x22dc32484b901e6 0x12433180ad01d6 0x14445f88c71162))))) (q (q (q (q (w 0x16fc463441194b6 0x6cc16d84c50b4a 0xa64114817103fa 0x3cc32886491b2a) (w 0x1e0446286b1144a 0xb6e46188b50f56 0x1594339857f193d 0x1ea41e983d50ab2)) (q (w 0x14d417284630be6 0x231c2478b090b7e 0xb2415f8847039e 0x28943c782db053a) (w 0x26e4358898f13ea 0x12e40798c73116a 0x22e432486431186 0x198c07588b7115a))) (q (q (w 0x10442998049118a 0x32a15fc0511162 0x2efa065c6510c92 0x236c1e98b2f0e1e) (w 0x1cc459742c98c9a 0x281437783d305b7 0xb240d981df05da 0x18f444882290256)) (q (w 0x32c42388c7081e 0x32440f8c73116a 0xafc26784b901e6 0x3ac45b86510c86) (w 0x22c42088049015a 0x234c312404980a2 0x12652d804880a3 0x6a4056c1d90ed9)))) (q (q (q (w 0xafe119825081d7 0x255c042817b1559 0x20dc445894f11fa 0x1c3440d42c9914e) (w 0x1ff2172c97d1356 0xb9440e88a3076a 0x18ec1b483051846 0x5ec62342e58ca2)) (q (w 0x103e344825087ab 0x104629f87691056 0x228c4438a3f1295 0xf5c552853e88b7) (w 0x227445480230a22 0xdcc11a822d112a 0xa0447a828509de 0x1d3c341817b0512))) (q (q (w 0x131c59d87610f56 0x21c429888788047 0x2cec3b084c70046 0x20c415f88848047) (w 0xb2422d80231142 0x2cec50687ab0d06 0x2262011c6b1144a 0x247443e817b11ea)) (q (w 0x1a0c51280230592 0x23e2011c7ab0d62 0x288c2638a63010a 0xb9428481ff09de) (w 0x192431d84b913ca 0x292450687ab0e9e 0x5ec35889ad1676 0x16941198894857f))))))) (q (q (q (q (q (q (w 0x183c04d85bd0ee2 0x131c277850913ca 0x18ec0bd82bf123e 0x1eac3c0874f0c92) (w 0x14fc1eb887c857f 0x21e444381bd098e 0x2cec3b082bf10e2 0xafe3588a250592)) (q (w 0x8cc19983151015 0x22144a5894f12a6 0x2e9c40642e59142 0x2924506898f0f36) (w 0x228c4ad891f1676 0x14fc24285a888b7 0x1e040de8233169a 0x118e59d87610f56))) (q (q (w 0xad429f8cdf0b49 0xf5c15085ed091e 0x210445488ab0742 0x29243c08463112a) (w 0xedc1b98b3b0ec2 0x13bc0cd84d90512 0x5ec3d5874f098e 0x169409c8aa88543)) (q (w 0x8cc0fe8b4d050e 0x1eac3c08683037a 0xa8444c86b1144a 0xa860bd845b098e) (w 0x206c0a5808503f9 0x157c1ed8257046e 0x16fc29d853f0b4a 0x223444781bd098e)))) (q (q (q (w 0x220443a8879110e 0x1eac3c082a110e2 0x1ac45128b3b0ec2 0xb9415f80230592) (w 0x247a11bc6b1144a 0x9a45e042a19776 0x11f46488c3102d2 0x192431d8c1d0c1e)) (q (w 0x5ec62382a0857f 0x21f2164c7ab0e9e 0x223c3fd881b1606 0x29241648879110e) (w 0x2c0c41842c99676 0xb964a9880b123a 0x292416488f71296 0x2c0c49142c99676))) (q (q (w 0x204459d8a49106e 0x116e47e895712c6 0x118e15f85090592 0x127c2ae83b51029) (w 0x5340df867f168a 0x14fc29c80b1080a 0xe841eb87190916 0x131c59d87611492)) (q (w 0xa246118d3f06e6 0x8d455240b182f6 0x2142d2831d03fa 0x20a428885bf0c52) (w 0x249449388071aa2 0x263c3cd84d90742 0x1ac451287ab0f02 0x5ec1448373098e))))) (q (q (q (q (w 0xa241db80b111de 0x2f02058c4d902f6 0x18a41148305115e 0x1fec2df84990b4a) (w 0x131c058888d111e 0xb2423186430c76 0x1eac3c0898f0f36 0x6fe02482370542)) (q (w 0xa840df82e511ed 0x6fe22d8b3b1492 0x1d3c0bd80b109dd 0xb6415084c70f56) (w 0x2222058c049037e 0x764284850b074e 0x171c2df82a70be6 0x2c44468af7111e))) (q (q (w 0xb6401182e3059e 0x1e3c02481bf053a 0x2146bf40b1931e 0x2c447b8831123a) (w 0xc8c3b640b18542 0x194432182ff0606 0x44c6c38922846f 0x8a44088499046e)) (q (w 0x2cec3418a490502 0x255c4b1817b0f56 0x222c4a788fd1286 0xb5416780230162) (w 0x1240df829d05b2 0x245c58188088047 0x24dc59d8a491056 0x8c058c8f1125e)))) (q (q (q (w 0x1da4207883a8047 0x6f426383d70a7e 0x249c44788ab0466 0x196c1da883a837f) (w 0x13bc3a98731124e 0x6fc15f88150a12 0x24044ad817b098e 0x196c447895312c6)) (q (w 0x10420dfc18505b2 0x8cc0de84c707ae 0x2ae42d24289922e 0x361c0d9861d0226) (w 0xf5c249853f0a72 0x2aac48b86510c86 0x1d4c3a687310ec2 0xafc404850909de))) (q (q (w 0x5ec26382891136 0x21fc499892d126e 0xb640df88f1125e 0x8e0248023030a) (w 0x1fdc40e849105ed 0xa2608c813c837f 0x2d2150c6ab0e65 0x42c4af40b5951e)) (q (w 0x196c33288eb030a 0xafe05a802309aa 0x61432c810b1261 0x135415f88d7126e) (w 0x352a011c0b50046 0x21414440b59a4a 0x228c47c8833101a 0x20a404287ac8217)))))) (q (q (q (q (q (w 0x26b4144c89911de 0x364c45442bf8d62 0x2efa164c8a1114a 0x16c41eb81bf010a) (w 0x2b320dfc6330e26 0x1eb441242e58432 0x1c4c08580b5112a 0x1ac431982bf135a)) (q (w 0x67428040b59a4a 0x18ec16a836f0352 0xafe328864d0c92 0xe9e328863b1991) (w 0x87c10c885b1781 0xede10c86fb076b 0x4f413cc2791069 0x101651289ad03f6))) (q (q (w 0x190c2e582650b6d 0x3494511440f8c92 0x7fc207837113f2 0x103e1118219043e) (w 0x103c26888931599 0x2d041b5821f0432 0x192431d82d914ea 0x9c42db440f8ca2)) (q (w 0x1046324864304ca 0x25944098cd91249 0x43222dc8a912b2 0x2d2086c4470872) (w 0x194431d836f0446 0x139442d44638092 0x190c5668d310e16 0x17cc22d44858c92)))) (q (q (q (w 0x263c59d878f141a 0xa7438585bd09b3 0x114407689e08a63 0x3b632486430b72) (w 0x100438c8c9d0911 0xa24085845701da 0x29244d685bd0976 0x2cec35884d90e6e)) (q (w 0x12e453e829d131e 0x1654284853109ea 0x8641b681e70a5e 0xb54167848502d6) (w 0x193431d840f08c6 0x3b601180490ca2 0x12407681430169 0x172c4e98410816b))) (q (q (w 0xdac10f821910de 0xb64328863b1682 0x3494033892681db 0x3b40a188151076) (w 0x196c0c2890112b6 0x19e0118049016a 0x2d6332865b12bd 0x3b645281bd12a9)) (q (w 0x26b408581bf0511 0x19e03380b50d62 0x6fe45583371075 0xe4c27083fd143d) (w 0xc841db438f871e 0x87c084839382da 0x18ec16c8a751682 0x12459f86510c92))))) (q (q (q (q (w 0x18ec1c987dc876f 0x216c3be440f8ca2 0x18ec64a836f05aa 0x194432686490c86) (w 0x227c1c7885a88c7 0x118c10f8223159a 0x193432486430c76 0x2cfc20783b708c7)) (q (w 0xe4c1b443b78092 0x194431d8321059e 0x25a461f81088727 0x18ec3268c9505b2) (w 0xed2242cb1b081f 0xe4c242835d071e 0x193431d83b70286 0x19e03380230092))) (q (q (w 0x194431d83211995 0xed605a8c048727 0x19e03383b794fa 0x145c242c1191055) (w 0xdb40c283051012 0x226c328863b1682 0xc1424286ea8977 0xb3c03d836b1012)) (q (w 0x864111875b0f86 0x18ec25d81ff043e 0x121644d81bd0ca2 0x1a457483db00a5) (w 0xc3c118820702f2 0xbb40fc81fd03aa 0x1a9c506847905d6 0x349408c813d0d46)))) (q (q (q (w 0x50c40487c31056 0x23c446a88571252 0x13142744053837a 0x18ec167836b0822) (w 0x26d2034c0490ca2 0x8c647887c300f6 0x8c41d382170eb5 0x24dc25d81ff00d2)) (q (w 0x6f402984851262 0x23c401180491136 0x14e033887f125e 0x118c3ad821f1681) (w 0x1a61c98651167e 0x24dc1d389671b45 0x7fc6d1430f8092 0xc3c3ad832306da))) (q (q (w 0xe4c49b80691262 0x8c02486510c76 0x8e0298067125e 0x14e48b82a11605) (w 0x20ac034cd25126e 0x24bc01181431012 0x8e024806711e2 0x20343308107123d)) (q (w 0x282a033c9591066 0x225a150c16f0026 0x7cc44a830f885e 0x3cc5ef8d9487b7) (w 0x7ce0f9830e885f 0x18cc35484791395 0x1d0c0de8ac8861f 0x89a231c4c30f2a)))))))) (q (q (q (q (q (w 0x3002242c16502d2 0x194431d84bb8286 0x19c24c813289b3 0x34944ad880d0216) (w 0xccc0f9889480cf 0xa64102810e8217 0x2dc08580f308f6 0x16545e683fd0722)) (q (w 0x99415081e70b2e 0x192446c89690452 0x19c692864d192a 0x18ec1b78369060a) (w 0x8c16284d90ca2 0xc141ed40b78092 0xe4422b842e8217 0x1a441fe804308c6))) (q (q (w 0x79c2978597179a 0x8a4132832502c6 0x19c05b810b1b2a 0xda4182864d192a) (w 0x1364328863b1a4a 0x10e0248023058a 0x4641148b0505cd 0x205441d88d9037a)) (q (w 0x196c0c2895b1156 0xda41828d250086 0x1364328863b06de 0x10e0248023058a) (w 0x2de326863b071d 0xa841ae8d970525 0x87c10c84d9016e 0x194401182c50086)))) (q (q (q (w 0xc54033410b8092 0x19e451895b101a 0x2a1a087cd25061e 0x6f44e481190452) (w 0x22ac40a883b11b2 0x43c32d818512b6 0x7fc085836b1a4a 0x194431d84d90086)) (q (w 0x10e0248023058a 0x42e47c8cfd1065 0x43e44a80851039 0x20ea099cad11a4d) (w 0x327409981f3810a 0x1dec3648a0d05d6 0x43c0de8b5703ee 0x1baa0fbc6510c92))) (q (q (w 0x207441d876f0266 0x7dc0fd8a6d130a 0x5c465380cd0216 0x7fc01c83251226) (w 0xdac1b7830503c2 0x1944324863b0286 0x10c0248023058a 0x20ec4da88348073)) (q (w 0x6f40f7410b903a 0x1a9c23c86a3141a 0x7be0de8cfa8267 0x5c40f78d031149) (w 0x106414b82990452 0x3494328864904f2 0x22ac17d88a483ef 0x5c40fd81ef130a))))) (q (q (q (q (w 0x106414b82990452 0x194432481f70216 0xc3a085cd25016a 0x42c182836903fe) (w 0x19c69286510c76 0x12401182c5016a 0x1e3201cc0430072 0x6140d1829901e6)) (q (w 0x34dc190840f0542 0x18ec61f83691386 0x2dc328864d0c92 0xa82021c2c509b2) (w 0x86410f8bf3151a 0x190c26c80b70086 0x12401182c50ca2 0x272201cc3b70072))) (q (q (w 0x4cc23c8305191e 0x10e328863b0d4e 0x202441581191719 0x1f0c03d804300cf) (w 0x2b1205bc2c509b2 0xc84482875b01e6 0x30fc1b489c31a6e 0x194432686490c76)) (q (w 0x36743ad410b858a 0x226c0858219043e 0x1243288643016e 0x19a05bc92f1256) (w 0xc143e18d250266 0x18ec1b783690286 0x42e47882c50ca2 0x24dc5ab86590d61)))) (q (q (q (w 0x18ec0a1836b060a 0x6f416286510c92 0x24bc44d810b03fe 0x4cc11889368267) (w 0x12444d810b03fe 0x23c405b8931125e 0x134a085c0390046 0x50c182896714fa)) (q (w 0x18ec1b78369126e 0x1d6a099c0490ca2 0x50c1d382170726 0x2024415813300d2) (w 0x24bc05b89310216 0x8c162803911e2 0x1b12011cc6b0092 0xd24100403989c6))) (q (q (w 0x1a632d8185111e 0x4c007893d0e05 0x138c2c78a230012 0x42e6978a8e816f) (w 0x61438d80690135 0xc9413881ff0216 0x78469784d91a4a 0x12431d836b06de)) (w 0x698ca2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(15,17248731222),(17,128657826979934),(20,133606435250206),(21,9076870067985174356103),(22,8781713157805590528043),(25,516126),(28,8671001163217937866938),(32,7822338328240803946633),(33,5821603735843010713718008765177870),(36,122608432652382),(38,117570471193471488694116358),(40,12802616916633994494044),(41,309517352129150440664941699086),(43,1914100217960824936),(46,9224444022773874024587),(48,264946977058585755172072562702),(50,1612345848116297783),(51,10551969999160961622033),(52,40047516810931516910930966022298779727),(53,13651113095330943262770),(54,68725718106141),(60,2914918864105475620881),(67,1179791),(68,9224444023324234498252),(73,609136020532996765652469596294),(74,609136020532996760151891583114),(75,79171347521552),(76,6510321694),(77,117660227911766),(79,594274090083926924079702065292),(86,1026919682966642856),(88,1053912687992094782),(89,41211057936378048837605605510747799720),(90,16107184225),(91,1508155971473081406324404238862621892994051566721533607950),(92,15704260683),(99,8965973407118686347434),(100,8966085998208613785753),(101,8523400165387373060246),(103,9445854497300463296696),(115,5192913427031299602512870553084083),(116,38689869402176441069002778),(117,1049464069583937707),(118,1080992565912535083),(120,131948912058429),(128,16174817343),(131,316941969976580752642089918478),(132,8412719703144877359272),(133,100064148856926),(134,67405547493827958780666004),(135,12482723855),(136,552179897360348958132444479634),(138,123615100178952994481725446),(143,74357903879706262973636743),(146,18740379571077933921648654),(148,4612109406824502353951),(150,1825580289944514897476308764278790),(154,1540282755446235158),(155,4990037320587101400437779282059399),(164,38689094625415645897154582),(165,255045873673483131460744527882),(168,117570471175457090184601610),(169,873790146729820294),(170,873792345753075846),(171,873796743799586950),(172,124804368777350),(174,14905419600110310195234),(175,873793445264703622),(176,873797843311214726),(183,107214464712872),(187,4237634358131484858520661792000168347207958587),(190,68723839295536),(191,10847144912192706764806),(194,2031745),(196,100066833784966),(197,508958439301955644),(198,126455112851590),(203,16616688732437931716369072554770653190),(216,616549756645836746898895462439),(223,1288131756331589646),(224,10994736881380184383498),(229,102266125508746),(230,128654404575370),(235,9224480055968939286579),(247,32341053341204886998794254),(248,75566719235055623102406826),(249,8322146319),(261,38689094508318755171516433),(274,2596388618048149642754633488375830),(280,356564514415498574931864018992),(283,564568062649862405480688976026),(284,11289668611578937106450),(285,36272091640008663909163026),(286,282270278373146871828672757766),(290,75566940623010502354051219),(295,837769598330101906),(296,94904624852841818969489439),(297,73148498426727470214742183),(303,108211921663782136115421222),(304,4612208498113751351388),(307,1572993),(313,3579091724402445123609),(317,4990074473297160896338878124073094),(318,1058470172212674698),(324,1288131754318315582),(327,75264598474127207284064472),(336,68916999794653686249390248),(339,73148240181321486027882666),(340,247607957310063223078872473634),(342,11806492703664504217625),(343,9482666886567984046215),(346,470969905499491962500187657180306317983750),(351,69823805015474982675021977),(356,7626800101776549144912080545464376),(358,9187564038827596390553),(365,15827869418528638058522),(370,8892353066758370107560),(377,7932955736791659724947),(378,114852675792886372848328764),(379,38689094629935189449990173),(380,571997213932168743173653627030),(399,13208337187767973437495),(403,56219773415463973277909050),(405,38689463614360109174997030),(409,4722848419710847377458),(411,1288079525166702606),(419,77682634589804401647902903),(420,9445854496203099398328),(431,37783396492988639789695036),(435,869298094524989600),(440,8892199938323725557814),(443,77380440041902989526106296),(444,1585329197751697487),(449,1974335),(452,1126036262795239619),(457,8228117154419027738777),(460,9482720929763512492179),(461,4650045697139245800138855306092154801573298202),(465,2535600817311215543840439949205538),(466,2068998919981883390543564107759622),(467,8228117144522013745297),(470,9224241334398806737050),(472,1121523865061171383),(473,126457260597382),(474,1080917243191853118),(477,134705141162080),(481,117657945710681),(486,348490520938479313629932789836424213299372),(490,13208386729564038815799),(495,13691871370),(496,19940752691209069401735408180678557751),(498,1630362445917470779),(502,2787928028044289053966714838805934705851465754),(507,40877614983828104445229782851685441550),(511,9224457533572756381866),(514,1072128614883401861493858451470),(515,1612413468148555814),(520,1094498969231794357),(521,12470512453668838203410),(525,133055135768722),(526,284755528955165385041016971289),(527,9224493566767822201045),(532,1080992561818869838),(535,534855084556363837423964332168),(539,75566829915520065695490218),(541,5071196684071531843221825726529690),(548,136349643120727),(554,74357424408490929508499590),(557,1414266638141177976),(562,5192913427032258923279994532061364),(564,14942159955973921456143),(565,42540346794248265431551108533418623145),(568,9777224747619054845986),(570,8412692696941886718105),(571,9187505488733838868674),(572,3481903),(575,9187505488733100589209),(577,1026919682631073820),(578,131953543487632),(591,30),(592,3023201),(598,12618090910408166268950),(600,1288077325875011598),(605,77380144655278989221503121),(606,963870386016215063),(612,194620672491619),(613,73753441132048326315131060),(614,194621209395299),(616,15705358563),(618,16242262243),(620,8892335052360128864401),(622,75566645434552035097026730),(628,37783101309056862575353898),(641,9076888082933775646886),(646,13577312604388663763017),(649,963870386016665623),(651,38689094494810157191872538),(652,15828396404006806290454),(653,891425031574052344718489354278),(655,9224493566766748197045),(657,134704335896755),(662,1080992019110232232),(663,5192910949640875522083311016345768),(667,38690090862208708990451768),(670,9445818464103182475369),(672,136353804386393),(674,1053910488633172043),(677,138004951490731),(680,8781713157805858963626),(682,38690238436155800974508092),(688,9187573055923462774873),(689,41543304083142799814752026037327388806),(694,42540346781867655633347926826602070189),(695,133606165790750),(696,130307833036972),(697,131957301805228),(709,1292567181137362958),(710,15906709713),(721,9261387053816065310918),(742,1360178900847902734),(743,77380440041889244422537397),(744,134706416484532),(745,136355885252788),(750,609139646351094299023111520422),(753,8523395679932774801543),(757,4722929486155689213981),(759,1855545175393927247),(763,8855464075063215849584),(768,9482720952853525373111),(772,93695994050526330485137430),(783,77380440041904088030912693),(784,38093887980256072224268090806827256556825392668703),(792,1121521114201645228),(793,233105055793214),(814,27203930336646697224339496),(824,14351864145614343323654),(825,9224462037722743783594),(826,14499438098204019736582),(827,14647012050793696149510),(828,14315123789751604543522),(829,2312442300355490579888528234397714),(830,14942159955973048975366),(832,15089887040847405711394),(833,3449143),(834,1094503917571219657),(835,1292567181137330190),(836,3547451),(837,4612122900030191558685),(838,117112015749264),(839,14499591230488700059682),(841,3481873),(842,2535600816102142132265419658395682),(843,68915893003520062491336849),(844,594245071879327059109264850984),(845,28412044346381002741039118),(846,5235023933),(848,10589007627788848300124),(854,14647165183078376472610),(855,77380144857965164930506928),(856,237503102304318),(857,6604510890821396422682),(858,3186983),(859,77380218644942008853446839),(860,810742502202212376),(862,3578961118364319547423),(863,3318099),(865,128649974784093),(866,8707921672963121193146),(867,1108016365787996355),(870,77380144857964062533091501),(872,9224493566767821938869),(874,9445827469656861687998),(877,1153058410315161816),(878,544988887534764094),(879,18740379571081232725098518),(882,3547447),(884,37783101309053561691414554),(885,32341053341204886864478222),(886,3039547),(888,13872496542762679066649),(889,80273610948638),(892,1360165706708418602),(894,3547457),(895,14942313105852063088706),(896,963839046244343894),(897,1035908187906162790),(898,1089970077414260850),(899,1010196855158188369478356107330),(900,9224444022772263690413),(902,11585073225236054728730),(903,2842959),(904,2810191),(905,3481935),(906,3514703),(909,9187577549626411516057),(910,609140252769575154231828430995),(911,2842967),(912,3449175),(914,3514711),(916,1103504516803109003),(917,8892402629997260972201),(918,2842911),(920,3514715),(922,1126032413765951674),(925,1053941280395296874),(926,38689795660256485684404272),(927,75566940623010503427842231),(928,173181672079422),(930,1116991675178483832),(933,3383655),(935,3449191),(936,38689094571372448489619473),(939,8892357580805304238225),(941,98967590600800),(942,11806479209908455063608),(943,3383659),(944,3416427),(949,9224457531373464854711),(950,1026919682631098536),(953,309521583996834513706558095408),(954,16712130787),(955,125903880405126),(956,9445854497302812229801),(959,3039591),(960,3449203),(962,5071211540861610831149785899483308),(964,98967590600782),(965,131954281414705),(968,126456051646503),(969,12987070839973862948894),(971,10551974509357457203214),(972,11585118287070851473434),(974,41377110018848362296383872071118454953),(975,27808651491856697866313753),(977,3959676955),(978,4722789856972907184176),(979,105565801316521),(980,38690238436163497690366014),(981,230906032537662),(982,10551960982615656488974),(984,73450729899649374644265137),(985,616568497394428303842087452840),(986,563003285842673695),(988,747786514375139104973186793486),(989,136347495702621),(991,563012082137047099),(996,131951059542065),(1002,684627416971264024),(1003,1116992773347090489),(1006,9445602264933125718176),(1008,42540346781867655633347919128812691601),(1012,9187586540330844307622),(1020,77380440032896890051510454),(1024,10588710354475488264218),(1026,11806997141457788715064),(1035,215419702899913913437641719833),(1036,94905288935628472513347613),(1041,41543405515000276848358277720684437671),(1047,7181434955),(1055,10551974489564368805902),(1057,837768498281513018),(1059,864790096045736000),(1060,837771247530205330),(1062,80273610948686),(1063,11585037197538614534194),(1064,963869287847886934),(1066,80273610948698),(1068,80273610948704),(1069,1026919683100868776),(1071,2454431560583041301546289728946210),(1075,9076834028190623522963),(1076,73451062139201084953149578),(1077,131948911779867),(1079,98967590600828),(1083,819735405792378934),(1085,609139950058306742975678816424),(1089,1657386792527921249),(1103,75567014418993997520732338),(1111,77380476696670666726195373),(1129,3121499),(1133,8966189605742276329642),(1135,316946805790544188548804231224),(1138,9224493566767822160050),(1139,9224480055968940073138),(1146,11437499272096421175334),(1155,52174511276858908223245567086349860904),(1156,4990074474203855261034456775270568),(1157,42540346794248265394824277761535140007),(1160,13651108587333000773682),(1161,9076653872110431019174),(1188,77380440028378443594170535),(1192,1117019161626460249),(1203,79172421287985),(1204,9187564047075141615785),(1205,196819561537603),(1206,196819561537571),(1207,1026940026280878283),(1208,3383583),(1209,2629919),(1210,11843233067773446012950),(1211,26599578080276728162492430),(1212,1117019159009239136),(1213,316941062212147251711515475982),(1214,6107389979),(1215,128101762514974),(1216,3449209),(1217,1094503917638443206),(1218,3383599),(1219,36574175471427285135327257),(1220,837719562362544155),(1221,2892063),(1222,279803768798023857342672789526),(1223,227057741840446),(1224,38690090862203211029659704),(1225,9445602264932789231673),(1226,4722803383716721393726),(1227,576514084926324798),(1228,3481959),(1229,77380329298373305923993689),(1230,9076653868811560493206),(1231,6288294711656125772187620891418651),(1232,15200693644017212915768),(1233,1445689568467959822),(1234,36574286196931022201487422),(1235,9482662382968356880552),(1236,4612194984016132948030),(1237,1288079526509109279),(1238,3547423),(1239,11142297325370740178986),(1240,16617195810009183558124995084640542726),(1241,9482720931412847288470),(1242,37783101309037069017153550),(1243,11806492730053186011192),(1244,235304079048766),(1245,47524890792546073035313874262689046542),(1246,2028404388097315963407476342210566),(1247,9076653869361650884631),(1249,1826903),(1250,103367400792108542938767439),(1251,95),(1252,11142315339769518096398),(1254,8965991420966902775942),(1255,282280554095039643588122443794),(1258,112163810541709),(1259,14020088512500382261301),(1260,1130536013192077488),(1261,1657391190910009385),(1262,633898146676441622812617474182),(1263,11179150281119902154766),(1265,316932297389292601655242932250),(1266,77380440041898040649777305),(1267,316941062212165266110024957966),(1268,7932955736791659724950),(1269,100953939833754847493406734),(1270,3357573160184251146254),(1271,4990042283832164522273647671738536),(1272,1292603468309839964),(1273,1269895),(1274,3514721),(1275,77380144857966262495871120),(1277,11437787504121773080598),(1278,38689426680333516788973582),(1279,77380144655278989221634208),(1280,116009685147786),(1281,3121473),(1282,1094504467595583690),(1283,3383643),(1284,2892123),(1286,3416379),(1287,2580767),(1288,1058452027854921882),(1289,609125139241249915721521119366),(1290,10588710352276196474902),(1291,10588949062300115591190),(1292,232759326963731768409197854742),(1293,77380476921880338063147198),(1294,28411823044005510452027406),(1295,77380144857965164930662604),(1296,37782916796576828725092408),(1297,38689426680319771282898958),(1298,3547439),(1299,1544768760270077966),(1300,960671696029278924051612762146),(1301,2892119),(1302,3416445),(1303,3514655),(1304,77380440041904637719543961),(1305,9224480055969141506226),(1306,77380440041904089104580789),(1307,51512655909540444334442832024140300310),(1308,1004406083547447435),(1309,77380440028388890766655667),(1310,1121528813870096557),(1312,1094504467595583658),(1313,3383631),(1314,2892111),(1315,38689205319407381053489166),(1316,3416411),(1317,1121524408642306150),(1318,2744607),(1319,2914900849706966138897),(1320,1288079525166702614),(1321,1094503917571219669),(1322,16644055070),(1323,16644964481),(1324,569508638730345775145205293104),(1325,1572927),(1326,1523775),(1327,4362575931),(1328,13208413754460270542886),(1329,1089999759597133854),(1330,1053905541636317280),(1331,74357424264358697190621235),(1332,6442704923),(1333,1126035163082170578),(1334,3468204079532310970382),(1335,1130538209128112274),(1336,4722789855321559056398),(1337,9224241334399477915818),(1338,1153058410315161784),(1339,9445818464105934692528),(1340,3481969),(1341,67962582286409492337425954336621699086),(1342,93),(1343,9224444022772263788717),(1344,131957301846188),(1345,2596457946922180315549132560752669),(1346,6442590223),(1348,1121528814205984976),(1349,6494024117452704669832),(1350,619040748924436592453989343410),(1351,70375254507582),(1352,126456253825191),(1354,126456051744807),(1355,103916332589228),(1356,15200693644016407478328),(1357,9224227823600730022042),(1358,75566645434552035097141421),(1361,2028404384168011861222355525255174),(1362,264949393987766173110248816646),(1363,4722798880115080290326),(1365,3416435),(1367,4722659249833994698766),(1368,1116998270905163831),(1369,633883637795511625313502494892),(1371,16242229475),(1373,75566645434563577821487243),(1374,9224444022773874122891),(1375,8228117154419229171866),(1377,3481963),(1378,74357534944823139447939222),(1379,3357573160184251146257),(1381,14020088508102268911676),(1382,124806650757288),(1384,1657393389933256752),(1386,8412692695292619317442),(1387,9187586567272771813577),(1388,113643749955257344492765209),(1389,4722789855322700070950),(1390,9445854497300932919401),(1391,5192913427032332746305430307406024),(1392,1914089222441615402),(1393,1080994768224805051),(1394,609136019573621941037096419462),(1395,9187573055923462799573),(1396,16616688732438838669006218255830958086),(1397,77380440041903539349029076),(1398,1094477526070509718),(1399,75566829699320892081127578),(1400,74357904023836845151535251),(1401,9445602264933327020192),(1402,1076466426163077280),(1404,1157528470878044299),(1406,10551929457416385806361),(1407,1094498968359362743),(1408,936845488912662543),(1411,1121530463808970968),(1412,37783396492988639521259576),(1413,38689094629935189986885658),(1415,4612122917624525439038),(1416,9076870067984033980582),(1417,26296350451642499535708185),(1418,11806479192865823457309),(1419,13356005721448725102666),(1420,77380440019383342121746608),(1421,136345952174142),(1422,38689168425902737738407950),(1424,5192893617573409715541315226566829),(1425,4827795386404672313381509469323434),(1426,9224475523229637058730),(1427,10551960980964509982742),(1428,77380329325406451110731959),(1429,9445827471305524863159),(1430,515043509127709532471063355532),(1432,41543405507569914906256401267074433193),(1433,8966176068551893532811),(1434,8523395679382683443335),(1435,77378373754333814680977553),(1436,126455716831366),(1437,228707009282110),(1438,38690238350587407786033181),(1439,1085473625619144864),(1442,15052993570294320398402),(1443,15200693646216236204092),(1444,73450914385104509913620614),(1447,1441220604597854256),(1448,38689094494807957900247062),(1449,609136020754362200886062153922),(1450,5192915903819179486774791354597557),(1451,8782892482311267358370142206951466),(1452,15975159621249294188566),(1454,74357424264358697190703272),(1456,9076883579334148505766),(1457,819738700904062999),(1458,74355948493303753804660886),(1459,1909594969065898043),(1460,8965986915168185295014),(1461,77380440005868694613459113),(1463,86441664482188445838729241),(1465,1004403884255756423),(1467,73449364840587920070254731),(1470,42540346794248265394824277761535148199),(1472,12765561280205473407007),(1473,8965973406567789445267),(1474,74355948497810652570984617),(1475,75567014418993997520994514),(1476,4722789854223926706202),(1477,1121529913046163637),(1478,10551893428619366842385),(1480,1441214007528054809),(1482,1121530462130938039),(1483,93694961032856553415557151),(1484,1121502422705299632),(1485,9445602263833748349104),(1486,4722789855321559089174),(1488,316950433268988321034756644893),(1489,708130114515660468784554287129),(1491,517286693199637728055689100903967705489437),(1492,1666430276203339858),(1494,9261310487122358526118),(1495,12765709898993713274909),(1496,77380476912867640646025399),(1497,2535581007851665260734022372622370),(1498,633897842784590576046266646672),(1499,8966153550553824026792),(1500,13577366650333239771233),(1502,77380144857965714686214317),(1503,1504255607157899278),(1504,8634080632579617603756),(1505,114852565094406983399596124),(1506,74357867130349248629604550),(1507,1085494518957662409),(1508,1666456668710273139),(1509,9187550532427432255689),(1510,9445818464107209760944),(1511,8892402627796627103889),(1513,37783101309056310470483994),(1515,1378133375638200343),(1516,73450914367090661696921773),(1517,636374631107066062208838852786),(1518,299610809426589934044477620249),(1520,38689795678270884193886273),(1521,614092617278964055144869986470),(1522,614092617463395456637170278578),(1523,316941969976585256241717264406),(1524,15200693613227263066160),(1526,633900564823282805945486737575),(1528,940873120095347681622732800057),(1529,8412557571359201657000),(1532,9445818461907851092169),(1533,1094477526137757862),(1535,11806492730053186011196),(1537,41377110001486067257503549450413916220),(1538,576514084926357566),(1539,9187347847901661814960),(1540,74357719601440902302056616),(1541,9445854497302811967577),(1544,77380476948898637292486846),(1545,6510198846),(1547,77380476935391137213694142),(1548,75567051312481046032531646),(1549,4612122917623384465456),(1550,9187586561773535764633),(1552,2535600817311215543840439949131810),(1554,619043166665386350070759588010),(1555,96718788228421268288233497),(1556,38689906390261073732845630),(1557,1657393389933232205),(1558,9445854495651665469621),(1560,134706416484541),(1561,609138438975003871661199663319),(1562,12322888965331752706065),(1563,86441664369585258934517785),(1564,2974049),(1565,9224466514930870706330),(1566,75567051312482143866151093),(1567,9445602263284059603117),(1568,37783211921949166332739613),(1569,9187573052624927908041),(1571,13208386729564038815782),(1573,75566645434563579969224842),(1574,9039931532844889342146),(1575,1121528814004134022),(1577,75564874335441877667602579),(1578,1121528814205984944),(1580,9187586561223779950761),(1581,111829918476942290041921591),(1583,564559297457987292910505246854),(1585,14027415690),(1587,4103685607050573144770240365492100334479089772),(1588,77380439803184168843010208),(1589,63),(1590,1126030764498788578),(1593,12885426191),(1596,137454927306981),(1597,1906774311216278323433512003518490),(1598,93694961032856553415557145),(1601,20771357884727134605769876034910633998),(1604,819746951604134034),(1605,28723642430),(1606,77380440041898040716959913),(1608,134706416525492),(1609,633900564823273794347313070260),(1610,1153054011731779760),(1611,104575551798932480008347677),(1612,9445854489604351525047),(1613,126452159406151),(1614,12482887707),(1618,4612231007314721095705),(1621,114852675792881974466011165),(1622,282280554095039643588122443803),(1624,609136020754362200885390655622),(1628,819754099772031030),(1630,1562800753046274062),(1631,8412526040113757872262),(1632,1117019159747502185),(1633,75566829699321442105467050),(1635,6442704911),(1638,75566645439072129009533100),(1639,70427603630808318149271692),(1640,8966180598543021457585),(1641,77380440041898038904946869),(1643,9224227824150619963539),(1644,11585118287072999202845),(1645,633900564306530746712261566614),(1646,10551947471814895312910),(1649,1896072624640639014),(1651,35063091988392191936053318),(1652,38689795660237241277792270),(1653,114912589840528),(1654,105565801308337),(1655,873796744135131270),(1656,619044377546731985943639015570),(1657,16616688737389691836617105506075492358),(1658,74357719596934552016568454),(1659,8892402627796627103920),(1662,3468343696618787430422),(1663,75566719235055623102365866),(1664,16107184224),(1667,1153056759906500728),(1668,10551960991961706651670),(1669,1288072928298262550),(1670,9445818439364909662381),(1671,12483739711),(1672,11142189238979213443089),(1674,470474041341868429699888398482),(1675,13356005721448725102651),(1676,12618662935181344309270),(1677,126456051793959),(1678,75264709154593298808848550),(1679,114852675792886373922201660),(1680,9224444022773874532522),(1682,1179663),(1683,131953878499355),(1684,98967590600734),(1685,1855553422804975664),(1686,38689094494807406533615630),(1687,1491007),(1688,75567014418993997520773298),(1689,4722789855322297384974),(1690,4722789864669488341014),(1691,77380144857965164930400428),(1692,9224227823600260194458),(1694,13355924648408021327914),(1696,1116976276981882908),(1697,1116976276981891161),(1698,102260823253050),(1699,1860038328452726798),(1700,282281160255261575416230772770),(1702,9076856557736384053414),(1703,12214599743),(1705,16175194339),(1706,57430913249737598987067539),(1707,117659958689855),(1708,77378373754335464955224224),(1709,131953610063935),(1710,10588994098295986184221),(1711,9187347847900856393888),(1712,1053911039865626654),(1713,10551970007407298600986),(1714,136347831435357),(1715,10403111050),(1716,837769598330101899),(1717,8965973407118686306474),(1718,1657393389933265000),(1720,1157554862378729611),(1721,52780517810203),(1722,111225898316026438285582384),(1726,4722789864670293901326),(1728,609133904949705917202643214502),(1729,9445854489604351516841),(1730,619044982120398827690309132471),(1731,104576031423286146071388186),(1733,1049431082355728518),(1734,9187577545228230860983),(1735,9187564022332975931565),(1736,9224286372045354655914),(1738,7932955736791659724953),(1739,122607828672663),(1740,1076485117055426698),(1741,8965973406568729206950),(1743,77378373754336013972668561),(1744,12322888963682485264398),(1746,614092617278964055144869986343),(1747,3948013091778749259793),(1749,27717009470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288c47e890911ed 0x200c345865b0466 0x225443c8901104a 0x87c324806903fe) (w 0x3494328863b06de 0x1240118d2f09b2 0xba415481fa80d3 0x1a9c506847905d6)) (q (w 0x202408c8b8d0d46 0x21fc44d87c31056 0x24a442b88d511e2 0x34bc26c8d2500d2) (w 0xdbc0ff836b060a 0x1a632880490c76 0x1b1467f84e30ed9 0x4ce3268643159a))) (q (q (w 0x18ac44780e912c5 0x6cc1e985530ab2 0x190c4be85170916 0x1e6c4dc87310c9a) (w 0x28bc1448327131e 0x29f408685b91372 0x190c138826504de 0x18ec1b583050c92)) (q (w 0x2532086c0b50ca2 0x15642c388891446 0xe5c0d98d4d0aa6 0xfc41f981f907a6) (w 0x18cc38a8a2514f2 0x192432189b90d62 0x6a40ce8d250c9a 0x12e40868133074e)))) (q (q (q (w 0x7fc1b581e10046 0x34bc328863b06de 0x43603480b50092 0x1ac459d86890c41) (w 0x3a447e86490c86 0x240441288ef0256 0x2d4086889510f2 0x194431d836b060a)) (q (w 0x4360248d2f00d2 0x133c20882bf0265 0x245c09580e91266 0x20ac0428a23125a) (w 0x226c49b89310cb2 0x1a408688f110fe 0xdbc18281e103fe 0x8c328863b06d6))) (q (q (w 0x29fa034c0491a5e 0x190c31d856913ee 0x1c6c04d410d8c9a 0xc9428e82711936) (w 0x18ec1b4810d079a 0x26e328864d0c92 0xee401b825508e1 0x21bc0e9801b032a)) (q (w 0x23c04881f903f6 0x26c0ff821f0432 0x293c353869308f2 0x205441d8119027a) (w 0x21b44a389010f9a 0x196c0c28d071156 0x18ec39a810b0cc2 0x8c07e86490c86))))) (q (q (q (q (w 0x34bc03481431a4a 0x1eb43fb401b8092 0x28bc14484911a8a 0xde69289b9180a) (w 0x23e08c83d300f1 0x50c00d80b5006d 0x6e0248d2f00d2 0x133c49683a109e5)) (q (w 0xc943a48411099a 0xda40868ae90d02 0x24cc0fd81ff040e 0x6ec0da822b0552) (w 0xc5417582e90e1a 0x14cc328863b126e 0x21fc46a88571252 0x23c43e188091136))) (q (q (w 0x353428485848123 0xe5c2a9892d0ab2 0xf4c0d9817102f6 0x1e40fc81fb149e) (w 0x11e4048893112ce 0x1a9c506874f14f2 0x19c08c86a30d4a 0x226c40487c31056)) (q (w 0x349400d88f110fe 0x192432180690286 0x12469780230c9a 0x19e2718ccc8037) (w 0x20e441b806d06bd 0x23f2034c83b0fee 0x1b643c8c9d01d2 0x2252048c0851af9)))) (q (q (q (w 0x133c034809100da 0x29fc1ff852f07a6 0x190c54b856903b6 0x193464a82d505b2) (w 0x18ec111836d060a 0x120a036c1430ca2 0xb3c16a886f0bd6 0x1a2048c2d9030a)) (q (w 0x1a641d87f7062a 0x1a453e89f10f59 0x126436e4069830a 0x1a43fe88ab1152) (w 0x2f342978ceb140a 0xb5404885690b2e 0x18ec3268c951a4a 0x6c16c818500da))) (q (q (w 0x1a602480231a5e 0xdc456680b71999 0x349403481ff0432 0x1934324864300da) (w 0x61416782d51a5e 0x124011801b05b2 0x16fc502893280d3 0x14241f885f307a6)) (q (w 0x165429787130f1e 0x8642b48633131e 0x20ac49a875b010a 0x1a449b892b11e2) (w 0x8c326863b030a 0xb5416c829d1a5e 0x1a6024801b059e 0x2741f1803f07f5)))))) (q (q (q (q (q (w 0x318c053403f8146 0xfc02f808b004a 0xdb409981e514fe 0x1934321863b0286) (w 0xb3c16a80230ca2 0x96024801b00d2 0x120c2ab808f002d 0x1db40048013001e)) (q (w 0x34a45668ccd09c6 0x193432188430f12 0x1f0c08c8750802f 0x23c444d882b1012) (w 0xfc52b8036807f 0x1a452b8d2f004a 0x96024801b05b2 0x138c3b6800f04f9))) (q (q (w 0x190c10b8acd199a 0x30842d240378c9a 0x1624668851511fa 0x1e440b982a90b0e) (w 0x21e447d88ff1202 0x53444a88c911e6 0x1e040fc81fb07e2 0x1eac5128a790e26)) (q (w 0x13140ff86b10c66 0x78c384854f07a6 0xdc692822703b2 0xb3c0348a57004a) (w 0x190c00d82d905aa 0x12469780230c9a 0x2cfc64a81088037 0x50c11183a70726)))) (q (q (q (w 0x233a012c64d0c76 0x19343ce82cd08f6 0xc840848b1b006f 0x30fc32889c306d2) (w 0xfe31d864d192a 0xfc02fcb1d1011 0x127c0848037030a 0x30fc1b489c30642)) (q (w 0x18ec3268c950ca2 0x14ba01bc0251a4a 0x15a41538d9111b6 0x190c0848323038a) (w 0x18ec3268c950ca2 0xdc16c82d5059e 0x149c04a82fe806f 0xc8413487290a3a))) (q (q (w 0x42438d89e508f6 0x29d432886430972 0x87c10c86490c76 0x31b4084403f806e) (w 0x1a6566864d0c86 0x29f4602805f1055 0x9401f81851a4a 0x12469780230036)) (q (w 0x9f4636876c804b 0xfe566864d0c86 0x9402fc2cf00d1 0x8c01b821f0432) (w 0x9600d80491a5e 0xde190832300d1 0x1b60e28d910e11 0xdac1b48143044e))))) (q (q (q (q (w 0x1934321863b006e 0x6c02480230ca2 0x291c609408f804a 0x20ac3a887c28123) (w 0x11441cb809111e2 0x16cc0a181031a4a 0x1c242ab847506da 0x36445718a7d153a)) (q (w 0x1934324863b0972 0x44c0b582d914ae 0xbf416782a71422 0x17c3288643038a) (w 0x34bc011808f006e 0x6e012801b0092 0x1d4202fc143074d 0x24dc3e18a690cb2))) (q (q (w 0x29f41da88f11262 0x34bc00d805f004a 0x162200dc049093e 0x434150402592f2) (w 0x23e326863b192a 0xe6566803910b5 0x23e132808f03c2 0x13640478d950971)) (q (w 0x8c00d82c50ca2 0x99401c408f8092 0x19440f084b91b2a 0x12400d82c50046) (w 0xfc452287928073 0x246412883b106a 0x28341f882e91129 0x4f420286a30e2e)))) (q (q (q (w 0x351c64e40959a4a 0x24426080950e6e 0x2460a18d25016a 0x20ac3e18a6900f1) (w 0xf4c53e809111e2 0x9940b8801714fe 0x3cc6ca82990452 0xe41b781430972)) (q (w 0x190c31d8305011e 0xb14328864d0c92 0x124011801b14ba 0x6fc32d84c0802f) (w 0x1b3c51789f50512 0xe669281fb1a4a 0x202418a88010f59 0x226c4158a69126e))) (q (q (w 0x5c46928a7d0072 0x3cc6ca82990452 0x50c52e86490972 0x5c1b481ff06d6) (w 0x12400d82c50c76 0x1b403440178ca2 0x190c25c8d95047e 0xdc1b486510c9a)) (q (w 0x8c328863b002e 0x5e024801b058a 0x58c01bc1650649 0x27f2034c0170073) (w 0x241449b892d0cb2 0xa62036c8f11262 0x1a41b4819d1b2e 0x194432482c50c76))))))) (q (q (q (q (q (q (w 0x1a6024801b002e 0x11d4675838d085d 0x155c6908cf706fa 0x2adc1b482ef19fe) (w 0x9240ce81a30342 0x3cc6ca82990196 0x193432486430c76 0x17c0b381630ca2)) (q (w 0x5c03484b9058a 0x5e02480230036 0x4ba00dc3231b3d 0x2daa011c2ff1472) (w 0x1934324863b1866 0x3c00488548093 0x2ea414b40698026 0x2464a085f6811f))) (q (q (w 0x2563ef846d11fd 0x7ea034c91b00d1 0xe5c6a6409b9376 0x236c0ef8a04816f) (w 0x1fd423689648197 0x200c24c890081d3 0x9042678b5c8207 0x123c074410b8da2)) (q (w 0x117448a410d8982 0x350c26141338fea 0x43608684c2832b 0x11920d0cca51071) (w 0x5940ce81a91b36 0xb0c4ff41b58586 0x23bc03d87c08377 0x74c10781fa83a7)))) (q (q (q (w 0x2f8a0e9c9210f82 0x244c2ee41f78516 0x8166358a8e8403 0x81e463848f1169) (w 0xa5414b818701f5 0x19b4683422796ba 0xd9a115c85b0e8a 0x19b46344255842e)) (q (w 0x151c434426f8682 0x219c05d8b8315fe 0xa5c0c180fb001a 0x9246cd811f1656) (w 0x2edc6a98d8484f3 0x1864337876b1656 0x133c1a342898bc2 0xc8c5ec42938daa))) (q (q (w 0xaa63378c16854f 0xafe2f285791651 0x178414a84fb0b75 0x4ec0428c9c859b) (w 0x185c15442e7827e 0x656086819485f7 0x1e120dfc1bf124d 0xc3e15e85e110b6)) (q (w 0x18d410c86cd06d1 0x4ac49343278c82 0x208c5b443719156 0xa9a1bec1650bc2) (w 0xaf43c242a78682 0x13ec268438f8bc2 0xa5c57682c71b0a 0x92430c85e10682))))) (q (q (q (q (w 0x3d407b81588727 0xb9e63582e68743 0xb1c1a08cdb08c9 0x25943458812874f) (w 0x6f44ad43b59152 0x363c4f743b79156 0x19bc1a082c714ea 0xf6e3378d0c8773)) (q (w 0xff61a0823f1519 0x28440e28abb02bd 0x594235440595c6 0x317a207c66f0586) (w 0x1046007816f0012 0x142c20cc98f1531 0x22844c388a4885f 0x6741b444639152))) (q (q (w 0x2262235c29516ba 0x7dc69844719a8a 0x148469b41f78bc2 0x19bc0b1821f08eb) (w 0x126653c8bb88907 0x2ca266c40f0771 0x15cc007838b0192 0x138c26785e50712)) (q (w 0x79c0f183668167 0x2f8c0a98d710166 0x19bc31c8341099e 0xe642f286350712) (w 0x13146d240b3855e 0xe660de84e915b6 0x1e6c3b0822902ed 0x5de4c78b3b0666)))) (q (q (q (w 0x9ee31c85e504f5 0x2262269c32506cd 0x13a63fe84d98236 0xe9c138810504dd) (w 0x14741a483b108ca 0x14741d844f38bca 0x31ac3a0845a89eb 0x9ec079829888b7)) (q (w 0x19b415780b30306 0x9ee2f283410daa 0xd042428271180d 0x2b34033885a855f) (w 0x121630b8b5d0482 0x2bd410e887b0649 0xd0435b836b06de 0x58c10e84d28a2f))) (q (q (w 0x94c2ee44d382ca 0x16fc68f425396ba 0x2c9c52888068a63 0xb340078a008a6b) (w 0x341c59588af07fa 0x92414b8619057e 0xd046cd81830bca 0x14e62ad87a8859b)) (q (w 0x1f7a096c40b0259 0x13ec44f4547810a 0x9246cd8b2b07fa 0xafc2f283410c32) (w 0x15fe0a18b368acb 0x284a2c2c9df03f1 0xc8c12a45878392 0x1094221848084ab)))))) (q (q (q (q (q (w 0xd242d18bf9074e 0x13542f284f50a3a 0x1fbc22e890e874f 0x168e2df89a48887) (w 0x1f620fbc4cf03ed 0x57c187446388c6 0x178416182c70712 0x15e40fb45b18eee)) (q (w 0xf2402241f78c2e 0x1daa051c09d0146 0xb1c26682bf074e 0x2ca21d3c66f0bb6) (w 0x6bc6c543c98aea 0x5e25180168b8f 0x1fa2063c343018d 0x175c62c44a38bb6))) (q (q (w 0xd2633583488bd7 0x32a2f6c27716c5 0xcd417440cb8af2 0xbae19a82ea85d3) (w 0x2062176c33505d9 0xcd44e44579866a 0x47e1a1811e8bef 0x30f230ec6190e7d)) (q (w 0xcfc5bb463d8c32 0x19fe2ec89e48cc7 0x2a72345c4b31b41 0x149402446918c36) (w 0xc9e32283268093 0x336a25dc66f0975 0xd0c3d842c18582 0x1a7e05e8d548d27)))) (q (q (q (w 0x33f2354c33b186d 0xd0c17c46ab896e 0x1ade19d8ba285f3 0x26da366c32d184d) (w 0x197c6ba46d18cce 0x1b7619a86ea8cbf 0x3612297cc950a5d 0xd0c09b46eb8c32)) (q (w 0x1bee19a89b4826f 0x31ea385c3350f59 0x175c3d94719866a 0x1cce1248bda8e53) (w 0x2dba38ec24d0e39 0xce451144b38966 0x10ee30d843a8e7f 0x1ee2255c4ab17cd))) (q (q (w 0x129c20e4741866a 0x129e254898c883b 0x15b2254c14f15d1 0x5ac3f0456d82d6) (w 0x1d4633488de8e9b 0x34d2112c4a50449 0xce409244b7896e 0x11961638464824b)) (q (w 0x6d2083c4a5020d 0xcd45d341b58cda 0x1dae53a8b7c8ecb 0x242a3b8c1651661) (w 0x12d453d477794ea 0x8c619a8230896b 0xf32202c61b0809 0xcf44cf43cd992a))))) (q (q (q (q (w 0x129625286208ef7 0x187208fc5e1023d 0x175431e461d8bc2 0x18f619d8b968c43) (w 0x1b42304c3350c11 0x196c17a46d1865e 0x1df62578d8685eb 0x103a3c2c335109d)) (q (w 0x1784375440f8bb6 0x1ca62bb87288dd7 0x12ca39ec6650e79 0xcd412844b3867a) (w 0x129e19e84a684a3 0x15b235ec3310d79 0x86c3a6456d8cd6 0x199e3338be08e9b))) (q (q (w 0x12da3a8c32f0ea1 0x19b423244b7867a 0x6d62ed81b488cb 0x1e723b8c6190ee1) (w 0xcd4021478d82ce 0xf3633583cc8087 0x129215ac4af0569 0x13cc26644a58cb6)) (q (w 0x19bc2ed82c7074e 0x12be1c6868c874f 0x1db2279cae30b0d 0xd040dd458783be) (w 0x1a362ad892e8377 0x1ac43448cd9122d 0x1dc04d4793866a 0x50c04dc7c312ce)))) (q (q (q (w 0xe923cac341058a 0x10d4040807d0816 0x12cc28a813f0866 0x1f944d285f101ae) (w 0x215c49a88d50892 0x1ac44d6898f0f1e 0x1c1a1d2c7ab0e42 0x269432f845908be)) (q (w 0x179403b892d096a 0x1e543e189671012 0x11e44d683a50286 0x263c31986b10ede) (w 0x16fc494885711aa 0x4fa1d2c205126a 0x8e406686d908d2 0x102c1148257052e))) (q (q (w 0x26b413b8c290b4a 0xa743d587810d62 0xbe40668d188893 0xf6c22484c7125a) (w 0x24ac46a834105c6 0x814499890510ae 0x112614e87ab0e42 0x157c201822f10bd)) (q (w 0xf9461485a50aba 0x18cc56185bf098e 0x2b6a117c7ab0f02 0xc9c0b88d3703fe) (w 0x24b42bb8bb116c2 0x112444d81bd045e 0x1e3c14e85f10a12 0x24bc26a898f1322)))))))) (q (q (q (q (q (q (q (w 0x241442b88d50682 0x81449b89330b7e 0x2e8440443278cde 0xf2444d89170812) (w 0x24cc2df8905064e 0xc9e3378205126e 0x1e04066842d011d 0x1f0c03b87ab14e2)) (q (w 0xc9c2a082c50286 0x24c449a85bf0682 0x20ac49b8933074a 0x23e1028c6b120a) (w 0xff469b821f0eb5 0x24bc117889b07b6 0xa74337885711aa 0x16fc2f885091322))) (q (q (w 0x81449b898f0f1e 0x70427581fc845f 0xaec5eb815b0b4a 0xc37386c10dae) (w 0x202408b86750cee 0x4f406f80e301ae 0x11e442b88d514e2 0x1e0435889ad0c66)) (q (w 0x4f46b9819b0f56 0x17c41178533198e 0x16fc1a282771322 0x1ac44d6898f0f1e) (w 0x8e20e0c205126e 0x169c1af86d7063a 0x45c08c849d0006 0x2d1406f80e3085a)))) (q (q (q (w 0x1dc25a8a71027a 0x117c0a187c31012 0x1e040e0854108b2 0x24b435887ab135a) (w 0x23c31f86470bca 0x24cc2df83a51262 0x24a4482882b126e 0x9dc46a893510ae)) (q (w 0x189a001cc6b040a 0x23e2ad8bc30262 0x31ac3f280d7154d 0x37e102882b120a) (w 0x4f412481191135 0x26e40668a2f052e 0x1dc071c5e114e2 0xb140a187c31012))) (q (q (w 0x8141a0882b01be 0x4f2001c00318d6 0x37e4dc8a2f1ae6 0x131c29d81f509dd) (w 0x37c1d3889a822f 0x1f0c04d80771262 0x11e416385db0682 0x8144dc8a2f0c66)) (q (w 0x1f9425988f08263 0x26e451781310286 0x24140018c6b1056 0x12dc4784131840a) (w 0x11e4517809a8383 0x31ac41586331372 0x252408282788137 0xb345ae8297115e))))) (q (q (q (q (w 0xd04124861917f6 0x19b416385db0bd2 0x1b54542806c83eb 0x1f0c44d833505f6) (w 0x20ac03b80de80db 0x7d444d83350f86 0x37e10280030262 0x1f9440480d7164d)) (q (w 0x28bc06f81431056 0x7d444d83351372 0x8140018131120a 0x37e1bf85b48007) (w 0x1d2c3af8117131d 0x45e2ad865f0ede 0x2052098c765122d 0x124c3fe41f58242))) (q (q (w 0x14644dc422f9132 0x20ac2a087e501ae 0x330211ccc6b120a 0x8e213cc4191612) (w 0x2ebc4044239840a 0x245c20489b90e62 0x7c49989371056 0x31ac102834106d6)) (q (w 0x29f41af42bb858a 0xb3649a8933126e 0xb32193c07719b9 0xc11c82bb060a) (w 0x1c1211cc20518d6 0x1d6a15dc3230642 0x7841a08321036a 0x4c6098880886bf)))) (q (q (q (w 0x2834524889b126e 0xcd44c78b3b0f36 0x814499835f1136 0x19b41a082c706de) (w 0x8e6001823904de 0x3c00981530945 0x6d40b7822b0012 0x29d42f483410642)) (q (w 0x78433682c70bb6 0x5940d484648013 0x35cc0a0416f8bb6 0x26e4517882b00ee) (w 0xa6444d80cd066a 0x8740ce87c317f6 0x8141a082c306ce 0x6d611c85e10006))) (q (q (w 0x186406381d9071d 0x8c4497435f8492 0x226c10b806d0463 0x7fc49b89310eb6) (w 0x1b5449c830e80db 0x142c568873b0c2e 0xcd45b3841914f2 0x24435c884308c2)) (q (w 0xd04437874510a2 0xb1415e829d0472 0x275c26b8d48874b 0xe9e2ad8d1713b6) (w 0x6d42f0820500d9 0xdac1b6835f057a 0x1b611c80030682 0x76434982930399)))))) (q (q (q (q (q (w 0x2cea0e6c34106c6 0x156c29d876118d6 0x180439984c5125e 0x2be40d981cd06ce) (w 0x81449b8249018e 0xe6432f892c839b 0x29e419a89350ab6 0x16ea1afc93116ce)) (q (w 0x133c14b8227017e 0x1d6c24282410166 0x178431a86390682 0x334401240b386c6) (w 0xd7c49780b303c6 0x29e431c800303fe 0x178449b889b16ce 0x2ce10289310472))) (q (q (w 0x7dc113c3a7125d 0x73c20c89790a16 0xa74162830f0a82 0x2b0c3cd80b306ce) (w 0xcd45b3898f14f2 0x24dc49881cd1136 0x18d449a892b10ae 0x1674001820500da)) (q (w 0x1d6a036c1b50472 0xdac1b682bd0432 0xd040da806d0cde 0x1a4a036c003040a) (w 0xccc4aa40b38aca 0x78401b41b5914a 0x8e403683570166 0x226c3c98808806f)))) (q (q (q (w 0xc3e49b81cd925e 0x8e403683570166 0x4d4466435f840a 0xdc28b8bb4826b) (w 0xd5c059835f0daa 0x8e42f080030682 0xc8c1c7403780da 0x226a1abc2490c32)) (q (w 0xdbc1ab835f840a 0x1b40018341006e 0xf0c3b943638472 0xe664968935125e) (w 0x139c49a8857044d 0x263c3cd876f0732 0x89e19a8b3b0ec2 0x1fd440a8b131075))) (q (q (w 0x89a1ccc915076e 0x73c14e859d040a 0xd8c16183a50732 0xdbc162823906ae) (w 0xc0368305006e 0x349c17542278682 0x2834182822701da 0xd5c1b183351676)) (q (w 0xc1a0803706de 0x273a113c23900da 0x345c4eb80af09ae 0x156c19981bd05d6) (w 0x1bfc24e8caa8733 0x10640ae85150d2a 0x2b6423085c50b86 0x237449d880d0fda))))) (q (q (q (q (w 0x1e3c1cc890d10c2 0x1d84506898f0f36 0x116a1d2c3351676 0x96c656440386ae) (w 0x1fd456c833305d6 0x251c48a895b076e 0x8241018403074a 0xa74182859d04ee)) (q (w 0x28344c7878f058a 0xdbc1ab83351676 0x8e403680030682 0x10640cc89ce84b7) (w 0x73c23085c5015e 0x2443f78ad905d6 0x243c49f80ed036a 0x89c12d895d12be))) (q (q (w 0x263c59d878f141a 0x167413b8363066a 0xb0c14e87dd060a 0xdc1b78357058a) (w 0x8e403680030682 0xf0c4bc8418815f 0x226c49a833501db 0xd5c162829d040a)) (q (w 0x1b4001803706de 0x8e41a080af0daa 0x104c1ec82f68333 0x36435f849d0ce2) (w 0x57433c869901a2 0x17142e184350862 0x264439085110a1e 0xe743d5880f0832)))) (q (q (q (w 0x23ec19a81cf08c2 0x229404887ef129a 0x243c4708865127e 0x1b540cc895d12be) (w 0xb0c1628357015e 0xdc3ee836f053a 0x8e42ce80030682 0x1dc43ad403780da)) (q (w 0xd6c1a083230642 0x226c19a8176815f 0x1784497855b015e 0x81449b8635060a) (w 0x25e4262832a815f 0xd1c6358171125a 0xd041028bfb0526 0x24c4057803901a3))) (q (q (w 0xdc11c806d06b6 0x29e40124039840a 0x33fa012c89b16ce 0x3662678a4103ce) (w 0xc145ab81b3004a 0x1ac42f086350c72 0x226c19a89371262 0x153c0f68406804b)) (q (w 0x3b40ed81e7120e 0x9dc242892d12f2 0x24d418285e10b3a 0xcd459d8a0d1252) (w 0x3b610182091136 0x3640d98b131055 0x18e418287e501da 0x2d9c4cc8635003e))))))) (q (q (q (q (q (q (w 0x36649889371136 0x8a4076c579122d 0x9406c827b134e 0x2cec50680391012) (w 0x2bc068889b066a 0xdc1ad89371262 0x8e400182050682 0xa241af402580da)) (q (w 0x94001866f0376 0x336440440038472 0x283449b892f122e 0x9417d82051676) (w 0xcd411c83410bc2 0x168c49640038006 0x9649b89331262 0x24b201bc4631135))) (q (q (w 0xdf45ae4039932e 0x134412486190dd6 0x1b61a085e105f6 0x24dc4978979022d) (w 0x24cc498892d126a 0x24ba057c1ff040a 0x24cc49889370a62 0x263c3cd820501a3)) (q (w 0xda4182893518d6 0xfda06cc2050682 0x31ac478882b010a 0x263c07f89a0822f) (w 0x16fc4bc84b7134a 0x24dc3f2849f11e2 0x24cc498892d126a 0x14da07fc20518d6)))) (q (q (q (w 0x24d449b85bf12f2 0x227a0bbc9331262 0x186412484d107fa 0x29f41f689168333) (w 0x44c1028c6b126e 0xda40dacb33060a 0x2fec05982f302a6 0x664153838f023e)) (q (w 0x3fc12486190712 0x2ce00185e70682 0xb140ff8205022d 0x24c207fc3410bce) (w 0xdbc0a182050136 0xd0405982c501fe 0x362059c0030bce 0x254401c40af815e))) (q (q (w 0x81452e81768073 0x2be057829d0166 0x297206cc22f0c55 0xe6406c40ff8166) (w 0x7fc1018369060a 0x16742ad865f13b6 0x364102892e81b3 0xd0413b8205126e)) (q (w 0x1e6c3b786b10d12 0x3fc59d8761131e 0x2d5a06cc0af0166 0x7fc0de83a70626) (w 0x21742ce85e70682 0x2474247892c81ff 0x3fc1b483051596 0x263c53c8ac30f36))))) (q (q (q (q (w 0x252c19a8b670d62 0xd0406c89531142 0x2be05780b30006 0x36665584931239) (w 0x2bc07fc2051261 0xb1414e8036815f 0x202201bc0b3015e 0xcd44d441179a82)) (q (w 0x24ba01bc50b006e 0x1fb419a842f08da 0xa7405980371146 0x24da01bc0af058a) (w 0xcd421781bb81d2 0xa7405980371156 0x202a01bc0af058a 0x156c4c7879b01b2))) (q (q (w 0x254c450894b066a 0x248201bc0b3006e 0x1a244aa895f19b2 0x229440783350d62) (w 0x32aa01bc0b3006e 0x263c3cd88131aca 0x25642ad88a9066a 0x2cc01b896512ba)) (q (w 0x2be059835e806f 0x202406cc3150599 0x2be0578335040a 0x38a098c1311265) (w 0x20ac4788809010a 0x2974102834101c7 0x24da057c0b3015e 0x2be0578203840a)))) (q (q (q (w 0x263a104c20502ed 0x16fc164878f14ba 0x1602113c29d114e 0x25b42f985890746) (w 0x822117c50b12d6 0x2bc1138335053a 0x6ec13c42098166 0x257c4558963066a)) (q (w 0xb1414e80b30412 0x5d412f41bb815e 0x2d1437f86810e8e 0x30ac23784670b8a) (w 0x215c21781cf0be6 0x1d6c3f2897911aa 0x263c3c780391252 0x226c5b38a791332))) (q (q (w 0xb1415e829d0a66 0x2bc52e859d0586 0x2cc01b81bb040a 0x81449b82051262) (w 0x119c5d98d6c806f 0xe615c82b108de 0xdc057c2051269 0x16fc53e8538806f)) (q (w 0x81415f892f1266 0x2ce101803718d6 0x276c068831d0d01 0x12743b7879b168a) (w 0x14e44c7846f08ce 0x156c2df8b09039e 0x235442b87e50eb6 0x24bc40489331252)))))) (q (q (q (q (q (w 0x2ce05980fe81a3 0x24dc40480d91135 0x2cc1028a5d01b3 0x2b3433185b08167) (w 0x159407b80f5113e 0x18641c9837d07fa 0x1b542f38b2b0492 0x1b540e640ff8682)) (q (w 0x1ba20bac2050682 0x20ac497811914fa 0xba20ddc8091136 0x5d20e6c3150232) (w 0xc01b80b301fe 0x24c201bc205126e 0x226a059c9370376 0xdc05741758462))) (q (q (w 0xdc08080d8806f 0xf2405840af840a 0xdc08082050bce 0xc3a057c0af0006) (w 0xc9c3db40b1840a 0x2c206cc8990ffa 0xc058c5e705f6 0x2bc01b806d0682)) (q (w 0x2c61a080b080db 0x273c35d800102fd 0xf92000c14f0d1e 0x64400084d709b6) (w 0xbac0fe81d504b2 0x11e40de85f704a2 0x1a8c3538a0d0ec2 0x3fc05840018256)))) (q (q (q (w 0xdc00180af00da 0x1b65c28b5c806f 0xa641cb817114c1 0xd0407982c508a6) (w 0x28243be40af8bce 0x2c6090849106f2 0x26aa06cc0d91039 0x3fe04283350002)) (q (w 0x50c01cc0390fc9 0x94319809b14f2 0x235442b817712f2 0x8146358931126a) (w 0xd9433786370682 0x358a080c0370406 0x28bc2df892f011e 0x24d459d8a2d1372))) (q (q (w 0x13ca047c9331262 0x8a459a82fd05e6 0x2aac61485a50802 0x34c08a414f9676) (w 0x23c404284b7027a 0x14cc0a784c90e92 0x28bc40487e5011e 0x20ac04d89b90286)) (q (w 0x235442b85bf18d6 0x8144988933126a 0x18e431b86350682 0xd941b082030cde) (w 0xc08084e7006e 0x2be405d8154811f 0x26cc063811f05fe 0xd9404782490712))))) (q (q (q (q (w 0x18dc31a834106c2 0x2bc01c408f806e 0x18cc22b874f14f2 0x31ac0bb80250f56) (w 0x24d446a885712f2 0x19bc1028931125a 0x960018203006e 0x95417c80cd0381)) (q (w 0x24ac49883410136 0x101201cc2051056 0x71466b82fd1792 0x1d6c22b85e301a2) (w 0xb14161835b0bea 0x260401c829d057a 0x31ac59d87ab1556 0x24c449989350b7e))) (q (q (w 0x18dc31a8341040a 0xdc101866f0c72 0x960128003011e 0x26cc1d081b506cd) (w 0x66439983470d26 0x23c01b86370c6a 0xe600180250492 0x61c27e8af102a5)) (q (w 0x2b3433183a115da 0xa4c1be83fd113e 0x9241c480030072 0x18dc31a8341004a) (w 0x1cc40984025806e 0x28b435886891372 0x81444d83351676 0x38a01cc203004a)))) (q (q (q (w 0xcd401c834106ca 0xdc01282051136 0x7342698a66811f 0x1a241a088090136) (w 0x80c44d83350d62 0x24c431b82051056 0x8ba04dc2050cde 0xb1421787e508de)) (q (w 0x2604047809b053a 0x2d9c3d58a791332 0x19bc4988935125a 0x94102889b066a) (w 0x32aa047c0370406 0x1a8c6b88a2d0ab2 0x3dc07a85351426 0x26aa04dc637019a))) (q (q (w 0x8a447881cd141e 0x245c53e809b13d2 0x235c0598809099e 0xe441582031136) (w 0xd04001866f011e 0xe0128205006e 0xc16181f70165 0x941028039011e)) (q (w 0xbca001c0370cde 0x55467f40258496 0x23e0a380a48073 0xd0c2f08ae515d9) (w 0xc14557409b8492 0x29618182ff0366 0x32c2057c61915dd 0x2ce20d838d0842))))))))) (q (q (q (q (q (q (q (q (w 0x1152068c4091221 0x1041e840b38166 0x30c2dd40e38a56 0xc3425240c18182) (w 0x5ac03340c3941a 0x105c2dd406789be 0x113207ac5e10496 0x160a080c37f06f6)) (q (w 0x73444a4115841a 0x1c3208fc8251006 0x131c67341318dda 0x54e2f68512829f) (w 0x1b720bbc2190ed9 0x57c01c41918616 0x6744b4403982b2 0x57e394851d16c2))) (q (q (w 0x66631f85d51849 0xe041bf801519e1 0x6d65588872802b 0x221c3fd86e91111) (w 0x1df449341bb911e 0x249a0fbc95b1202 0x196454141f583ea 0x22fc45888c70ab6)) (q (w 0x271c46087ff116a 0x20bc3cf882a8407 0x82643f892f0fca 0x271c1eb897d0e31) (w 0x48418a8718844f 0x1acc1f6422f938e 0x89a118c9c7066a 0x3544ba4227837a)))) (q (q (q (w 0x2c3a11cc9c70d9a 0x87c6af424b8802 0x956396877c84a3 0x265435e8a2d17e1) (w 0x34ca12dc9c71676 0x24a12fc9c702f6 0x360a049c007017a 0x75c31442798a52)) (q (w 0x48411841d785d2 0x2f44244231862a 0x156c028877c84f7 0xa2636d8ade80a3) (w 0x1a8c149ca0d0949 0xac606a84a6854f 0x24c215ccd611069 0xf5c58b42bf8d1a))) (q (q (w 0x245c4d5882a858b 0x245c6a189948593 0x138460442f3938e 0x4ea0b3c4df02ce) (w 0x13fa17bc9c7142a 0x137c2708a6b088a 0x17ba185c64d0bbe 0x283c176430f940e)) (q (w 0xc9e06a869a863b 0x2ffa195c7d7069d 0xadc3f14333865e 0x223408d86a8868f) (w 0x271c3f988131072 0x26141078d2a86af 0x74e49081d30f82 0x1ff440e8d5d01b1))))) (q (q (q (q (w 0xee206cc8991156 0xcca107c3b10a52 0x21ac64143339406 0xd6e4e38955106a) (w 0x10a447d86590c49 0xd86042825e86bf 0x31cc45e825f10e5 0x271c2aa436398d6)) (q (w 0x22240d8832686cb 0x271c63587ef106a 0xc9e63583648363 0xd962bb816308e9) (w 0x9564e382550279 0x1f7a13cc66b04f1 0x271c41288791a5a 0x23c432d890086fb))) (q (q (w 0xe4e526883e871f 0x14ea1ccc44715d9 0xe8e48088f90852 0x199a1d2c9c707e5) (w 0xafc49b42b98572 0xcce1998aca874f 0x34221e1c20d0e79 0x222441a87ef01aa)) (q (w 0x20fc3ec43d1938e 0x22241bc887e87b3 0x34940fc43e590f2 0x22241b0883487db) (w 0x2d46804361929a 0x271c50a8d0887e7 0x100e042825487ef 0x10163ff8061117d)))) (q (q (q (w 0x2c2a209c9ad0ed1 0x87c0bb4419938e 0x87410b810882ef 0xf5c65e84868213) (w 0x271c09d421d938e 0x4fe4e3813e8277 0x130a20dc9c70861 0x271c25f442d938e)) (q (w 0x4f64e3813c885f 0x122a0a0c9c70281 0x271c2444431938e 0x11564e384c08893) (w 0x10ca21ac9c70869 0x271c2464433938e 0xfc64e383f088b3 0xfd21f7c9c707dd))) (q (q (w 0x271c4f343f5938e 0x117e4e38a7088b7 0x25ea230c9c714d9 0x271c4ca4463938e) (w 0x11a64e38b0888cf 0x2d4223ac9c7164d 0x271c4c84485938e 0x12264e386b0890f)) (q (w 0x2cea245c9c70f55 0x271c319448d938e 0x12964e38b9c893b 0x300a25ac9c70ec9) (w 0x271c5ee44bf938e 0x130e4e389968983 0x9ca264c9c7192d 0x271c6024273938e)))))) (q (q (q (q (q (w 0x135e4e386a889a7 0x1ea2275c9c713d5 0x271c38544f3938e 0x143e4e38a5889fb) (w 0x1ada288c9c71711 0x271c3df4513938e 0x145e4e387a48a2b 0x1cfa1cdc9c70735)) (q (w 0x271c1054519938e 0x4364e3810c8417 0x2872094c9c70251 0x271c1024531938e) (w 0x62e4e3818a840b 0x14e2299c9c70b09 0x271c1664537938e 0x14e64e3869a859b))) (q (q (w 0x65229ac9c70a69 0x271c1734195938e 0x15064e38b3c85cf 0xda09ac9c70269) (w 0x271c0014037938e 0x15564e38a188007 0x322a0a4c9c70291 0x196c4b1455d8e62)) (q (w 0x15962948c8c8abf 0x15922bcc2d10b9d 0x59429482d71926 0x37e1c080de8b0b) (w 0x206a2d1c7250869 0x8aa0a9c4bd02a6 0x143c438422b8482 0x8be249822e897b)))) (q (q (q (w 0x10d2092c17b0249 0x18bc06d817b144e 0x16c604289768a1f 0x1de22b6c2190ad9) (w 0x175430f45c38b92 0x20cc113881c8b8b 0x1ff2113c8251052 0x226444a88a300c2)) (q (w 0x2d74132825280c3 0x1ec28743b98772 0x9a4129450f873a 0xb1c27a8b9516ba) (w 0x29444c445cf8682 0xc8434f45e38276 0x128c09b80fb0026 0x103c53a8bf3052e))) (q (q (w 0xcfc2ed82c71b1e 0xdde33583768bcf 0xb722f6c98b08a9 0x5c405b45ef84da) (w 0x173a05bc1fb074a 0xe922f8c279041e 0x19e435a817f073e 0x11e438981f903a2)) (q (w 0x118c353819304ba 0x35c25986ab08b6 0x31320bfc20d010a 0x19ac30986110a4e) (w 0xe7e04283a483a3 0x2efa1fdc3e307f5 0x46409e445b949a 0x162e2c5813e8967))))) (q (q (q (q (w 0xb2c1e645f380ee 0x3ea2fac1630a52 0x33ca2fbc005001a 0x2a402780210326) (w 0x4fc09e81fb03f2 0x8612e89ad144a 0x13e33585771631 0xd32054ca8903c6)) (q (w 0x8637e834f0042 0x7e616a82cf0e09 0x50412ec9ad0911 0xb561f48672859f) (w 0xe920c5c32f0315 0xc0a300c42d148a 0xa5c30fc2470176 0x18a63248643048e))) (q (q (w 0x141a319c70f07e1 0xb2c14b45e58bca 0x1c444e246358bb6 0x81445b46378d16) (w 0x197e20484188c73 0x1162098c13118b5 0x285c57e46638e5a 0x176c59440d781ae)) (q (w 0x1c5c4d6813c8ce3 0x24bc6d3882a8ce7 0x15dc36346758f86 0x6d233bc5d70a3a) (w 0x48409841b58fae 0x19ce33983f08d03 0x198e0958663066d 0xc02346cdab17d1)))) (q (q (q (w 0x1dc09e46958686 0x228428c88708d33 0x283c175469b8e82 0x14d42f188988d53) (w 0x1f9453482388a6b 0x178e13388b710fe 0x1ac62a683e30111 0x23bc44a812b0831)) (q (w 0x8c624982308833 0xe6a359c6591201 0x190c21b46b58926 0x190c69c44378c9a) (w 0x9942dc46b78ca2 0x1aee324864304e2 0xad226bc11b09ad 0x11a40698a4908de))) (q (q (w 0x124c08d84a5091a 0x11a630c8c3a856b 0x1222237cae10939 0x11c403044938042) (w 0x20a4058883288e3 0x209440e882b106a 0x8340c840b18fee 0x23ec47788f90242)) (q (w 0x64640188951162 0x28d235ec26b19a5 0x104c16246bf85a2 0x1b06042813c8827) (w 0x184a36bc0170901 0x12722f7c60d0bde 0x36ac5a346d99586 0x268a36dc55b0cb2))))))) (q (q (q (q (q (q (w 0x1b7610686d1010a 0x19ea373c20d0d19 0xa0414282590156 0x84437e86e50696) (w 0x2ae34684890426 0xdda108cdab1341 0x130a109c3491922 0x1c0448a425988ae)) (q (w 0x355c48284d3120a 0x245432d89048503 0xf5c23742818502 0x19ee19f836888df) (w 0x12c00e81b91545 0x28bc252813d05d6 0xcd42468a0d1916 0x12e0d280ac803b))) (q (q (w 0x12b20dcc36d06d6 0xbae22e842d1456 0xdb61ce85a31915 0x2bca279c5bf09e5) (w 0x9f22d1c2670caa 0x186c60846e9899e 0x115c56e84ec8ddb 0x131c245836d0e9e)) (q (w 0x324c64c436d873a 0x99c52d848c89db 0x14fe36c853e8dff 0x1fdc4038b810ff9) (w 0x248409588a48e03 0x18ec33680028e0b 0x175c1bb47078caa 0x9bc004836e86ef)))) (q (q (q (w 0x357426b4009858e 0x1c2e50781cc84df 0x73408c8a0f0281 0x1041e280a08e1f) (w 0xc1c0ae4041872a 0x1fc254867d05d2 0x129409e80dd01c2 0x99c2448689135a)) (q (w 0x65c09e415d868a 0x38414f82a30612 0x117c3468517135a 0x3861a282670912) (w 0x54417483070cf1 0x13451441518272 0x12a40a884a5090a 0xd1413384890d12))) (q (q (w 0xc24151807f0106 0x1bd41a6834f01c2 0x1361a282671b56 0x5740ad81d50039) (w 0x26b409d80dd009a 0x761a282670912 0x26b409e81191021 0x20dc042865b0912)) (q (w 0x23f449989630652 0x2ec629404d914e 0xcd406a814880ff 0xee01d80a68107) (w 0x29e15280d508c5 0x153a05dc0770a65 0xfd206ec6470eea 0x1dc23040e1810a))))) (q (q (q (q (w 0x56e2ba859682a3 0x57649b8bbf1201 0x39a0cbc5db09d9 0x65c296838d0796) (w 0x39e11f82490bb6 0x8140eac65b11d5 0x91c0ab829f90b2 0xa8e2ed84cc82af)) (q (w 0x209c418836d1065 0xc1e52d8267106e 0xc2652d878b07d9 0x19343218a810d61) (w 0xd3e1ad89208653 0xc1e13384b7060d 0x23e447b80d111d9 0x12e2068c8ef11fa))) (q (q (w 0x16c21adc15701ee 0x4cc48a87f51936 0xdb663589371076 0x10ca1e5ca651259) (w 0x1294390807d025a 0x196c2a0848b08be 0x20a4481891708ba 0xbd2096cc6b0fc6)) (q (w 0x20aa1f6c34d1406 0x117426141c18382 0x26c2219cc6b0fa2 0x129418c83170566) (w 0x24dc0c5820d0d1a 0x1f9448b8931116e 0x24a446a88571056 0x4b20c5ca5b04ce)))) (q (q (q (w 0x4d43da892310a6 0x99c52d848b0e42 0x249c09984ac825b 0x122c390812d12c6) (w 0x62c2198a5b04ce 0x334171866b003e 0x92407b80ef0032 0x34200cc15704ce)) (q (w 0x7e183848b0f02 0x176c33884d50bca 0x22ca068ca5b04ce 0x230c45a87db05d6) (w 0x110c2848589041a 0x4b6133842d1336 0x7e1338a5b003d 0x27d400f8c190259))) (q (q (w 0x99c24e8c8b14f2 0x209a096c64114b6 0x4ce41b87d105d6 0x23f43ef82eb11d9) (w 0x22d2099c133096e 0x23bc481892102fe 0x246442987e31052 0x4b42738bb10266)) (q (w 0x190452d826704ee 0xd6c00c80ef01a2 0x176c1a180f70062 0x334146829102ae) (w 0x3340e082290492 0x29a432f401984ce 0x29f44998905122e 0x9241f9849f040a)))))) (q (q (q (q (q (w 0x3bc07b82490bce 0x31ac0ab80190e0e 0x1f3403c89008033 0x3461f389d48063) (w 0x52a077c3e305a9 0x16a427785c1081a 0xf2453188290b4a 0x4b641b882d1042)) (q (w 0x18442058441104d 0x13bc2de85c10296 0xffc53185a50b52 0x20b4410866b0c86) (w 0x266409681cf106e 0x99c37f849d1556 0x216c0e781c307b6 0x14242948ab71062))) (q (q (w 0x8a40cb82131076 0x29d400c8047047e 0xcc14685db0cd6 0x15dc68e40338492) (w 0x4b630d83fe808f 0x4ce23b847f01f5 0x70209acd2508bd 0x296c13380cd0986)) (q (w 0x176c22b82130546 0x52e11f828d0492 0x7e33580cd003d 0x1f1c3e5806b0f89) (w 0x44c34a81e5013a 0x1294555807500ee 0x296c13386ff08be 0x7c0798045028e)))) (q (q (q (w 0xa8c2948527019a 0x18442de8ab7025a 0xb3a00fc5db0cd6 0x33b418081131a4a) (w 0x8a40a5801f0436 0xcc00280cd0686 0x14a442d81c304ce 0x84c1518a5b032e)) (q (w 0x19ac53a8249047e 0x7e00c828d0bb6 0x276491806b123d 0x46c408806b1019) (w 0x46c48e406b813a 0x1294555806b1016 0x16f452d82670dfe 0xcc06682290c22))) (q (q (w 0x14a442d81c3025a 0x84c1518ab7032e 0x19ac53a8249047e 0x1ae00c828d0bb6) (w 0x4cc1c8874d0269 0x14066824700d6 0x216c13380330022 0xa8c52d81970a52)) (q (w 0x176c3358a750426 0x92400f86410032 0x322a00cc23f051a 0x45200fc26714b6) (w 0x99c45b8931074e 0x255412a89208067 0x95448b406b906a 0x1ac39e882b125e))))) (q (q (q (q (w 0x20d439e882a80d7 0x1ae635806b010a 0x7aa04ec4b71055 0x29e444140f38386) (w 0x23c409d84290d4e 0x31ac41288fb1202 0x4ce53e84d2822b 0x4d663580cd0382)) (q (w 0x257a00cc01907e6 0x28b453c86250b06 0xd320a5c6a30d4e 0x1bd42c188c101e2) (w 0x55e353897114f2 0x5fe4af820d118d 0x209441583c3103d 0x62e4158099106a))) (q (q (w 0xfb204cc0991055 0x20ec41481cf841a 0x296c41a882b103e 0x22c40e788ee83cb) (w 0x73e47d890111e2 0x792109c0cd0949 0x207c3fb883b0636 0x9561e383fa83cb)) (q (w 0x207c41d80990571 0xa8e41a88251056 0x190c0e48abd0875 0x1bc05142b38c9a) (w 0x14a40cb406f800a 0xbe43bb42b98596 0xb561338638859f 0x65a175c6970289)))) (q (q (q (w 0xb3c14c42f989ee 0x176c42d82cb0572 0x6411f83430492 0x30fc175836a8573) (w 0xc8c0b586510c76 0x45c24342cf802e 0x23c448b85bf056a 0x215c49989370fca)) (q (w 0x81449a882b1252 0xa7400b824918d6 0x45e16782c7030a 0x1dc15ac0cd08bd) (w 0x1f0c635882b0532 0x24ac3ad8697033a 0x45c11f8649040a 0x18ec328867b030a))) (q (q (w 0xbae102875a859f 0xc141028c6b0599 0xb3e0c28249059e 0x61416782c305d5) (w 0xae211fc117047e 0x8fc2f482c71a0e 0x45e324863b022e 0x1a7c0b0867715c5)) (q (w 0x29cc19083fd0392 0x193432182a1031a 0x19242f48d070ca2 0x14e20b0c2c70c76) (w 0x1cc0d9804100ea 0x5141c2838b0c52 0x127c24080fb0bee 0x360c30784410b92)))))))) (q (q (q (q (q (q (w 0x5940d1819d032e 0x2dcc0048c6b02c2 0x194414b80cd02e2 0x341c32188af002e) (w 0x128c31d86490bd2 0x812020c2c7022e 0x61409a40fb8cc2 0x192432882970082)) (q (w 0x3ec4954135822e 0x1d120b0c041128a 0xb0c15e875b01f6 0x24dc53e84f281f7) (w 0x14ea0cbcc6b040a 0x24cc44f84c50db2 0x6cc32483a7032e 0xaf4102892f18d6))) (q (q (w 0x194419182fd038a 0x4d408b80fb0c86 0x84c57641978082 0x1924321889f09ee) (w 0x24cc2df82108427 0x165429785090426 0x8144158937032e 0x77c089829d0c9a)) (q (w 0x190c17e8c6b03b2 0x10407d83230c76 0xaf40b082370ca2 0x61409a82c3022e) (w 0x61410240fb8082 0x10407d8935022f 0x3ee25084548083 0x4d649783d70ce5)))) (q (q (q (w 0x8ba0b0c25d066d 0x153c2a681b307a6 0x5220cbc64d0c86 0x3344158917066a) (w 0x1043288ab28293 0x226a108c2c70c76 0xa641f982050292 0x1944108819d043e)) (q (w 0x17a468382a10082 0x526163863b0c92 0x20ac108c9ab11e1 0x28bc1084213922e) (w 0x20ac09582e90dde 0x8de020889b122e 0xfcc2d7862318cd 0x5c425185dd126e))) (q (q (w 0x29e423c8b8103f6 0x1a8c35383d31492 0x19d410887090a9e 0xcd432686490c86) (w 0x1dc0ec81e303fe 0x18ec16386511056 0x1f0c020889b1262 0x5241828b99042e)) (q (w 0x259c0a8423f922e 0x290417c42a18f86 0x28343cc892f0d8a 0x46423a89370d46) (w 0xda440481db03ce 0x226c31d82a1042e 0x58c5ae89310082 0xa5c066829502e2))))) (q (q (q (q (w 0x52411f82370452 0x20ac16386490ca2 0x21451784b2842f 0x20ac0e688f10dde) (w 0x28f44048b5d0452 0x85c10c8369126e 0x192431d889b066a 0x58c16380410ca2)) (q (w 0x36341b642178292 0x94c3a689010b92 0xda44758a3d028a 0x1934324863b0432) (w 0x168c32d8163002e 0x19440208217040a 0x8141f98149058e 0x29541024149842e))) (q (q (w 0x97425942179056 0x23c4042889b1012 0x974108423794ba 0x29740c28c8a847f) (w 0x85c48b8211145e 0x45c020889b0292 0x10c0df41178292 0x256c41d88ab010a)) (q (w 0x104102865b071e 0x2022021c117057a 0x24dc0de882f045e 0x84644d8917125e) (w 0x3332021c0410086 0xb042b3851d156e 0x18ec2e7844108ee 0x594328864d0c92)))) (q (q (q (w 0x190c39a816d02d2 0x1924321810a845f 0x2452085c1650ca2 0x258c117845701ae) (w 0x20ec1b8810b0b9e 0x196c0c287f5124e 0x59400b8649040a 0x29740218117057a)) (q (w 0x163c5cd40d78082 0x183c55b83b9199a 0x190c31d810b0692 0x594328864d0c92) (w 0x226a085c2bd02d2 0x20ac52e8041047e 0xeec0858185122e 0x10c020811701ae))) (q (q (w 0x35e32d883a8087 0x22fa085c04307e5 0x16040bf820d0ab6 0xd3a117c2670b12) (w 0x257c4078835010a 0x409e423f91f6 0x11f416e40018256 0x1d342e48ae70692)) (q (w 0x58c0b485770cd6 0x67c54d876c84a7 0x109453b84808543 0x15dc335834906ee) (w 0x40c07d8ad0857b 0x1c1c00440fb9202 0x19242ed80028013 0x2f414f8cee8007)))))) (q (q (q (q (q (w 0xa7e38584748207 0xedc3e685f31075 0xb0e35988fa8583 0x2d740178a3d197d) (w 0xc5449342cf852e 0x292417484310e02 0x1e8c27e86a3141a 0x176c0c2800285d7)) (q (w 0x1c1c0c280368007 0x2ee08c80ba806f 0xbe6478838f0409 0x11ac349816f01cd) (w 0xb1c38383411732 0xa540d1846481cf 0xc8c17883210eb6 0x10401b82c70682))) (q (q (w 0x6414c416f8c32 0x176c1a084a30033 0x100420d42f1858e 0x187c0ed807e860f) (w 0x2b3451943178686 0xd0c05781db0542 0x67c12486190bc2 0xdfc57f40af84d6)) (q (w 0x2bfa0cfc15502b2 0x187c05f83171b32 0x2fe00686190686 0xa5c14d80af08d1) (w 0x2be1a182490bc2 0x2bc06084fb0135 0xd0c00380bf0536 0x2fe12486190bc2)))) (q (q (q (w 0x176c1a180190529 0x3062ec8a308033 0x62150c39d060d 0x161a183c1810596) (w 0xe0c6ad431789c6 0x13619f804c8633 0xc2a085c10b04cd 0x19b42e2430b8c86)) (q (w 0x4b60e2812c866f 0x6a004c33f0011 0x15dc241401b867e 0xd3e19e8d0a8687) (w 0x15e21adc66f0b09 0xce44d7436d8cda 0xeee33686be870b 0x12ca1e1c10b0c71))) (q (q (w 0x19ac3a643c7866a 0x7be19a81ee87db 0x8e21fdc5db08c9 0x176c0cc4239865a) (w 0x1be0b1806e8333 0x1e32080c10116a5 0xcf4299432d85ae 0x102e19e853887fb)) (q (w 0xbda107c4f5041d 0x196419942f78676 0x103619e85f28667 0x17c2214c33d0b15) (w 0x1784115443389ea 0x24e06280928457 0x1c3a062c37f03a1 0x19dc12941d1866a))))) (q (q (q (q (w 0x10ee32c853684a7 0x57a071c38d01c5 0xc641e8415f8bae 0xcee19d83f68633) (w 0x362197c32f1009 0x296c20240d998d6 0x8261048916871b 0xdf212dc66904b5)) (q (w 0x103c1dc437d98d6 0x7961f981e48773 0x73a010c3310041 0x17541dd41cf8586) (w 0x66632581988587 0x83a196c1630659 0xce412f420f8bb6 0xeee332860084bf))) (q (q (w 0x5ba1e8c5db0865 0xfe4071416f8c7e 0x57e2bb815e81c7 0x17d2028c65900a1) (w 0xcc436e43f78bb2 0xd8e133836287f3 0xd8212dc33104b5 0xb1c1dc433198d6)) (q (w 0x73e52d81ce86c3 0x4fa1dcc51d0799 0x16b4226440588b6 0xe6c35184fc881f) (w 0x85c16680850482 0x245c0908315066a 0x29f440489371136 0xc0208117040a)))) (q (q (q (w 0xe17c8185006e 0xe0018643006d 0x102a01bc1b30815 0x18cc2184217837a) (w 0xfc63c800e859b 0x1362007c6430c9a 0x2340a2403f8f46 0x10c61388b94811b)) (q (w 0x2caa219c3251731 0x259c68840bf817e 0x8c440444438f86 0x2d745db85ab1136) (w 0xd040b481630ed6 0x2fb41f98205126e 0xc16387070bb6 0x2d7411587768463))) (q (q (w 0x176c2f487070682 0xc92226c003058e 0x5245cc8859017e 0x5940ce81810ed6) (w 0xb1c2ed8231089a 0xfcc38382050006 0x2fe1f98205122e 0x2fc14c80cd0139)) (q (w 0xb1c2ed82f90682 0x2761f982050006 0x20ac04281d11011 0xa64114889b019a) (w 0xbe41a084a305e2 0x24dc00182c70bb6 0x5261f98205017f 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459644815663486558890266714126),(1,16644579511),(4,1121502422638190752),(7,1058468520059568296),(9,1026919682631073939),(10,9224480055966859477174),(11,1826969),(12,1121499123901980838),(13,9445602263283321274513),(14,1193225994195621971818377166869718445548888090),(15,3506368),(16,8782600301256811104263359351218190),(17,75566091829558493723377810),(18,8966085998208680910995),(20,133606435250206),(21,9076870067985174356103),(22,8781713157805590528043),(24,5313220780268236038170),(25,13577884630816545112160),(27,770136429081837582),(28,619042563973575646860650037382),(29,62870636635070970534658183),(31,102256661995547),(32,122608500039863),(33,132506118004919),(35,9187586566722344992934),(36,9187519004481060266153),(37,1026922431947088043),(38,133053860536434),(39,1121528813870252208),(40,309520072839559989372977274906),(41,309517352129150440664941699086),(43,1914100217960824936),(46,9224444022773874024587),(47,1004408831118352529),(48,70729023050616481144627214),(50,1612345848116297783),(51,1126030764498788538),(52,98967590600794),(53,72544182721529190635929626),(54,74357424264358697190703281),(55,53199119357152700186869899),(60,2914918864105475620881),(63,9224227824150619807891),(65,4722776342875020189721),(67,1179791),(68,9224444023324234498252),(70,10805772305),(71,62871226962402128585408648),(72,1080962878159519856),(73,74357424381469331073425555),(74,1116976276981882958),(75,79171347521552),(76,761886),(77,8966153550553756647558),(78,1080990367359623306),(79,594274090083926924079702065292),(81,435805674616520401644369838214),(82,5071072874651695851990144728301582),(83,38688024552122085697331214),(84,1121528813870252205),(85,174243515654620321212264738459126017081378),(86,1026919682966642856),(87,1094477526070411414),(88,131957100331038),(89,609139647826995971546676347014),(90,16107184225),(91,55501394720858072778841056701000843278),(92,15704260683),(93,18740527136023323873615889),(95,106115154362464),(96,9445854496201354182809),(97,69291080491829598976788531426051448863),(98,616568497394383259598470086840),(99,1094478076094898346),(100,8966085998208613785753),(101,1094503917571096749),(103,9445854497300463296696),(104,13624508557),(107,8657838110),(108,102264245731386),(110,9224493568967516709034),(111,1126035163149394115),(112,1504245711217672223),(113,596752388456989396940082192529),(115,616568497357498766004378362039),(116,1116976278793887833),(117,1049464069583937707),(118,11585118281023537692701),(119,9224462037171243163818),(120,131948912058429),(121,71333560175304735051579531),(122,9224466535823470682259),(125,4722875448457920364592),(127,282282671486287056044932120607),(128,74357424408491479600349384),(129,98416425255046),(131,38689205305880086275399694),(132,68916999835188281919021201),(133,14966775937),(134,12987624804170586660955),(135,12482723855),(136,552179897360348958132444479634),(138,8855491054873228820502),(139,122608500007092),(143,1414232545964965938),(146,3800277004654282457102),(148,562999985562935327),(150,1085496717980688557),(152,287236849089221411937397956634),(153,8590729278),(154,579384955962891959625624797198),(155,609135415000036175628993880199),(157,1288063580369010710),(158,1288063580369010702),(159,1288063580368977934),(160,10551816850382935736334),(164,131954348843174),(165,710650122821874115349607841840),(167,35063092001903540909523014),(168,216193674915266577),(169,117659959230487),(170,873792345753075846),(171,710650125183111399979958648880),(172,124804368777350),(173,9445818463007631081648),(174,183626763943950),(175,9187564044875917443254),(176,4722776344524556066830),(179,1108016365720871094),(183,9261134823646677098592),(186,70729023284838300075687984),(187,8892357570357997478059),(190,68723839295536),(191,131954281250865),(194,2031745),(196,100066833784966),(197,131954281087006),(198,126455112851590),(200,8855491103258988625934),(202,1585403418477854817),(203,584378731273534541975605698589),(204,9187591041181961060522),(207,73449143448125039587704966),(208,74958012939024632014684185),(216,338961118025542287530887206802722249850894),(218,1116998272919207993),(220,633894216007131734358571180192),(221,72544183072809960228700186),(223,157242646036494),(224,8590721046),(229,102266125508746),(230,11585118260681968443421),(231,1080969471470452796),(232,37781108803954885181751310),(233,72540862415688911781609510),(234,13087285345),(235,4237569023917036038350183933910908198560686106),(242,131954281185310),(247,3947873480190435049486),(248,75566719235055623102406826),(249,8322146319),(250,8321982491),(251,1558374122252894234),(252,8929093428119875035250),(256,609139646351107810921572393126),(257,1080992566314795067),(258,1048673),(259,105559626588224),(260,8633895965197578502203),(261,4722659247633830428689),(263,9187564034977762336951),(264,15704997984),(265,19193921595),(267,3947868965044660387854),(270,3948017612972844769294),(274,316941969865886777400950497302),(275,1053944573560586270),(277,601697196552717295733412528248),(279,13577884630816545185896),(283,102263172104223),(284,38688024574643932124889113),(285,36272091640008663909163026),(286,282270278373146871828672757766),(287,131957099724862),(290,75566940623010502354051219),(293,7785089002391273553982),(295,837769598330101906),(296,9187564022333177143456),(297,616567590700032046229385224337),(298,131957033410763),(300,119305602342974),(301,37783396411922745173442591),(302,19261292606),(303,576517380843585550),(304,4612208498113751351388),(307,1572993),(311,37782289539703984942719001),(313,436884901674221593),(316,1121528812863414441),(317,102266997989527),(318,1058470172212674698),(320,14362787926),(324,633900564823282805945486999752),(327,75264598474127207284064472),(329,69291080491829598976788531425715904543),(335,4611951758295274070038),(336,12618523262569463603279),(337,131957100380190),(339,47691125560324716042101666696160305183),(340,75566940609495306230833342),(342,11806492703664504217625),(343,75264672256576809529155728),(344,34155733486838173957087257),(345,72544220164528518056075403),(346,680113916638126094),(348,77380439960808506197958828),(349,8929093430319905046642),(350,75264524642103368145567896),(351,1080992561818869856),(352,70729023284837746896928790),(353,1121529913448865973),(354,109412398870107956041179215),(356,157236605870139),(358,3394610780564323778574),(359,2776777655113731017453811600289654046742347943),(362,1572928),(365,15827869418528638058522),(370,8892353066758370107560),(371,157242645274646),(372,1414163272303001626),(373,56218445146288630555467790),(374,1414162721943142426),(377,9150269678078216847422),(378,14020088509750865256508),(379,2066283055127776673814),(380,78),(381,74357904109416234798817470),(387,1121499123834757255),(388,1360219041747304490),(389,1094501718413795543),(391,1562811199614845007),(395,130304208887976),(396,10552618574138192035919),(398,1292565532004139034),(399,13208337187767973437495),(403,576529479565541436),(404,8855495625552797769900),(405,792356585258758943291015151664),(406,75264524673633514010714281),(407,1441283830744358968),(408,72544035498877165318561834),(409,4612194984015327404092),(411,1121529912375124149),(413,2914837795464362057750),(417,1085496168560468137),(419,684613669854126137),(420,1121530463808970936),(423,157235464626198),(427,10552654602935211065435),(429,9187586567272771625129),(431,114856808354456192248676430),(432,5050929130957498795920738932465847),(433,1035933479625818154),(434,9445818461907850756265),(435,869298094524989600),(438,9187586552977241415861),(440,102262903136283),(443,1121528813870317752),(444,1585329197751697487),(446,819738703655714830),(449,1974335),(450,1360143716006101034),(452,1126036262795239619),(454,579413970219510251416828764174),(455,1056846),(457,12359755408787904864270),(460,73450471757835527735664806),(461,567632531389068090837262610605852911435802),(463,183623744012319),(464,1022435325195247754),(465,13356523701925722046506),(466,183623744012302),(467,131957099700320),(470,9224241334398806737050),(472,1121523865061171383),(473,126457260597382),(474,9150422796067836149791),(475,128655343714347),(476,5050929130655156665056788361904300),(477,4169401058206027399182),(481,122608432898112),(483,1288061931101593614),(484,77380329338917249992843447),(485,1053968764360220768),(486,5050929130655156669560387989274796),(488,9187568552322828607671),(490,13208386729564038815799),(492,708157923130096676960009969678),(493,1085473625619234989),(495,13691871370),(496,19940752691209069401735408180678557751),(498,1585399022444314678),(502,75264524673627466696597649),(503,183623744045126),(504,183623744045070),(505,1966209),(506,1504245711217672206),(507,616566986126369717978081394857),(508,4169319980766807277599),(509,9187568547373482696884),(510,216195873938554894),(511,9224457533572756381866),(513,32342160285471893941903386),(514,29319366044518862962212878),(515,1612413468148555814),(517,189172077151043598),(518,216195873938522129),(519,609140555000998550285863018694),(520,1026919682631073959),(521,86745039752333659015438415),(524,56219773392939377198874655),(525,1540279456911474758),(526,34760196396652087761887257),(527,9224493566767822201045),(532,216195873938522126),(534,193522637217880),(535,1585337444088905816),(536,9187451432342425886901),(537,75262753551993266098274476),(538,1540279456911376406),(539,8966176092743834116266),(541,4612208498113751253054),(545,91279212552157270794289190),(548,1558296054712647706),(554,193522637217884),(556,1558295504352788506),(559,576494839244439566),(560,216193674915266574),(561,38688024556625685324677134),(563,576514084792107070),(567,38689611206323248063561770),(568,8633913930115514097678),(570,1288061931101593622),(571,9187505488733838868674),(572,3481903),(575,9187505488733100589209),(578,4722645736836559159318),(579,4722911482202137542712),(580,28992077886),(582,27918336062),(585,2596396037224945269940759071809550),(588,15680295474736128655457),(590,28455206974),(591,30),(593,1121502422369714342),(594,576494839244472342),(595,4169401060405050335254),(597,38689205310383685902745622),(598,12618090910408166268950),(599,14295900304),(600,1288077325875011598),(602,7708172398800220013494626989596701),(603,70374046031894),(605,8892199942722040307857),(606,69520097636375302228099120),(607,5050916748228279694518374927679548),(608,36573585126059736195104793),(609,70375254458430),(612,12765561280206010277917),(613,73753441132048326315131060),(616,15705358563),(617,70375254491198),(618,16242262243),(619,10551947467966604615705),(622,75566645434552035097026730),(628,102258473951259),(629,12323478983612450652174),(638,157234122448910),(641,9076888082933775646886),(646,13577312604388663763017),(647,2616685881118736393831102294466577),(648,576493741612089370),(649,10551803352778528759833),(650,68727060570171),(652,576517380843634702),(653,891425031574052344718489354278),(655,9224493566766748197045),(657,134704335896755),(662,1080992019110232232),(664,2066283061724846432270),(666,1288131752170348566),(670,9445818464103182475369),(671,4722848421910810181674),(674,1053910488633172043),(675,83564964282383),(677,138004951490731),(680,8781713157805858963626),(682,26599578080276728162500630),(686,23287824446),(687,133049564938337),(688,9187573055923462774873),(689,41543304083142799814752026037327388806),(690,77380440041902988519284905),(694,616566986126356214876519014573),(695,133606165790750),(696,130307833036972),(697,131957301805228),(703,77378373754333814680920209),(710,15906709713),(737,77380440041904088031076521),(739,128103306305670),(742,1360178900847902734),(744,134706416484532),(745,136355885252788),(753,58035154640944954742374431),(757,1121523315305357481),(758,157788509315164),(759,5192913427031889916340376412946584),(763,117657945956491),(772,11437499272096421175318),(782,1099011914909311159),(784,1121529911972421813),(792,1121521114201645228),(794,9187334333253817802902),(795,34760417753075723381891086),(798,11437373169657520111647),(814,27203930336646697224339496),(817,3357676757270472679438),(819,4169450602750603288641),(825,2914918864105475620878),(827,136905372786883),(829,9445602263834016809136),(831,9445854489604284416153),(832,287236849089221411937397956637),(833,3449143),(834,1094503917571219657),(835,1292567181137330190),(836,3547451),(837,1504258906229694478),(839,14499591230488700059682),(840,8781708637711678005421),(841,8966153550553824026801),(844,1288063580369010705),(845,747786514375157185347024453646),(846,5235023933),(848,10589007627788848300124),(852,1292566082363932698),(853,355810761391726614),(854,14647165183078376472610),(855,77380144857965164930506928),(856,9224444023324234498257),(858,567632531389068090837262610605301074993178),(859,1004405533187612826),(860,810742502202212376),(861,1094497319091937461),(862,9445854497302006702261),(864,1288072928298262554),(865,128649974784093),(866,8707921672963121193146),(867,1108016365787996355),(870,11806492703664571342873),(872,175929444278328),(874,9445827469656861687998),(875,1004422028278268104),(877,4612208498113751007292),(879,18740379571081232725098518),(882,3547447),(883,576522879072976952),(884,8966176092743833829514),(885,9150679559526753444023),(886,77380439992357895462699195),(888,13872496542762679066649),(889,80273610948638),(892,1360165706708418602),(893,4612194984013112672270),(894,3547457),(895,3408064),(896,1558347731826196508),(897,1035908187906162790),(898,1080966172666748955),(899,17248559287),(902,11585073225236054728730),(905,3481935),(906,3514703),(909,9187577549626411516057),(910,74357941011911029569314963),(911,2842967),(912,3449175),(914,3514711),(916,9187564043226314096808),(917,8892402629997260972201),(918,2842911),(922,1126032413765951674),(925,1053941280395296874),(926,4169432588352093806640),(935,3449191),(936,4169401060405050613816),(939,8892357580805304238225),(941,98967590600800),(942,11806479209908455063608),(943,3383659),(944,3416427),(949,5192913427032258959329132516114599),(950,1026919682631098536),(954,16712130787),(956,9445854497302812229801),(957,767614100285683726121861111835),(959,3039591),(962,1414189110893436978),(964,98967590600782),(965,131954281414705),(968,126456051646503),(971,10551974509357457203214),(972,11585118287070851473434),(977,3959676955),(979,105565801316521),(986,563003285842673695),(989,136347495702621),(996,131951059542065),(1002,684627416971264024),(1020,77380440032896890051510454),(1035,215419702899913913437641719833),(1047,7181434955),(1055,10551974489564368805902),(1057,837768498281513018),(1059,864790096045736000),(1062,80273610948686),(1068,80273610948704),(1069,1026919683100868776),(1079,98967590600828),(1083,819735405792378934),(1103,75567014418993997520732338),(1111,77380476696670666726195373),(1129,3121499),(1138,9224493566767822160050),(1139,9224480055968940073138),(1146,11437499272096421175334),(1188,77380440028378443594170535),(1203,79172421287985),(1204,9187564047075141615785),(1207,1026940026280878283),(1208,3383583),(1209,2629919),(1214,6107389979),(1215,128101762514974),(1217,1094503917638443206),(1221,2892063),(1225,9445602264932789231673),(1228,3481959),(1230,9076653868811560493206),(1237,1288079526509109279),(1238,3547423),(1246,2028404388097315963407476342210566),(1247,9076653869361650884631),(1254,8965991420966902775942),(1260,1130536013192077488),(1262,633898146676441622812617474182),(1265,316932297389292601655242932250),(1270,3357573160184251146254),(1273,1269895),(1274,3514721),(1277,11437787504121773080598),(1283,3383643),(1286,3416379),(1289,609125139241249915721521119366),(1293,77380476921880338063147198),(1295,77380144857965164930662604),(1296,37782916796576828725092408),(1298,3547439),(1302,3416445),(1303,3514655),(1307,51512655909540444334442832024140300310),(1308,1004406083547447435),(1309,77380440028388890766655667),(1310,1121528813870096557),(1312,1094504467595583658),(1313,3383631),(1314,2892111),(1316,3416411),(1317,1121524408642306150),(1318,2744607),(1320,1288079525166702614),(1321,1094503917571219669),(1325,1572927),(1326,1523775),(1327,4362575931),(1332,6442704923),(1333,1126035163082170578),(1335,1130538209128112274),(1340,3481969),(1342,93),(1343,9224444022772263788717),(1348,1121528814205984976),(1349,6494024117452704669832),(1352,126456253825191),(1354,126456051744807),(1362,264949393987766173110248816646),(1371,16242229475),(1374,9224444022773874122891),(1375,8228117154419229171866),(1378,74357534944823139447939222),(1379,3357573160184251146257),(1381,14020088508102268911676),(1382,124806650757288),(1386,8412692695292619317442),(1387,9187586567272771813577),(1393,1080994768224805051),(1395,9187573055923462799573),(1397,77380440041903539349029076),(1398,1094477526070509718),(1407,1094498968359362743),(1408,936845488912662543),(1411,1121530463808970968),(1416,9076870067984033980582),(1418,11806479192865823457309),(1424,5192893617573409715541315226566829),(1425,4827795386404672313381509469323434),(1426,9224475523229637058730),(1430,515043509127709532471063355532),(1433,8966176068551893532811),(1436,126455716831366),(1439,1085473625619144864),(1444,73450914385104509913620614),(1447,1441220604597854256),(1450,5192915903819179486774791354597557),(1452,15975159621249294188566),(1458,74355948493303753804660886),(1475,75567014418993997520994514),(1477,1121529913046163637),(1480,1441214007528054809),(1484,1121502422705299632),(1494,9261310487122358526118),(1500,13577366650333239771233),(1502,77380144857965714686214317),(1503,1504255607157899278),(1504,8634080632579617603756),(1506,74357867130349248629604550),(1507,1085494518957662409),(1509,9187550532427432255689),(1510,9445818464107209760944),(1511,8892402627796627103889),(1513,37783101309056310470483994),(1522,614092617463395456637170278578),(1526,633900564823282805945486737575),(1532,9445818461907851092169),(1533,1094477526137757862),(1540,74357719601440902302056616),(1541,9445854497302811967577),(1548,75567051312481046032531646),(1549,4612122917623384465456),(1550,9187586561773535764633),(1558,9445854495651665469621),(1560,134706416484541),(1562,12322888965331752706065),(1564,2974049),(1567,9445602263284059603117),(1568,37783211921949166332739613),(1569,9187573052624927908041),(1571,13208386729564038815782),(1573,75566645434563579969224842),(1575,1121528814004134022),(1578,1121528814205984944),(1585,14027415690),(1589,63),(1593,12885426191),(1596,137454927306981),(1598,93694961032856553415557145),(1604,819746951604134034),(1605,28723642430),(1608,134706416525492),(1610,1153054011731779760),(1614,12482887707),(1628,819754099772031030),(1633,75566829699321442105467050),(1635,6442704911),(1638,75566645439072129009533100),(1639,70427603630808318149271692),(1640,8966180598543021457585),(1646,10551947471814895312910),(1649,1896072624640639014),(1652,38689795660237241277792270),(1656,619044377546731985943639015570),(1658,74357719596934552016568454),(1663,75566719235055623102365866),(1667,1153056759906500728),(1671,12483739711),(1674,470474041341868429699888398482),(1675,13356005721448725102651),(1677,126456051793959),(1680,9224444022773874532522),(1682,1179663),(1684,98967590600734),(1687,1491007),(1691,77380144857965164930400428),(1694,13355924648408021327914),(1696,1116976276981882908),(1697,1116976276981891161),(1702,9076856557736384053414),(1703,12214599743),(1705,16175194339),(1708,77378373754335464955224224),(1715,10403111050),(1716,837769598330101899),(1717,8965973407118686306474),(1728,609133904949705917202643214502),(1729,9445854489604351516841),(1735,9187564022332975931565),(1736,9224286372045354655914),(1749,27717009470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x123450680ed1011 0x8a4123889b066a 0x3b61f98205126e 0x3b414b80cd0381) (w 0x2740a4818710b2 0xb1c2ed8341040a 0x2ee204ec3f30006 0x1ad448b40ed8a12)) (q (w 0x2ccc1a781130d46 0x194c04d857b019a 0x20ac404876b0572 0x58c182893702de) (w 0x634073820502ca 0x17a468382f90682 0x141f987070bb6 0x1041638019013a))) (q (q (w 0xa7c40440e78006 0x8a4066882b02df 0x176c1a084a30532 0x70644d8003058e) (w 0x2ce40b281630865 0x81449b81c1031a 0x141f9800301ce 0x260c64840e7813a)) (q (w 0x183c1d88397055e 0x33a438a8509074a 0x5d4221807b0d9e 0xb1c2ed89670f86) (w 0x24c417c81710006 0x81444d8335126e 0xfcc38380e70292 0x21434383c682cb)))) (q (q (q (w 0x226c40483351056 0x5240b883f3040a 0x12d448b417585f2 0x10c20e0c6d51266) (w 0x17dc0e081170882 0x28b40e68229052e 0xf1c3518a0d1492 0xdbc4158143010a)) (q (w 0xbe40ba81ff1732 0x594404889b126e 0xc2ed82c7013a 0x1c1c07382050682) (w 0x167c11d409d87e6 0x2b2c313811d0936 0x28b43cc87851a2e 0x45e18a8a0d0ec2))) (q (q (w 0x1b240fe80851055 0xafc49781bd022e 0x226c19a8809013a 0x5c400185e904ee) (w 0x81449b893105f2 0x14a04ec3f30292 0x24dc17c833d010a 0x1041a086ed125e)) (q (w 0x39c1f98707040a 0x20ac404809d0006 0x166a020c3f3040a 0x33c5fc857100da) (w 0x176c38383410716 0x14e0018041058e 0x27646188d5311c9 0x1aac0ff8b991a6e))))) (q (q (q (q (w 0x120421e882b00db 0x183c2128053072a 0xbe41078c4f020a 0x5c402183c9026e) (w 0xa5c06680090032 0x341c0208d8f0572 0xd042ed87070bd2 0x27646b8003058e)) (q (w 0x23ac41d806d0729 0x10f404e82050cb6 0x183c02984250902 0x3341078c4f020a) (w 0xf240b882b9052e 0x646c78009026e 0x17a468382f90682 0xc38385db058e))) (q (q (w 0xee2004c0410086 0x15d417d8361147a 0x10416385db0682 0x102a00cc0031732) (w 0x256c1db81ef137e 0x22ac0f9883b0032 0x10402185db11d6 0x2e6418282f90012)) (q (w 0x1b600182c70682 0x1904240843d0b75 0xd944b4805309a2 0x41416783fb02c6) (w 0x183c1d886bd084a 0x341c14b802f189e 0x2e6402085db0bd2 0xc163834106de)))) (q (q (q (w 0x2140f7402f8e0e 0x812029c82b1136 0x14c497409d8cb6 0xc1417c802f0452) (w 0x1b404e80031732 0x62017c00902e2 0x1b404e802f11ae 0xbe0b880410086)) (q (w 0x28bc00482131135 0xcd403d81fb0d9e 0xbe4004889b0f86 0x10411181ff02e2) (w 0x28bc0df4053805e 0x18bc0f981fb0d9e 0x7fc0298205013a 0xbe40048171005e))) (q (q (w 0xf740168ac6805f 0x3dc23b883b0206 0x163c0f98637122a 0x115c3e68953156e) (w 0x88c49383490c1e 0x29bc1e8855f03fe 0x30642ba82fb0032 0x10c38385e91a0e)) (q (w 0x176c14c80bd05f2 0xbc2518341058e 0x27445588eb040a 0x6600180410012) (w 0xda40ff82230581 0xa6406687070402 0x18bc1a082c70bb6 0xc020809d040a)))))) (q (q (q (q (q (w 0x86410f822a805b 0x10400182c70bd2 0x28bc1a7883a8083 0x2e6418287850dde) (w 0x644ad802d0082 0xbe4004809d1156 0xa6406684a30452 0xc16385db005e)) (q (w 0xbc05f40038682 0x16c03740038006 0x6613d85b88013 0x224440f8c730cc5) (w 0xde411f402d916a 0x25c439b8a7d0422 0x2c40c8847109fa 0x18440e402f94b6))) (q (q (w 0x13f4517801e8083 0x29f40208a5f044e 0x7e0018a5b05aa 0x22dc45882070719) (w 0xd1c4924043916a 0xe6c268855918aa 0x8a40eb862b03fe 0xba40fb834d0696)) (q (w 0x28345248a2d0dea 0x1e8c27e86a312e2 0xd14133804114be 0x196c22a40538706) (w 0x292439b81f700b7 0xc35189710412 0x1e8c53e804309fa 0x14c020c04100c3)))) (q (q (q (w 0xb32029ca7d0706 0x20744be806d87ae 0x14c41288291066 0x36ac39b405394fa) (w 0x20ec248805a813b 0x274414882b0fee 0x2f6635846680b7 0x2fe224872d0279)) (q (w 0xc345a782930ded 0xc34153879681cf 0x40e2b9808881ef 0x1ac42cb80eb0b25) (w 0x2882075cd210ace 0x26441c881d056e 0x4163e8882b1076 0x20a441581a11075))) (q (q (w 0x35443e41178fa2 0x354447411d8fc6 0x1bc444741378fea 0x52649b89650fea) (w 0x1f8c49286f110f9 0x3542424165891e 0x1f9449a82ab02eb 0x2640b2887f0323)) (q (w 0x6146d5878f0292 0x64441541499a5e 0x52422a816590fe 0x34bc6d58737002e) (w 0x16f420f81850452 0x177c47384150b6a 0x4ac28841498c86 0x245c44d88b7061a))))) (q (q (q (q (w 0x6460c2882b126e 0x22d40d0c2b7090d 0x231a0e0c7e31a86 0x123c3fa80e90342) (w 0x1cdc22a87bb0382 0x5c52d81851b56 0x52400182490322 0x16f44738229083e)) (q (w 0x190c2ef84150b6a 0x20ec1b881f68293 0x127c042801e8343 0xf0c62088028383) (w 0x7044808a5b0382 0x22ac0428000839b 0x240441d895b124e 0xd14020849e83af))) (q (q (w 0x33d2020c0031a5e 0x190c2ef8b87088a 0x7ce12481490c9a 0x7de32686430ac5) (w 0x37c0fdc60308a1 0x177c1bf837b0d8e 0x16d2100c64d0c86 0x33d20fdc5df03f6)) (q (w 0x816124864d0bbe 0x1e2c2ac814b0279 0x44c00480f31a4a 0x1ac07d88f88013) (w 0xc04089800903fe 0x8fc05a8a7d0386 0x8340214009828e 0xc140e780850e7a)))) (q (q (q (w 0x2611f8a7d0012 0x30fc1b581090289 0x147430280090646 0x1944321863b0a12) (w 0x16d46978c090b7a 0x1c424f8205088a 0x8044e6839503ee 0x7cc0248bcb10b6)) (q (w 0x193432185df01f2 0x934124830b0292 0x7dc4974009802e 0xea41fa8395105e) (w 0x1c4c67a8085072e 0x177c534813b0d4e 0x235c18581490c9a 0x1f9406a8d4f11e2))) (q (q (w 0x20ac124887f002e 0x3541a740098012 0xa1a021c82b0fca 0x8a41a786a50d06) (w 0x135c401406b81aa 0x23bc4fd86e3145e 0x141c0b880d500d6 0x13aa035c5df0c9a)) (q (w 0x1c4c0fe81b30dd2 0x1c643e86a708f2 0x2140388cdd0ff5 0x924035887910fa) (w 0x177c326850702e2 0x1c666e87ce80d7 0x1ba43f683d707e1 0x11e438981fd0366))))))) (q (q (q (q (q (q (w 0x1f7c04280710d4e 0x5c4002806b0fc6 0x177c32683af0a0e 0x127c0048c6b002e) (w 0xf5c2ae84588013 0x2094414856f12fe 0x8bc525406b89ce 0x3c446040718a12)) (q (w 0x1e6c0388bb905ea 0x14241eb8459140e 0x2482038c6b70226 0x142403889271772) (w 0x2554187844880e3 0x44c038891f0d86 0x234c1af40718d6e 0x23bc480848f0892))) (q (q (w 0x36ac3b7807081e3 0x22bc2de84e701e2 0x44c31d85b70c0a 0x147405a84010d6e) (w 0x190c2dd844509fe 0x1ba2038c64d0bbe 0x19343218abd038a 0x24bc53e8050816b)) (q (w 0x245c47889371262 0xa5c697807081e7 0x147430280b501e6 0x104435b81130ba6) (w 0x16f427f85070346 0x16ec2db8447088a 0x193432185df0012 0x2618581490ca2)))) (q (q (q (w 0x207441d8c1b103d 0xf5c0ae40719052 0x1a9c361848f0e26 0x248205ac13d017e) (w 0x1a9c48f89270932 0x3c4042813d016a 0x343c28e850900d6 0x226408e821680d7)) (q (w 0x87445140b5923e 0x21405a812b091e 0x98441a40b586e2 0x2fe2b7883b0132) (w 0x147405f80b500d5 0x5c0358c9d0a12 0xa5c0b885bd0802 0x13fc22385b70c0a))) (q (q (w 0x190c2dd84450a0e 0x177c32686510012 0x74c4f680d880d7 0xb404787c91a4a) (w 0x5c1b4802b004e 0x6cc0ec81db02aa 0x10dc1e983e307ba 0x18ec05f806b0196)) (q (w 0x5c428485bd0802 0x181414b8d0f07e6 0x2f2c1ca84470b6e 0x68c208851d0292) (w 0x1114283830b09fe 0x190c2dd837f082e 0x177c32686510012 0x15ac0cb8808804f))))) (q (q (q (q (w 0x116402b872e8057 0xac15f892f105e 0x226c49b89310256 0xfcc013882b122e) (w 0x5245e5851d072a 0x1424200837f0012 0xc2c27f81a30822 0x190c2dd84450a0e)) (q (w 0x177c44f85df0c9a 0x349417540278c86 0x28453e802b81b2 0x16452081e30b1a) (w 0x32c02e81c707a6 0x1a7412d402d8052 0x70424f83b51202 0xc1e18a7d0422))) (q (q (w 0x23c4073889480af 0x184402b406b91de 0xb431d843900af 0x61c1458a130b8e) (w 0x60c42d865106fe 0x141c00b85230616 0x111427f8417049e 0x9c11484010bbe)) (q (w 0xb6321864d0012 0x141c302844b0531 0x286328864d0a02 0x18ec21f84f90c25) (w 0x2d40fd84fe816b 0x193405082910516 0x174c32185df0b6a 0xb42da80270292)))) (q (q (q (w 0x13f2050c6430bbe 0x14205ac7a30d52 0x228c45287fd0236 0x14644a88991156) (w 0x1e8c1018a5f13c5 0xfcc53e80b100a2 0xa942a3802e817f 0x2c402880bf0406)) (q (w 0x2f4c401402f94fa 0x10404288f91202 0x8fc3d181bb005e 0x29f4058821100a2) (w 0x13a2017c0171a1e 0x1e2c69283fd05d6 0xda4022808f14fa 0x7640ed80170116))) (q (q (w 0x1ba41e982550366 0x181401780290196 0x216c0c485010a3a 0x345c380491796) (w 0x16f40508cf1000e 0x9c114802d0b6a 0x18ec2ef830b0012 0x524328864d0c86)) (q (w 0x12f40ab84fc8013 0x23c3c58d2503ca 0xda413e82b300ba 0x15640f381e3062e) (w 0xe2c06783cf0112 0x190c31d81630a5a 0x14241f986510c9a 0x200a013cd2f002e)))))) (q (q (q (q (q (w 0x474534811b0e7a 0x349421483fd0362 0xfac2a640298f16 0x333c54580d100e6) (w 0x6cc28481470052 0x2052014c1a9035e 0x474253402d864e 0xbe534811b11de)) (q (w 0x1e441cd8379126d 0x11e439b81fd152a 0x4f435186a712e2 0x1d40d8802d005e) (w 0x105c2228039006a 0x2b8c17785bb088e 0xda418283250566 0x194453e849f0052))) (q (q (w 0xca4697801707e6 0x33fc0d986031292 0x6a40d7864d0c86 0x1fe43028027001e) (w 0x9e2ef80090c76 0x24b443f808504bd 0x1fba014c82b11e2 0x222449088a50106)) (q (w 0x1f94041889a805b 0xbe415891710fe 0x2302022c02d1069 0x257c49088a501ee) (w 0x23bc3da89008093 0xfac1f3854c80e7 0x7c203ac64d0c86 0x12e32686430096)))) (q (q (q (w 0x177c20b80930b75 0x1d441fc8098811f 0xfcc01483630662 0xb5c58083f306fa) (w 0x31e414e81ab0096 0x1d467f81b30652 0x190c32681630206 0x24e6b481ca8097)) (q (w 0x1d0c512803b0611 0xee1b48147085e 0x1d0c01a8a250df1 0x10bc0ff819d034e) (w 0xbbc5a48a7d0076 0x110421f85bb0126 0x12c30984570872 0x6cc1c380750052))) (q (q (w 0x58c67f83290206 0x1934321863b0bbe 0x5c1f980090ca2 0x29141bc403b9a5e) (w 0x1062025c37d177e 0x127c025c04b010a 0x33c4200804514fa 0xfcc32185df000e)) (q (w 0x23a003cd2f002e 0xe2c003803904b2 0x54625808907a6 0x7140e381df0052) (w 0x193432185df0366 0x3c69783f30012 0xb4025802e800f 0x33c42008a7d093e))))) (q (q (q (q (w 0x155c00682b307a6 0x5c01d800704fa 0x193432885df004e 0x9e69783f30c86) (w 0x6cc016c1330051 0x174c26582b304fa 0x5243288d2f004e 0x1db2013c3f30012)) (q (w 0x5545f281c5060e 0x2b8c124861d04fa 0x193463c86510566 0x18941b840398c86) (w 0x1e2c36483fd145a 0x51c04f8d250612 0x156402e8a7d093e 0x40c66681cb00ea))) (q (q (w 0xc1f9864d0652 0x190c07a8039002e 0x177c0a48009004e 0xfc380403b8366) (w 0x1e2c36483fd1492 0xe2c5968d250612 0xf4c53e849f028e 0x77c62586b10112)) (q (w 0x58c0ec81c703ba 0xc32681b30076 0x190c07a8039002e 0x177c0a48009004e) (w 0x1c143338c9c8077 0x1a84018403f94d2 0x28c692803f027a 0x156453e849f028e)))) (q (q (q (w 0x1402e83d300b2 0x155c2a781f102c6 0xe401d8cff04fa 0x19342ef80170786) (w 0x3d41f980090292 0x9c0018a5b0c86 0x189422a8936804f 0x1a8c4b88a2d0e6e)) (q (w 0x13a409e403187e6 0x924016403989fa 0xb60d983f30396 0x27c3a18a250611) (w 0x64453e814708aa 0xacc02e84cb0006 0x6cc3bc8075005a 0x33fc194800f0206))) (q (q (w 0x24328864d0c76 0x10e42db822907e6 0x190c2ef85b5002e 0xb601385bd18d6) (w 0x1bc4b88d250071 0xcbc24f81470dea 0xa6400183c3053a 0x71c0c684cb03e2)) (q (w 0x193400282b300ba 0x5c1f980090ca2 0x190c2ef85b5088e 0x58c01385bd18d6) (w 0x2cb4015403b805a 0xe2c53e849f028e 0xc358808907a6 0x77c0ec81dd1896)))))))) (q (q (q (q (q (q (q (w 0xec13e81c5000e 0x100400b802d02c6 0x16f42db85b50452 0x193432185df004e) (w 0x67c18385d2800f 0xd3a013c0f50c3a 0x29f424f84551316 0x349401a837d019a)) (q (w 0xa40718a91010e 0x99c01e83ab0c26 0x2c196839508ee 0x6cc00b80090bbe) (w 0x52413e81cb004e 0x2242b4800f0a52 0x190c31d8c7901d6 0x102a016c0070c9a))) (q (q (w 0x1f540bd808501aa 0x21dc381884d0de6 0x105c12685ba8077 0x28942e6403f8bbe) (w 0x21c6928743006a 0x111c01480e3032a 0x61401e83ab0872 0x2c0168395170e)) (q (w 0x6cc013803f0076 0x5242ef827d0396 0x2242b4800f0012 0x190c31d8c7901d6) (w 0x1c1c180170c9a 0xb652f80b4804f 0xd8c69280d9093e 0x10e4222832d01c6)))) (q (q (q (w 0x132c67885d30802 0x15a400780090bbe 0x3ac00883950112 0x193463c863b000e) (w 0x6cc0a4800d0c86 0x36201ac0270392 0x11140718d25005a 0x360a016c4010872)) (q (w 0xb45c3803d88ee 0xd400183c3093e 0x14ac2ef81b30392 0x5240138011072a) (w 0x3ac0448569001e 0x1934321863b18f2 0x38c015402d800e 0x8a42008439088a))) (q (q (w 0x127c01e889f170e 0x2af42ef8b3314fa 0x52400883950a56 0x3ac0448569001e) (w 0xf4c003863b18f2 0x190c326802d0aae 0x1cdc086402b804e 0x19cc08e8a4314d2)) (q (w 0x45c1be84b707e2 0x19ca01acd25030a 0xdf406c849f0f46 0xcb451d82670606) (w 0x11140718d25006a 0xe0c32884010872 0x441ca8017157a 0x2242b4800f0292))))) (q (q (q (q (w 0x1c31d8c7901d6 0x1934016855707a6 0xb6013802b0c86 0x184c22881a513b9) (w 0x3e40168b8708ee 0x341ca852b0056 0x5c01380050022 0x3c00481490bbe)) (q (w 0x31e407580890ad2 0x1c32686430c76 0x9e40ce8d80800f 0x19344b4800f8596) (w 0x6745b240118ca2 0x34dc0d68ac4804f 0x445c38447004e 0x1934321863b0bbe))) (q (q (w 0x452008c1630ca2 0x8342c4402b993a 0xcc01580850092 0xa8c17386a714f2) (w 0x2e1c1e186130a12 0xa640668441088e 0x190c31d85df17f6 0x44001810b0ca2)) (q (w 0x122015c149000e 0x4a4480402d8dce 0xb4042810f11de 0x8a40c883c30546) (w 0xa7416586eb113e 0xc52d810b0c86 0x240428a88fa805b 0x24c2019c085021e)))) (q (q (q (w 0xcc00f40358092 0xc01ec3c30546 0x2bfc223809a808b 0x440048181008a) (w 0x2bfa024c149000e 0xa34015404b8732 0x190c2ef84470b76 0xb414c402b8092)) (q (w 0x177c00880490056 0x4600381490ca2 0x12c00180070079 0xb600b82e08057) (w 0xdec06f860708a1 0x7a01ec5df06fe 0xf41f680499a4a 0xac64a885b005a))) (q (q (w 0x1c0a4864d0c76 0x12c00880030c86 0x19442ef82990536 0xb610d80488057) (w 0x1d6c69480e7108d 0xf6437884300d2 0x7fc01e802d0089 0xc00385df0056)) (q (w 0xae02580110c86 0x29240d081c1023d 0x127c29a86a3141a 0x111c2dd822914fa) (w 0x177c025802b019a 0xc52d80070c86 0xa4422385ba8057 0x732016c6430bbe)))))) (q (q (q (q (q (w 0x16dc14b85bd053a 0xb432186510bbe 0x1c0018a7d0056 0x10e42918056807b) (w 0xa2c114863b0bbe 0x232c1f68032808b 0x216c0e083c31a4a 0xf40228a6b170e)) (q (w 0x19342ef849f003e 0x4432180070292 0x22fa00fc0030056 0x20cc48f88a301ee) (w 0x2bc4f9818c807b 0x44015802d003e 0x11541d340118012 0x7e4b880310e6e))) (q (q (w 0x80c00f80330071 0x99c53e80b100a2 0x349400b80528057 0x1934015802d87da) (w 0x190c00a8d2f000e 0x132c2e985bd0bbe 0xb2015c1490022 0x1f7a016c64d0c86)) (q (w 0x6ec47780318106 0x10402887a3010a 0xb41f98017093e 0x540038a7d0056) (w 0x174c2de85df0c86 0xae0a480110996 0xa2016c0d505ed 0xfb41f9802989a6)))) (q (q (q (w 0xec53e81450016 0x2afc0d981c305be 0x243268147075a 0xfc0b180111a5e) (w 0x2e32181490056 0x18ec1d683230371 0xee0b586510c86 0x34bc68a81b30051)) (q (w 0x99c269402994fa 0x99c01483050bc6 0x2c53e849f0076 0x4469780090ca2) (w 0x2e321802b007e 0x21fc3f280d50949 0x4f2015c82b0053 0xfe697803b84ba))) (q (q (w 0x20a4419809900d9 0x134a01fc37d007e 0x1ca020cd2f0132 0xac01f8041010a) (w 0xfe2a289268057 0xe3c01f865b0171 0x1260428672808b 0x124025c0d71055)) (q (w 0x44c015838f008a 0x4469780070016 0xfc0ae400b802e 0x196c25b402b9202) (w 0x1e2435c80d50093 0x14665c886f1a52 0x1f8c3f683d7177d 0x196c64587150fbe))))) (q (q (q (q (w 0x14c41f849e80a7 0x34bc32d8c8b145e 0xa1412b823c80a7 0x1f7c06a84a5050e) (w 0x21403e80811192 0x12243728053093e 0x5ec697859d0cb6 0xfcc196818480a7)) (q (w 0x35425b805784ce 0x23ac480883b0fea 0x35409f40598c9a 0x23dc3f58a2f010a) (w 0x196c0298c8b1062 0x223a029cd2f00b2 0x34bc40d887d0f6a 0x1c004805100a6))) (q (q (w 0x5c171800b0022 0x14e326805680a3 0x21fc3f280d5096e 0x235c41588f10eb6) (w 0x2c008801700a2 0x15e3da892080a3 0x1a4048848f0875 0xd7a02cc73b10de)) (q (w 0x143448e405d86f2 0x226418983110cba 0x125424b855b0db6 0x1dbc02e86c3091e) (w 0x12346d589f5145a 0x17c463405d9916 0x7426987f5012e 0xdc401f808300f2)))) (q (q (q (w 0x251c455888f12b6 0x20ec49388e910da 0x63c697805d1202 0x322c1eb82da80bb) (w 0x25544af89210256 0x174452883511f6 0x1661f98d2f00b2 0x226c1d381bd08dd)) (q (w 0x16448b88f1125e 0x22da02ccd2f07e6 0x63c196812b003a 0x1d6c497887f1136) (w 0x235442b891711e2 0x34bc326882b1252 0x2894692869a803b 0x25a424481ff0442))) (q (q (w 0x176697864d00a6 0x1e241eb824b19e1 0x17439d801310de 0x139432180151a5e) (w 0x7402e80690996 0x132c2de85d300b2 0x440058051002a 0x52432185df000e)) (q (w 0x8dc41540078012 0x194432180228013 0x245c09a88f08017 0x1cdc0ca40119056) (w 0x5c0b280139b56 0x31ac0c282490452 0x11dc6c884dc803b 0x190c31d82dd0c22))))))) (q (q (q (q (q (q (w 0x318a011c6510c9a 0x7ac2cb855100aa 0xf7a028c2190ad2 0x7a402a855107ce) (w 0x19443218d9080ab 0x11444f980f880b3 0x11dc30682890782 0x8c02880590d22)) (q (w 0xe0432685df099e 0x9342d98acd09be 0x190c180863b0492 0x16bc00b801d0ca2) (w 0x3b44904023800e 0x115c361848f0c1a 0x29e439b842d08aa 0x19cc3538971007e))) (q (q (w 0x354255403f827a 0x21e448087df091e 0xfa028c82511de 0xfcc028849f010a) (w 0xfe2ef863b18d6 0x24bc49884130085 0x245c478893710fe 0x2c8201fc03f0087)) (q (w 0x147423982dd0432 0x134401f8b070692 0x44c00e80170046 0xe04328864d0602) (w 0x16bc1248acd098a 0x7631d8643000e 0x8e44781750fe9 0xfe26187b51a85)))) (q (q (q (w 0x19ec0da81170046 0x31540c282df02ca 0x123c01540238c76 0xc64042811d06f2) (w 0x1c4c51783a3069e 0x127464587610e6e 0x31ac1f9848d1b56 0x34f461c83788057)) (q (w 0x20a42b78099106a 0x8c021802b104a 0x77c05684d1002e 0x131400e81b3038a) (w 0x9241148acd09be 0x2f200ec00718d6 0x8e31d85df1816 0x31ac24f84d30bc5))) (q (q (w 0x92400b8a7d04ce 0x2b3400e8323060a 0x19cc0e7401d800e 0x51c24f8b2d1a4a) (w 0x16f42e9845108f6 0xe2c1c885b90766 0xf7c6b384170b2e 0xf4c031815918c6)) (q (w 0x79c53f8a5b13e6 0x154182832303c2 0x177c0e284cf05fa 0x194432686430c76) (w 0x2b3400e86b70226 0x1b040e7402b800e 0xff200fc267003e 0x2b40518d250f16))))) (q (q (q (q (w 0xbf404581b303ba 0x16f400f83051472 0xb740a3849f0046 0x137c3288643002e) (w 0x29f4133802b0226 0x2b3400e86b713e6 0x2c842f7401f800e 0xbf42578017015a)) (q (w 0x28f428e80a904a6 0x194432686430c76 0x137c1c085df003e 0xac2688acd003a) (w 0x10e42dc401f800e 0x10e32185df0c0e 0x1adc2ef871d025d 0x14632883231472))) (q (q (w 0x1144282807f1911 0x156328864d0c86 0x290c3af839f0745 0x29f424f84550e6e) (w 0x16b43028055072e 0x31541f9804300a2 0xbf40d981df015a 0x7c4578323002e)) (q (w 0x1944321863b0bbe 0x2b3400e84df098a 0x7e003802b09a2 0x21443c80d50fbd) (w 0x12946458a2f027a 0x7c0c28017022e 0x2b3400e86b70226 0x214008401f800e)))) (q (q (q (w 0x1adc08988f11056 0x740038acd003e 0x100c49740118056 0x4f200fc91711e2) (w 0x29f400f80850bda 0x23fc25f88fa8087 0x1f7c34e84c10666 0x7c02188f91202)) (q (w 0x29f400b849f0786 0x44c00880030216 0x1344566801d0d6e 0x4663580070056) (w 0x6f435187611a79 0x23c444d892f0592 0xe3c018401d922e 0xc69e882510f2))) (q (q (w 0x354173401f837a 0xae41288790fbe 0x26ac04c804b08a9 0x1d9c4d689f50056) (w 0x74001801f0ed2 0x20740878470803f 0x214030404394ba 0x7c41988f900a3)) (q (w 0x226200fc3450086 0x7c477882900a2 0x12200fc345098a 0x10e48b8927023a) (w 0x58451783d910e1 0x297401780499916 0x338c352402f8006 0x223c0df817b00a3)))))) (q (q (q (q (q (w 0x144164405592a6 0x196c496889b1a36 0x8642ca850900aa 0x10c01783f30ad2) (w 0xc326863b010a 0xc444a402f893e 0x20944778879071e 0x5c00f84cf005e)) (q (w 0x440038acd098a 0x1ac458401f8006 0x22c2017c8251202 0x2404018c8950186) (w 0x584021405191e2 0x206c28c883080ab 0x15652e84bd00aa 0x1f9202cc0490085))) (q (q (w 0x21fc45b805d814e 0x1d7c162803080bf 0x8e2018c7370e72 0x225445887df061a) (w 0x1861338879193a 0x228c247803106f1 0x21402c40319132 0x1661338a5d00c2)) (q (w 0x240449380850091 0x1661338a5d00b2 0x1f8a030c0d5096d 0x12604280610092) (w 0x21f44388001110d 0x3da000c0850092 0x1f8c3ec87f5010a 0x1263f287df0fb6)))) (q (q (q (w 0x21409f80d31379 0x5f41568123024e 0x249c44c88b50d82 0x214c468891911de) (w 0x322c5178dab0dea 0x2140b0406184ce 0x1152034c26714ba 0x1a444d88ab091e)) (q (w 0x29741338dab0e6e 0x12437f806100a2 0x16c52e86430bbe 0xc2024c26714ba) (w 0xd4106802f0df6 0x122017c033007a 0x46008801f002e 0x7e2ef84730b85))) (q (q (w 0x22d2018c0411055 0xce45b88c70f6a 0xd6261803f01d1 0x296c00b82670062) (w 0xfe06a833a807b 0x23c443f87e51a36 0x99c018803d0083 0xf600b81b5099e)) (q (w 0x12608e87b5026d 0x4201ec03d000d 0xd408240518f4e 0x15642a180c70012) (w 0x99c326863b0b2a 0x2202dc3c314b6 0x68c0d68bfb0026 0x4401e805100b6))))) (q (q (q (q (w 0x5c52d800704ce 0x2401a8070807b 0x296c26782670d26 0x1460d281ff002e) (w 0xcc020804908c5 0x6d452d82670062 0x7fc1108d2500a2 0x1c2678011007a)) (q (w 0x6cc1fe403d802e 0x2944b781130aa6 0xdf42b380550b26 0x184c69285af08ee) (w 0x7fc0d282210c1e 0x194432686430bbe 0x1c26784df0702 0x18ec008801f0a52))) (q (q (w 0x16b415a84508083 0x11dc1ca8779077a 0x16543ab85671a4a 0xc401980410b32) (w 0x137c1c0864d0bbe 0x5c52d800704ce 0x18ec008801f0a52 0x3c1fb4041807a)) (q (w 0x19342ef803d0082 0x4400383810ca2 0x83402b8930801f 0x10a01ec03302fe) (w 0x10602b8667091e 0x12644780a70fe9 0x1f8a028c05d10fd 0xf9202ac0a70f6a)))) (q (q (q (w 0x20f424780210e86 0x136c02a887d10ea 0xf402480510082 0x296c13380310066) (w 0x24c410680508067 0xdf201ec82b116e 0x20aa019c2670066 0xa940554041998e)) (q (w 0x21e447d87910fbe 0x296c13388f31096 0x214171803318e6 0xcc020803100b2) (w 0x1c26782670b3a 0x18d2018c00f002e 0x1c46c182490882 0x1424285820d1072))) (q (q (w 0x20ac418818b106a 0xce1e186510c76 0x18ec3bc8bed1b01 0x11044a440498ca2) (w 0x1242d78635052a 0x194431d85df0c62 0x1260088163000e 0x296c13380350011)) (q (w 0x72403185508013 0xe442b980091666 0x111c1d085b90ba6 0x58c32686430bbe) (w 0x12400880170066 0x1c267800f0062 0x4432885df133a 0x92400440518062))))))))) (q (q (q (q (q (q (q (q (w 0xc4019804900a2 0x1c2678017001e 0xbc0eb40098022 0x7452d859d0546) (w 0xf0c1b284e7001f 0x18ec2ef802715da 0x9dc26286510c86 0x1c00484d10306)) (q (w 0x3c1e140278022 0x141429081ad17f6 0x9dc0c180270896 0x131432686430bbe) (w 0x2426884e70022 0x3fc438400f800e 0x21e440d887d110e 0x99c2ce8000804f))) (q (q (w 0x3c26884e714b6 0x1c2628009003a 0xf5c0de853e8003 0x4414856f103a) (w 0x134452d8267098a 0x2e42000c009000e 0x23ec3ef802b12e6 0x139c00780270002)) (q (w 0x1674004800709a2 0x3541eb84048003 0x22fc639802b8fb6 0x440f88b51162) (w 0x13142ce801d004e 0x2426884e714b6 0x184a000c00f000e 0x5c000401d8a4a)))) (q (q (q (w 0x9e26188f08003 0x72017c2670079 0x1bf4368832b053a 0xeec1d284570e2e) (w 0x29341d2401d841a 0xe4c3ed40318632 0x741d2881f10e6 0x7652d82670062)) (q (w 0x21cc45a802b117d 0x124a015ca5b103e 0x83405387e70fa6 0x13ac01087168063) (w 0xc443e883d1102 0x296c133849f041a 0x2f02010c02f0056 0x7b4182827f0452))) (q (q (w 0x1a0c37a8d3d0d9a 0x1a8c35289710ec2 0xc6406a80a7054a 0x24844aa87ef1112) (w 0xdcc0158021106a 0x131431d85df003a 0x1344133801102c6 0xbc00080070012)) (q (w 0x6007801714b6 0x23ec3ef820d014d 0x441288791162 0x600b800f04ce) (w 0x83443c82730fbd 0x86042849e803b 0x760208c73003a 0x7441a808511f5))))) (q (q (q (q (w 0x600780170002 0x17a00ec2670139 0x10fc1bb801d032a 0x7fc0d2819d0a0a) (w 0x99c326863b06ca 0x8424f852114b6 0x400b800f0bbe 0x44004800709a2)) (q (w 0x7c04a8026803b 0x1ef411085990eae 0x1f7c06a82a50416 0x209447888791162) (w 0x42908017003a 0x296c00484d1001e 0xe04326863b04ce 0x6008800709be))) (q (q (w 0xd4004ca690051 0x193419683830006 0xe04029849f0002 0x3e00b8011000e) (w 0xc697848f09a5 0x441c080530002 0xc021401d800e 0x8653e82b0803f)) (q (w 0x240200fc01f11dd 0x223c4af87f50042 0x5c007801f003a 0x3e24f80010006) (w 0x2200ec4d71011 0x34bc029849f001e 0x440008003002e 0x1f92000c0070702)))) (q (q (q (w 0x322c517882b003a 0x263ae88b6800f 0x21fc6a78017000d 0x22003c917030a) (w 0xc52d8dab0dea 0x32445b87e5056e 0x61449b80070006 0x1e49a80010ca2)) (q (w 0x21fc3f2826f1011 0x10e43088c2d05a6 0x18ec2ef85b90802 0x42e5882b0c86) (w 0x2648b8007126e 0x1c6c3f280d502dd 0x904131889b10fe 0x24dc00482290486))) (q (q (w 0x441580070b96 0x16d42628064800f 0x223c21c85091496 0x190c2ef83370586) (w 0x1c332865b0002 0x35452889ad0eaa 0x259444787f51156 0x2600386610cb6)) (q (w 0x249a007c5cb12c9 0x11ec310804b0012 0x3c4b283370872 0x1c000865b0cc2) (w 0x3e69780128013 0x40078259066d 0x5c6978009000e 0x177c20b82448013)))))) (q (q (q (q (q (w 0x1f6a007c0010c86 0x350458a835708da 0x119c37a8a2f01d2 0x296c1338dab1916) (w 0x99c00382f3036a 0x29f400b800914b6 0x47409c84488023 0x25c450385350072)) (q (w 0x9ac1a5800b0dea 0x100421c8611053a 0x190c31d85df0b72 0x127c0048a5b04ce) (w 0x42e5800f002e 0x8a009c01114fa 0x99c003801304c6 0x29f400085cb0012))) (q (q (w 0xc6c45540138022 0x2a00eca5f0ffa 0x4c182801d0486 0x400885cb001e) (w 0x100422b8b548017 0x231c06a826f044a 0x21cc45a87db0ffe 0x4400585cb04ce)) (q (w 0x18ec2ef8017093e 0x296c00380010c86 0x32401a40098012 0x18ec21c8c2d0ca2) (w 0x42c0018a5b0002 0x45a005c0070012 0x2c24f400f94b6 0x1d0c4d685348017)))) (q (q (q (w 0x3340078a5b032a 0xe2401282970222 0x1aec2dc851f04da 0x42c12080c90016) (w 0x400380090006 0x62ef86430ca2 0x3072003c39d0835 0x17241ca400988fe)) (q (w 0x3e3d184e88017 0x283430489930e19 0x4635286830d46 0x1024256871f0991) (w 0x761688d588027 0x7e0cd819309dd 0x8662a83e9009d 0x1864337833f1435))) (q (q (w 0x961a182e48047 0x11c62a819d0e51 0xcfc1908cc2804f 0x294c34283948053) (w 0xbe32d895a8057 0x2f1a018c65b1011 0x287c1ca83bd081e 0xe5462185770002)) (q (w 0x8423b8ae7160e 0x19dc3358577192a 0x6430840338a3a 0x420a85c9089e) (w 0xd606a8a508033 0x222a01ec61b0551 0x10619c8a5b0006 0x248a021c0d50819))))) (q (q (q (q (w 0x21447e4047820e 0x13e2af89328093 0x1222028c0490279 0x25844b186570082) (w 0x15fc15d4053935a 0x50c00d81f906d6 0x104028401b809a 0x46c491404d80a6)) (q (w 0x13641b804d1022 0x1dc499855f008d 0x6c40887cb106e 0x6e020804d0cda) (w 0x222c02080d508bd 0x6c41b87f10006 0x12441b401b809e 0x26ac453401b8036))) (q (q (w 0x322c51789230036 0x20dc020804f11fa 0x11e24789628037 0x6c133804109a5) (w 0x6e4998923008e 0x502020c1b30851 0xcfc01e40478256 0x11dc00c8394807b)) (q (w 0x12632d87f48033 0xb4413a404d8fca 0x6cc3418a36809f 0x5ec09f840b0d4a) (w 0xbe017892e80a3 0x6f444d865b076d 0x99c19f8053805e 0x8d41168aa480ab)))) (q (q (q (w 0xa14141817302f2 0x196c43740578c5e 0x94400e80598eb6 0x761338b3f0caa) (w 0x15402983f3030a 0x8a46b5801a80ab 0x23402a405b80ae 0x196c4a9405d81fa)) (q (w 0x196c46a405f925a 0x384464406191d2 0x1a9c389837306ea 0x251c32d892880c7) (w 0x346c011801a80cb 0xc317828500ae 0xa84140406984ce 0x8a433f84570b76))) (q (q (w 0xe3c14385290aca 0x13444968d1b00b2 0x18642ea80230052 0x6cc00186550c5e) (w 0xf6c00b87210d06 0x1ae13383f305b2 0x1b63ac82570d1d 0x346c00f851b050e)) (q (w 0x13540af892d0796 0x5c034806b0036 0x534001862f0fca 0x1a0c2be802f036e) (w 0xfcc03285e90e9e 0x1b428d401f84ce 0xf5426382870336 0x15c0af895302f6))))))) (q (q (q (q (q (q (w 0xc317801b09aa 0x15f401781b7029a 0x99c1f980650bd2 0x30d433f828080af) (w 0x254c02c838f0a52 0x15c30c80230052 0x12416c801707b6 0xc32a801f0cb6)) (q (w 0x1a0c13383f30366 0x18c02e81850e9e 0x4fc35286a70e26 0x7e029862f00ee) (w 0x19dc5d68b2500b1 0x17c28e83430692 0xcfc0d9817102f6 0x99c1f983db030a))) (q (q (w 0x13542d686208047 0xd0c1a4815f00b2 0x99c1ed81850006 0x12632d87c28053) (w 0x2e2c33d80570446 0x18413386550642 0x15e3a7868307e6 0x1b4c10a86ab071d)) (q (w 0x15c02c818f0d5a 0xa1c12b802909a2 0x18bc1ed8023050a 0x6dc0a68267068a) (w 0x1940c2857d005e 0x1a0c1f98053003e 0xd6402d8282803f 0x18bc341801f053a)))) (q (q (q (w 0x194133833f005e 0x1540d9805300c2 0x8e02487cc803f 0xe3a024c32100b1) (w 0x7e00f86a5069e 0xc43f865b111d 0x53c00d405584ce 0x16420083971716)) (q (w 0x114c2de84d100af 0x14242948a4b089e 0x11ec06083db0052 0x1fd416c80170cfe) (w 0x17642be82670caa 0x15c02f405b830a 0x113c22985bd09a2 0xf6c01485090a52))) (q (q (w 0x5c33f847b0182 0x16c32d87e505b2 0x99c32a81850bb2 0xa0406a80cd0053) (w 0x7c02dc0e500af 0xc01783f300aa 0x7e025805304ce 0x12613383230091)) (q (w 0x14e02a80e50095 0x30402680d50095 0xa1c029828100bb 0xe140bd86cb0d06) (w 0x9a41a4805f00aa 0x18bc0c2805905a2 0x7fc11480030caa 0x18e1338219043e))))) (q (q (q (q (w 0x18a034c62f0dbd 0xe2031c3f3003e 0x3e317800f063a 0x14c401cc085071d) (w 0x134025806b80aa 0xda414e818505b2 0x18c11482670caa 0xb64035804c80c7)) (q (w 0x12c0c28229053a 0x16bc26a406b84ce 0x113a036c15f0692 0xa0423d80c10a46) (w 0x33406a80e5009a 0x1ac036805f024a 0x8a400f80030caa 0xfcc19f864b0ca2))) (q (q (w 0x18c0258055030a 0x18e025803904ce 0x17a035c0390095 0x7bc192817b147a) (w 0x1540c2830505c6 0x226c32d88aa80db 0x17c02d812480df 0x99c00180490686)) (q (w 0xbc0318229003e 0x1b4037405b80aa 0x8a4035804b00b6 0xfcc017806304ca) (w 0x57c16184d480b7 0x10d2031c0030a3a 0x2c441cb83950ac2 0x662036c1710a0a)))) (q (q (q (w 0xf842ca806f062e 0x18414e82d10bfe 0x17544b483690036 0x99c32a86470c96) (w 0x154032802f0afa 0xe3a030c1850bd2 0xa7416c804d007e 0x5ec025865506d2)) (q (w 0xfe133818500aa 0x1b94344877b05d9 0x14f429d4065944a 0x1943aa8769188e) (w 0x193c19f806f0466 0x195400d84c7007e 0x12c017801f04ce 0xfc201fc05502f6))) (q (q (w 0x8c03b838f008a 0x25a42e5805907da 0x193c2db88e7002a 0x16c13380030c8a) (w 0x139c268804b030a 0xc60188814808b 0x13406a82f70232 0x19541b4829d05b2)) (q (w 0x19602a818504ce 0xfb4038c0770045 0x172c512805903fa 0x239c00a89690e2e) (w 0x191432780450b6e 0xc317806f00ca 0x61402d801f04ce 0x134402a817b0096)))))) (q (q (q (q (q (w 0x5601f806109ce 0xbfc02681130059 0x19ec30c829d05b2 0x195401f8015067e) (w 0x12c0c2805b04ce 0x15a00ac05502f6 0x99c00184610962 0x8c03b8055005e)) (q (w 0x354230402d8096 0x2ec018403f809a 0x28bc016805780de 0x88c1c280230d9e) (w 0x18bc0bd801503fe 0x12c02a801f04ce 0x1c84036863c802b 0x1da43b1829d0dca))) (q (q (w 0x14ec1408153057a 0x842ac80330012 0x16542cc84c509aa 0x19dc031802502ce) (w 0x175c2bb851d02be 0x2613380030caa 0x17c0bd806b0815 0x7c01781850012)) (q (w 0x12c02a804d01aa 0x7402b8022804b 0x7fc1a8835d0446 0x760c282670c5e) (w 0x1abc00d8509188d 0x192c327833f008a 0x1d3c00e82670caa 0x7f436787150d96)))) (q (q (q (w 0x17c0bd801500d6 0xbc0c2804b0012 0x5600f862f00aa 0xa0408c802900dd) (w 0x12c434c8031019a 0x5425d80230816 0x1ac0fe86cf145e 0x5ec01280fd05b2)) (q (w 0x154025800900be 0xc317802f030a 0x6a004c01f04ce 0x4401a40158b76) (w 0x99c32a80d50256 0x2600483f2803b 0x7e39187130d15 0x99c32a83210cf5))) (q (q (w 0x191419f8ccc804b 0x5a419b8ab70053 0x2c55b402d8c9e 0x76c53f83ff07c6) (w 0x16410c815b06ce 0x18443278067005a 0x191419f80090e6a 0x99c32586550aca)) (q (w 0xdb41ca400b86ee 0x15a42b3802f80b2 0x1cd42b285270016 0xcfc033864b0caa) (w 0x1914327800904ce 0xb643258c1d07e6 0x7c21a400b84ce 0x8cc0074033873a))))) (q (q (q (q (w 0x3344077801b0366 0x99c19f864506ce 0x195435e80090ace 0x21403780550c96) (w 0x99c025833f071e 0x242b38a890a3a 0x133c0bb80ee801f 0x2a2462a800f004e)) (q (w 0xe3c042803300be 0x15423f80e50ace 0xa041f987350096 0xc005845708f6) (w 0x2419f80670c96 0x99c16c86450c9e 0xe3c1ce805e8017 0x11fc08c80210aaa))) (q (q (w 0x12c037803100a6 0xcfc033862f0e6a 0xd54322864f0012 0x11ec14084570016) (w 0x3e1f982670006 0x6cc69083ff005d 0x11e427781fd098a 0x5ec35286a70e9e)) (q (w 0xc402f8077078e 0x12c02a806f0046 0x1cd42b283770a4e 0x3c60e850907e6) (w 0x18bc16c800b0286 0xcfc033864b0caa 0x1914327800904ce 0x131406280148017)))) (q (q (q (w 0x13bc14e82290466 0x14240bd82f7050e 0x15a462a859500be 0x192c32a862f0432) (w 0x1914327800900ce 0x1a943a786830232 0xcfc037803108ea 0x99c02a804b01aa)) (q (w 0xe52007c00b009a 0x5619b836d15ae 0x6cc4cc840707fd 0x18bc14381250dc2) (w 0x162010c17b0012 0x193c0338015001e 0x159432280090e6a 0x99c19f864b0caa))) (q (q (w 0xe401b8552801f 0xb402c856d07c6 0x1cd432784e702f6 0x19542b28645067e) (w 0x15402580d50c96 0xe44005804d04ce 0x9e004800f0ace 0x17c147851d15d5)) (q (w 0x19540078391004e 0xfcc32586510012 0x266418f838e801f 0x5ec14380278dc2) (w 0xd24307805f0a12 0xd6c119805905a2 0x192c32a862f0036 0x15402580d500de)))))))) (q (q (w 0xa042b4800b009a 0x1cd4007856708ee 0x2419f806707e6 0x99c00186450c9e) (w 0xe3c0428032805b 0xa04016802b00be 0x19c001856708ee 0x1cd400784570c9e)) (w 0x354322833f0012 0x99c1f980550096 0x15c00b009a 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16309280983),(1,1581239),(3,12618036865563303231567),(4,1917057),(5,136902016704641),(7,136903694737537),(8,47691247123544677402412950122941071382),(9,284754017687192385712879280150),(10,5050929130654787662626817989681333),(11,1826969),(12,348490687152838396466774409911297761624250),(13,1982578),(14,3854093618579746677975491692191769),(15,1544791302876028942),(16,41543263357359346368626957160433238030),(17,9664733200),(18,842274297536184449),(19,11474455835380789469239),(20,71939794188743397002961068),(21,1121530463540207745),(24,1056796),(28,8657297423),(29,576494839244472334),(30,9076883580982811697339),(31,45943940653051296037986318),(32,770141926639976462),(33,2029358043981989224465),(35,86441553689123015700430862),(36,103916399558785),(37,1056798),(38,10201604120),(39,75264635151416730710327444),(40,41542228991625290699303020487208255502),(41,8657756183),(42,1056822),(44,98967590600833),(46,633900564749365194468350156823),(47,15436095590),(51,1126030764498788538),(52,38989887049626271401426966),(55,12483305530),(56,79173494497295),(89,609139647826995971546676347014),(91,55501394720858072778841056701000843278),(110,9224493568967516709034),(119,9224462037171243163818),(128,74357424408491479600349384),(146,3800277004654282457102),(150,1085496717980688557),(152,287236849089221411937397956634),(159,1288063580368977934),(168,216193674915266577),(173,9445818463007631081648),(194,2031745),(229,102266125508746),(232,37781108803954885181751310),(234,13087285345),(250,8321982491),(307,1572993),(311,37782289539703984942719001),(320,14362787926),(381,74357904109416234798817470),(411,1121529912375124149),(420,1121530463808970936),(443,1121528813870317752),(455,1056846),(486,5050929130655156669560387989274796),(493,1085473625619234989),(503,183623744045126),(505,1966209),(511,9224457533572756381866),(526,34760196396652087761887257),(538,1540279456911376406),(560,216193674915266574),(571,9187505488733838868674),(575,9187505488733100589209),(598,12618090910408166268950),(600,1288077325875011598),(605,8892199942722040307857),(617,70375254491198),(641,9076888082933775646886),(647,2616685881118736393831102294466577),(649,10551803352778528759833),(677,138004951490731),(680,8781713157805858963626),(690,77380440041902988519284905),(694,616566986126356214876519014573),(744,134706416484532),(757,1121523315305357481),(827,136905372786883),(831,9445854489604284416153),(832,287236849089221411937397956637),(837,1504258906229694478),(856,9224444023324234498257),(866,8707921672963121193146),(875,1004422028278268104),(882,3547447),(905,3481935),(906,3514703),(914,3514711),(916,9187564043226314096808),(917,8892402629997260972201),(922,1126032413765951674),(954,16712130787),(959,3039591),(1020,77380440032896890051510454),(1035,215419702899913913437641719833),(1146,11437499272096421175334),(1207,1026940026280878283),(1228,3481959),(1238,3547423),(1298,3547439),(1303,3514655),(1332,6442704923),(1342,93),(1343,9224444022772263788717),(1371,16242229475),(1386,8412692695292619317442),(1425,4827795386404672313381509469323434),(1452,15975159621249294188566),(1502,77380144857965714686214317),(1506,74357867130349248629604550),(1510,9445818464107209760944),(1511,8892402627796627103889),(1578,1121528814205984944),(1589,63),(1598,93694961032856553415557145),(1638,75566645439072129009533100),(1682,1179663),(1702,9076856557736384053414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1d544d685130061 0xcfc037850909de 0x1314005804d0096 0x1fe4267805f02f6) (w 0x15400486550006 0xd4c2ca402d84ce 0x192c13386550c1e 0xe4010402f8c9e)) (q (w 0x2adc00d80290466 0x142428e802d00be 0x1914004802b005e 0x35419f806f0c9e) (w 0x99c1f980550096 0x154a010c00b009a 0x7fc4b780390082 0x19c32a85950b26))) (q (q (w 0x19143278009067e 0x154133804b01aa 0x353402f4029809a 0x3494230817102f6) (w 0xe540ff8223077e 0xa42b48567079a 0x8430384250c06 0x1cd4025805501aa)) (q (w 0x2c026800f07e6 0x192c327833f00ce 0x2e00482670c8a 0x19dc1bb8ad50a05) (w 0x5c40bd805f0bae 0x196c48b400f80aa 0x5440254021924e 0xae0ea88d68053)))) (q (q (q (w 0xf6c55b86c50201 0x18142e4842306d2 0x2f3462a8595072a 0x5402c82190ad2) (w 0x19542ec84770aca 0xac00485750016 0x4c2016c4e504ce 0x245a017c92703ea)) (q (w 0xc4017865b0d02 0x6c1b4806f060a 0x1642e4821907b6 0x18142948015072a) (w 0x2c32a85f90a4e 0x13942de802b00aa 0x99c001802d0502 0x195410c8bbc802b))) (q (q (w 0xe3a017c57504ce 0x12c435387130d16 0x249a019c0550072 0x12a01ac937083a) (w 0x99c00182810066 0x9c402c85eb00be 0xb4402c403384ce 0x8a01bc26705ae)) (q (w 0x14c0ff82230052 0xb4140800b06d2 0x17c0bd86550006 0x54017803706ee) (w 0xcc13380550012 0xb40048015005e 0x172c0078028802b 0x87c06d802300b2))))) (q (q (q (q (w 0xf3402681ff0446 0x180c2fd847f005e 0xa0400a8607084a 0x242ba8003005a) (w 0x1394133802b00aa 0x8cc0e88926801f 0x29f40378d250026 0x1b5c01e80310096)) (q (w 0xe2c02a84570bf6 0x6c004800f0722 0x99c00182810b96 0x17c0bd80288027) (w 0x8c02a8377002b 0x2c1b481ff0446 0xc14080530caa 0x164a014c267006e))) (q (q (w 0x4c014402d8d62 0x88c001828100a6 0xdc005827106d2 0x12a009c2670caa) (w 0x2407781b30086 0x1c4c05b402980aa 0x16943c38783144a 0x18bc5918551098a)) (q (w 0x17a019c96f0012 0x6cc2a581250e52 0x186c03782330066 0x1341c7807b0052) (w 0xc2c986130cfe 0x16f401580550aea 0x3c2b3839109ca 0x7fc2e5801b0012)))) (q (q (q (w 0x9c41b482230046 0x176432a80370016 0xe613380590026 0x15401c851d0029) (w 0xda4111802303fe 0x195401b800b04e2 0x169a00ac26700b2 0xe5c20084f10efe)) (q (w 0xe600d8bc5089e 0x5c0258d25007d 0x8cc037401780aa 0x5ec00b803d0072) (w 0x1424301851d00be 0x16f413380550012 0x176400d800f0722 0x1400680b2802f))) (q (q (w 0xcc2a581cb0e52 0x190c30d806f0466 0x1341c7802900f6 0x5c2c986130cfe) (w 0x4c2ec8015019a 0xda40ff82230046 0x1642e582710036 0x2c0018655006e)) (q (w 0x99c01580550aea 0x159c1c884e50b7a 0xda2002c009001e 0x18141f1861714fe) (w 0x864017856d0ba2 0x99c2ba865502d2 0x14a4395400d8722 0x3c2b3800d000a)))))) (q (q (q (q (q (w 0xac00485750016 0x159c016400584ce 0x13a006c63f0aea 0x14c21380690452) (w 0x6cc024816d072a 0x333402c81ff078a 0x1cac2ca859301ba 0xd2402f817b0aea)) (q (w 0xa0431f861500aa 0x17643ba800d0006 0xac00280370c1e 0x3e32a800904ce) (w 0x1c9421a839d071d 0xa0402680db08ae 0x4e02a82670006 0x245c2d0826f0095))) (q (q (w 0x29f401a865b0c5a 0xc413380030502 0x1e84143801b00aa 0xda418280130dc6) (w 0x5ec005862f0b22 0x36c2ac834900be 0x3c271847f009a 0x242ea8775001a)) (q (w 0x1764140802b0c2a 0x195400280370c1e 0x4e13380550006 0x7fc011850f071d) (w 0x1340098599179e 0x3400784e308fe 0x115c2ec87750502 0xc32a86150c1e)))) (q (q (q (w 0x17c01580090aea 0x15400280370692 0x109c36b400d84ce 0x1bc024803d009e) (w 0x1b9414382290466 0x2431784ad0e4e 0xdc1a4805f02f6 0x1642938055000a)) (q (w 0x17f422b82670a52 0x2d62007c42b001a 0x13bc2dc87550452 0x1fe436b84c50842) (w 0x1954317861705f6 0x5ec00580090006 0x1401b834900be 0x149c284826700aa))) (q (q (w 0x82009c00d0bfa 0x10ac009801b001e 0x1240428050801f 0x190c666804b071e) (w 0x15400485750c5e 0x12c04280468027 0x1b8c5178021002b 0x5ec3178233050e)) (q (w 0xf4037838f00aa 0x2c2ce8ab70026 0x34294834900be 0x159c0028267006e) (w 0x417d40138012 0xa0423b80130036 0x2c0048003001e 0x17f427082670056))))) (q (q (q (q (w 0x436b400f801a 0x1ec00f401385f6 0x12ec1c780070046 0xc14084810812) (w 0x8400d845700be 0x149c2fe83910026 0xdc1a4800b001a 0x1741338009000a)) (q (w 0x1401b80550caa 0x36c0264007801e 0x1c23b847f0502 0xac02a8003001e) (w 0x1e00684e104ce 0x9403781190021 0x54403b81ff027e 0x12ec01180310096))) (q (q (w 0x17c0bd800b0c5e 0xcdc00d80550692 0x18442ec828100a6 0x1c0018655000a) (w 0xdc006852900b2 0x74010400f84ce 0x15d40378ccd0b1e 0x1c2008c0550012)) (q (w 0x12401280510446 0x154133862f0022 0x18fc025805900be 0xa04029800f009a) (w 0xcdc2ec87750036 0x14a402c80070c22 0x195401b8349001a 0x14133800b0006)))) (q (q (q (w 0xa0440b804c800f 0x8423b847f0242 0x6c31f82330c22 0xac00187f907fe) (w 0x17c0bd816b000a 0xc141ed806f00aa 0x76c2a883e30062 0x15d462a800b06d2)) (q (w 0x864004856902b6 0x3632a8267000e 0x1c541c7839d07dd 0x13bc00c87530502) (w 0x13143ba8ab70a92 0x15441e983e3001a 0xc1ed836903b6 0x2f340b5802b0016))) (q (q (w 0x56c01785090aea 0x315402f817b0caa 0x2400385690432 0xa02006c26700aa) (w 0x1d5400086e518fa 0x131455b84ef05f6 0x613380030c5e 0x1fe400d802711e9)) (q (w 0x1bc32a80050006 0xb640268001025a 0x142402f817b0bfe 0x15a410c8c55005e) (w 0x1c004800b00aa 0x3e006829d04ce 0x461c7862f0029 0x42009c6430d61))))))) (q (q (w 0x840098453019a 0x13c41cb800f0502 0x1b843718999145e 0x1fe4037801b11ea) (w 0x17fc0268001025a 0x3414e82d90c16 0x56c284805f02f6 0x8642b4802f18aa)) (q (w 0x15d402a8005000e 0x2413380030caa 0x60c283f30016 0xe00080850075) (w 0x6635800109a5 0x23c45348c6b0005 0x53e80011056 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h23 h40 h55 h59 h61 h78 h79 h103 h109 h112 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570496 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3948 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u23 Z1184 23),Z2064,Z3110⟩,⟨⟨(R u23 Z317 23),Z4042,(R u23 Z317 23),(R u23 Z317 23)⟩,(R Z1363 u59 59),(R Z2271 u112 112),Z3328⟩,⟨⟨Z592,(R (R Z4113 u103 103) u126 126),Z592,Z592⟩,Z1497,Z2642,Z3632⟩,⟨Z951,(R u98 (R u65 Z1695 65) 98),(R (R Z2880 u40 40) u55 55),Z3837⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3967 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1227,(R u98 Z2145 98),Z3195⟩,⟨⟨Z402,Z4059,Z402,Z402⟩,Z1398,(R (R (R (R Z2379 u78 78) u109 109) u112 112) u126 126),Z3460⟩,⟨⟨Z628,(R Z4129 u109 109),Z628,Z628⟩,Z1527,Z2680,Z3719⟩,⟨(R u82 Z999 82),Z1765,Z2922,Z3878⟩⟩,⟨⟨⟨Z186,Z3985,Z186,Z186⟩,Z1265,Z2203,(R u127 Z3254 127)⟩,⟨⟨(R u65 Z449 65),Z4075,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1424,(R (R Z2459 u16 16) u40 40),Z3521⟩,⟨⟨Z750,Z4146,Z750,Z750⟩,(R u127 Z1586 127),Z2732,Z3763⟩,⟨Z1048,(R u98 Z1828 98),Z2972,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4007,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1306 18),Z2233,(R u63 Z3270 63)⟩,⟨⟨Z529,Z4095,Z529,Z529⟩,Z1446,(R u98 (R u82 Z2583 82) 98),Z3577⟩,⟨⟨(R u82 Z903 82),Z4165,(R u82 Z903 82),(R u82 Z903 82)⟩,Z1648,Z2767,Z3803⟩,⟨(R u82 Z1113 82),(R u34 Z1911 34),(R u127 Z3057 127),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3952 u78 78) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u23 Z1189 23),Z2076,Z3114⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z4046,(R (R (R Z351 u79 79) u87 87) u103 103),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,Z1368,(R Z2299 u61 61),Z3339⟩,⟨⟨Z610,Z4117,Z610,Z610⟩,Z1502,Z2647,Z3644⟩,⟨(R Z964 u87 87),(R u98 Z1732 98),(R (R Z2884 u40 40) u55 55),Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3971 u79 79) u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R u98 Z2163 98),(R Z3200 u61 61)⟩,⟨⟨(R u1 Z417 1),Z4063,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1403,(R u63 Z2390 63),Z3465⟩,⟨⟨Z633,(R Z4133 u112 112),Z633,Z633⟩,Z1553,Z2691,Z3726⟩,⟨(R u82 Z1009 82),Z1780,(R (R Z2938 u59 59) u61 61),Z3882⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3992,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1274,Z2211,(R u127 Z3258 127)⟩,⟨⟨(R Z483 u2 2),(R Z4079 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1428,Z2511,Z3538⟩,⟨⟨(R (R (R Z827 u78 78) u79 79) u112 112),(R Z4152 u126 126),(R (R (R Z827 u78 78) u79 79) u112 112),(R (R (R Z827 u78 78) u79 79) u112 112)⟩,Z1628,Z2743,Z3774⟩,⟨Z1069,(R u98 Z1838 98),Z2994,Z3914⟩⟩,⟨⟨⟨Z249,Z4012,Z249,Z249⟩,(R u82 Z1323 82),Z2240,(R u63 Z3274 63)⟩,⟨⟨Z536,(R Z4101 u126 126),Z536,Z536⟩,(R Z1470 u61 61),Z2597,Z3589⟩,⟨(R u82 Z910 82),Z1654,Z2783,Z3809⟩,⟨(R u82 Z1121 82),(R u98 Z1943 98),Z3071,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3958 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1197,Z2088,Z3120⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z4050,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,Z1381,Z2333,Z3380⟩,⟨⟨Z616,Z4121,Z616,Z616⟩,Z1507,Z2656,Z3683⟩,⟨(R u18 Z971 18),(R u98 Z1739 98),Z2901,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3975 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1247,(R Z2191 u59 59),(R u63 Z3246 63)⟩,⟨⟨(R u1 Z424 1),(R Z4067 u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1410,(R u63 Z2398 63),Z3491⟩,⟨⟨Z681,(R Z4137 u112 112),Z681,Z681⟩,(R u63 Z1563 63),Z2699,Z3739⟩,⟨Z1021,(R Z1794 u103 103),Z2948,Z3886⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3996,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1285,Z2220,(R u127 Z3262 127)⟩,⟨⟨Z516,(R Z4083 u109 109),Z516,Z516⟩,Z1433,Z2537,Z3543⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4156,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1634,Z2749,Z3789⟩,⟨(R u18 Z1081 18),Z1850,(R Z3016 u126 126),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z283,Z4034,Z283,Z283⟩,(R u82 Z1332 82),Z2245,Z3317⟩,⟨⟨Z547,(R (R Z4105 u103 103) u112 112),Z547,Z547⟩,Z1480,(R (R Z2619 u55 55) u59 59),Z3596⟩,⟨Z917,Z1658,(R Z2804 u126 126),Z3827⟩,⟨(R u23 Z1134 23),(R (R Z1982 u40 40) u55 55),(R Z3092 u59 59),Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3962 u79 79),Z88,Z88⟩,Z1223,(R Z2112 u109 109),(R u127 Z3163 127)⟩,⟨⟨Z397,(R Z4055 u109 109),Z397,Z397⟩,Z1392,Z2345,Z3427⟩,⟨⟨Z621,(R Z4125 u109 109),Z621,Z621⟩,Z1515,Z2670,Z3697⟩,⟨(R u18 Z983 18),Z1752,Z2910,Z3868⟩⟩,⟨⟨⟨Z172,(R Z3979 u79 79),Z172,Z172⟩,Z1256,Z2197,(R u127 Z3250 127)⟩,⟨⟨(R u65 Z441 65),Z4071,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1414,(R (R (R (R Z2430 u79 79) u103 103) u109 109) u112 112),Z3498⟩,⟨⟨Z735,Z4142,Z735,Z735⟩,(R u63 (R u23 Z1571 23) 63),(R (R Z2721 u55 55) u61 61),Z3759⟩,⟨Z1032,(R u34 Z1803 34),Z2961,Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4000 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1293 18),Z2226,(R u63 Z3266 63)⟩,⟨⟨Z521,Z4090,Z521,Z521⟩,Z1439,(R u34 (R u18 Z2557 18) 34),Z3560⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4160,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1644,Z2753,Z3794⟩,⟨(R u82 Z1103 82),Z1867,(R u127 Z3050 127),Z3924⟩⟩,⟨⟨⟨Z309,(R Z4038 u103 103),Z309,Z309⟩,Z1342,Z2258,Z3323⟩,⟨⟨(R Z559 u79 79),(R Z4109 u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1491,Z2630,Z3617⟩,⟨(R u23 Z934 23),(R u34 (R u1 Z1669 1) 34),(R u127 Z2843 127),Z3831⟩,⟨(R (R u23 Z1153 23) u55 55),Z2056,Z3099,(R Z3942 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z3949 u78 78) u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u23 Z1186 23),Z2067,Z3111⟩,⟨⟨Z318,Z4043,Z318,Z318⟩,(R Z1364 u59 59),Z2285,Z3333⟩,⟨⟨Z597,(R Z4114 u109 109),Z597,Z597⟩,Z1499,Z2644,Z3633⟩,⟨Z952,(R u34 (R Z1729 u2 2) 34),(R Z2881 u55 55),Z3839⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3968 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1228,(R u98 Z2151 98),Z3197⟩,⟨⟨Z403,Z4060,Z403,Z403⟩,Z1399,Z2382,Z3462⟩,⟨⟨Z630,(R Z4130 u109 109),Z630,Z630⟩,Z1528,Z2681,Z3721⟩,⟨(R u82 Z1000 82),Z1768,(R (R Z2933 u59 59) u61 61),Z3879⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3986,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1268,Z2205,(R u127 Z3255 127)⟩,⟨⟨(R u65 Z450 65),Z4076,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1425,(R (R Z2460 u16 16) u40 40),Z3524⟩,⟨⟨Z820,Z4148,Z820,Z820⟩,(R u127 Z1592 127),Z2733,Z3764⟩,⟨Z1057,(R u98 Z1829 98),Z2977,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4008,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1316 82),Z2235,(R u63 Z3271 63)⟩,⟨⟨Z530,Z4096,Z530,Z530⟩,Z1447,(R u98 (R u82 Z2586 82) 98),Z3578⟩,⟨⟨(R u82 Z906 82),(R Z4166 u126 126),(R u82 Z906 82),(R u82 Z906 82)⟩,Z1650,Z2768,Z3805⟩,⟨(R u82 Z1115 82),(R u98 Z1932 98),(R u127 Z3061 127),(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3955 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u23 Z1190 23),Z2080,Z3117⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),Z4047,(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,Z1369,(R Z2300 u61 61),Z3341⟩,⟨⟨Z612,Z4118,Z612,Z612⟩,Z1503,Z2652,Z3651⟩,⟨(R Z965 u87 87),(R u98 Z1735 98),(R Z2885 u40 40),Z3849⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3972 u79 79) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1236,Z2170,(R Z3201 u61 61)⟩,⟨⟨(R u1 Z420 1),(R Z4064 u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1404,(R u63 Z2392 63),Z3467⟩,⟨⟨Z634,(R Z4134 u112 112),Z634,Z634⟩,(R u63 Z1557 63),Z2692,Z3733⟩,⟨(R u82 Z1010 82),Z1781,Z2945,Z3883⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3993 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1277,Z2214,(R u127 Z3259 127)⟩,⟨⟨(R (R Z510 u66 66) u78 78),(R Z4080 u103 103),(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,Z1429,Z2512,Z3539⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4153,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R Z1629 u16 16),Z2744,Z3784⟩,⟨(R Z1070 u87 87),(R u98 Z1839 98),Z2995,Z3915⟩⟩,⟨⟨⟨Z261,Z4014,Z261,Z261⟩,(R u82 Z1325 82),Z2241,(R u127 Z3295 127)⟩,⟨⟨Z541,(R Z4102 u126 126),Z541,Z541⟩,(R Z1471 u61 61),Z2598,Z3591⟩,⟨(R u82 Z912 82),Z1655,Z2789,Z3816⟩,⟨Z1126,(R u98 Z1950 98),Z3085,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3959 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1200,Z2089,Z3122⟩,⟨⟨Z388,Z4052,Z388,Z388⟩,Z1388,Z2339,Z3395⟩,⟨⟨Z618,Z4122,Z618,Z618⟩,Z1509,Z2657,Z3684⟩,⟨(R u18 Z972 18),(R u98 Z1740 98),Z2906,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3976 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1248,(R Z2193 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z426 1),Z4068,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1411,(R u63 Z2399 63),Z3493⟩,⟨⟨(R Z694 u16 16),(R Z4138 u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u63 Z1566 63),Z2700,Z3741⟩,⟨Z1023,(R Z1795 u103 103),Z2958,(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z218,(R Z3997 u109 109),Z218,Z218⟩,Z1286,Z2221,(R u127 Z3263 127)⟩,⟨⟨Z517,(R Z4084 u109 109),Z517,Z517⟩,Z1436,Z2538,Z3547⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z4157 u126 126),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1637,Z2750,Z3791⟩,⟨(R u18 Z1082 18),Z1852,(R Z3017 u126 126),Z3920⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4035,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R u82 Z1334 82),Z2252,Z3318⟩,⟨⟨Z548,(R Z4106 u103 103),Z548,Z548⟩,Z1482,(R (R Z2620 u55 55) u59 59),Z3613⟩,⟨(R u23 Z922 23),(R u34 (R u1 Z1663 1) 34),(R Z2805 u126 126),Z3828⟩,⟨(R u23 Z1135 23),(R (R Z1983 u40 40) u55 55),(R Z3093 u59 59),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3964 u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1224,(R Z2115 u109 109),(R u127 Z3165 127)⟩,⟨⟨Z399,(R Z4056 u112 112),Z399,Z399⟩,Z1393,Z2348,Z3445⟩,⟨⟨Z622,(R Z4126 u109 109),Z622,Z622⟩,Z1516,Z2673,Z3704⟩,⟨(R u18 Z985 18),Z1754,Z2911,Z3873⟩⟩,⟨⟨⟨Z173,(R (R Z3980 u79 79) u126 126),Z173,Z173⟩,Z1259,Z2198,(R u127 Z3251 127)⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1415,(R Z2456 u40 40),Z3500⟩,⟨⟨(R Z747 u16 16),Z4143,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u63 Z1572 63),(R (R Z2722 u55 55) u61 61),Z3760⟩,⟨(R u23 Z1037 23),(R u34 Z1813 34),Z2964,Z3905⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4004,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2229,(R u63 Z3267 63)⟩,⟨⟨Z522,Z4092,Z522,Z522⟩,Z1440,(R u34 (R u18 Z2560 18) 34),Z3561⟩,⟨⟨(R u18 Z894 18),(R Z4161 u126 126),(R u18 Z894 18),(R u18 Z894 18)⟩,Z1645,Z2755,Z3799⟩,⟨(R u82 Z1107 82),Z1868,(R u127 Z3051 127),Z3925⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4039,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1344,Z2259,Z3324⟩,⟨⟨(R Z560 u79 79),(R Z4110 u103 103),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1494,Z2633,Z3618⟩,⟨(R u23 Z935 23),(R u98 (R u65 Z1689 65) 98),(R (R Z2855 u87 87) u103 103),Z3832⟩,⟨(R (R u23 Z1154 23) u55 55),(R (R Z2058 u103 103) u112 112),Z3100,(R Z3944 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3950 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u23 Z1187 23),Z2070,Z3112⟩,⟨⟨(R u23 Z320 23),Z4044,(R u23 Z320 23),(R u23 Z320 23)⟩,(R Z1366 u59 59),Z2294,Z3335⟩,⟨⟨Z598,(R Z4115 u112 112),Z598,Z598⟩,Z1500,Z2645,Z3639⟩,⟨Z953,(R u98 Z1730 98),(R (R Z2882 u40 40) u55 55),Z3840⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3969 u79 79) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1230 u87 87),(R u98 Z2157 98),(R Z3198 u61 61)⟩,⟨⟨Z404,Z4061,Z404,Z404⟩,Z1400,(R u63 Z2385 63),Z3463⟩,⟨⟨Z631,(R Z4131 u109 109),Z631,Z631⟩,(R (R Z1551 u78 78) u126 126),Z2682,Z3722⟩,⟨(R u82 Z1007 82),Z1769,(R (R Z2934 u59 59) u61 61),Z3880⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3987,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1271,Z2207,(R u127 Z3256 127)⟩,⟨⟨(R u65 Z452 65),Z4077,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1426,Z2488,Z3525⟩,⟨⟨(R (R (R Z825 u78 78) u79 79) u112 112),Z4150,(R (R (R Z825 u78 78) u79 79) u112 112),(R (R (R Z825 u78 78) u79 79) u112 112)⟩,Z1606,Z2736,Z3765⟩,⟨Z1058,(R u98 Z1836 98),Z2978,Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4009,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1319 82),Z2236,(R u63 Z3272 63)⟩,⟨⟨Z531,Z4098,Z531,Z531⟩,Z1464,(R u98 (R u82 Z2587 82) 98),Z3579⟩,⟨⟨(R u82 Z907 82),(R Z4167 u126 126),(R u82 Z907 82),(R u82 Z907 82)⟩,Z1651,Z2776,Z3806⟩,⟨(R u82 Z1119 82),(R u98 Z1937 98),(R u127 Z3062 127),(R Z3931 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3956 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u23 Z1191 23),Z2083,Z3118⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,Z1370,(R Z2302 u61 61),Z3357⟩,⟨⟨Z614,Z4119,Z614,Z614⟩,Z1504,Z2653,Z3680⟩,⟨(R Z966 u87 87),(R u98 Z1736 98),Z2897,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3973 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1239,Z2174,(R Z3202 u61 61)⟩,⟨⟨(R u1 Z421 1),Z4065,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1406,(R u63 Z2394 63),Z3488⟩,⟨⟨Z643,(R Z4135 u112 112),Z643,Z643⟩,(R u63 Z1560 63),Z2696,Z3735⟩,⟨(R u82 Z1011 82),Z1782,Z2946,Z3884⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z3994 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1280,Z2217,(R u127 Z3260 127)⟩,⟨⟨Z512,Z4081,Z512,Z512⟩,Z1430,Z2513,Z3540⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4154,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R Z1630 u16 16),Z2747,Z3786⟩,⟨(R Z1072 u87 87),(R u98 Z1840 98),Z3001,(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4015 u126 126),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1329 82),Z2242,(R u127 Z3297 127)⟩,⟨⟨Z542,(R Z4103 u103 103),Z542,Z542⟩,(R Z1473 u61 61),(R (R Z2615 u55 55) u59 59),Z3593⟩,⟨(R u82 Z914 82),Z1656,Z2795,Z3823⟩,⟨(R u23 Z1130 23),Z1955,Z3086,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3960 u78 78) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1208,Z2093,Z3123⟩,⟨⟨Z394,(R Z4053 u103 103),Z394,Z394⟩,Z1389,Z2341,Z3412⟩,⟨⟨Z619,(R Z4123 u126 126),Z619,Z619⟩,Z1510,Z2664,Z3686⟩,⟨(R u18 Z973 18),(R u98 (R Z1745 u66 66) 98),Z2907,Z3864⟩⟩,⟨⟨⟨Z139,(R Z3977 u79 79),Z139,Z139⟩,Z1251,(R Z2195 u59 59),(R u127 Z3248 127)⟩,⟨⟨(R u65 Z437 65),(R Z4069 u109 109),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1412,(R u63 Z2401 63),Z3495⟩,⟨⟨(R Z695 u16 16),(R Z4139 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,(R u63 (R u23 Z1568 23) 63),Z2707,Z3756⟩,⟨(R u23 Z1025 23),(R u34 Z1801 34),Z2959,Z3899⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3998 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1288,Z2222,Z3264⟩,⟨⟨Z518,(R Z4085 u112 112),Z518,Z518⟩,Z1437,Z2539,Z3553⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4158,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1640,Z2751,Z3792⟩,⟨(R u18 Z1087 18),Z1854,(R u127 Z3045 127),Z3921⟩⟩,⟨⟨⟨Z300,Z4036,Z300,Z300⟩,Z1337,Z2253,Z3319⟩,⟨⟨Z554,(R Z4107 u103 103),Z554,Z554⟩,Z1484,Z2623,Z3614⟩,⟨(R u23 Z924 23),(R u34 (R u1 Z1666 1) 34),(R u127 Z2834 127),Z3829⟩,⟨(R u23 Z1140 23),(R Z1984 u55 55),(R Z3094 u59 59),(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3965 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1225,(R u34 Z2125 34),Z3188⟩,⟨⟨Z400,Z4057,Z400,Z400⟩,Z1394,Z2349,Z3452⟩,⟨⟨Z624,(R Z4127 u109 109),Z624,Z624⟩,Z1519,Z2678,Z3716⟩,⟨(R u82 Z997 82),Z1763,Z2912,Z3874⟩⟩,⟨⟨⟨Z177,Z3983,Z177,Z177⟩,Z1260,Z2200,(R u127 Z3252 127)⟩,⟨⟨(R u65 Z446 65),Z4073,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1421,(R (R Z2457 u16 16) u40 40),Z3506⟩,⟨⟨(R Z748 u16 16),Z4144,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u63 (R u23 Z1573 23) 63),(R (R Z2724 u55 55) u61 61),Z3761⟩,⟨(R u23 Z1038 23),(R u98 Z1826 98),Z2965,(R Z3906 u103 103)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4005,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1299 18),Z2230,(R u63 Z3268 63)⟩,⟨⟨Z524,Z4093,Z524,Z524⟩,Z1441,(R u34 (R u18 Z2561 18) 34),Z3574⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4163,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1646,Z2761,Z3800⟩,⟨(R u82 Z1108 82),Z1888,(R u127 Z3055 127),Z3927⟩⟩,⟨⟨⟨(R u23 Z314 23),(R Z4040 u109 109),(R u23 Z314 23),(R u23 Z314 23)⟩,Z1349,Z2265,Z3325⟩,⟨⟨Z565,(R Z4111 u103 103),Z565,Z565⟩,Z1495,Z2636,Z3619⟩,⟨(R u23 Z936 23),(R u98 (R u65 Z1692 65) 98),Z2859,Z3833⟩,⟨(R (R u23 Z1155 23) u55 55),(R (R Z2059 u103 103) u112 112),Z3105,(R Z3945 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3951 u78 78) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u23 Z1188 23),Z2074,Z3113⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),Z4045,(R (R (R Z350 u79 79) u87 87) u103 103),(R (R (R Z350 u79 79) u87 87) u103 103)⟩,(R Z1367 u59 59),(R Z2297 u61 61),Z3337⟩,⟨⟨Z608,Z4116,Z608,Z608⟩,Z1501,Z2646,Z3641⟩,⟨Z963,(R u98 Z1731 98),(R (R Z2883 u40 40) u55 55),Z3841⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3970 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1231 u87 87),(R u98 Z2158 98),(R Z3199 u61 61)⟩,⟨⟨Z405,Z4062,Z405,Z405⟩,Z1401,(R u63 Z2388 63),Z3464⟩,⟨⟨Z632,(R (R Z4132 u109 109) u126 126),Z632,Z632⟩,(R (R Z1552 u78 78) u126 126),Z2690,Z3724⟩,⟨(R u82 Z1008 82),Z1770,(R (R Z2935 u59 59) u61 61),Z3881⟩⟩,⟨⟨⟨Z194,Z3988,Z194,Z194⟩,Z1273,Z2209,(R u127 Z3257 127)⟩,⟨⟨Z471,(R Z4078 u126 126),Z471,Z471⟩,Z1427,Z2499,Z3536⟩,⟨⟨(R (R (R Z826 u78 78) u79 79) u112 112),(R Z4151 u126 126),(R (R (R Z826 u78 78) u79 79) u112 112),(R (R (R Z826 u78 78) u79 79) u112 112)⟩,Z1617,Z2739,Z3773⟩,⟨Z1059,(R u98 Z1837 98),Z2989,Z3913⟩⟩,⟨⟨⟨Z244,Z4010,Z244,Z244⟩,(R u82 Z1322 82),Z2239,(R u63 Z3273 63)⟩,⟨⟨Z533,Z4100,Z533,Z533⟩,(R Z1469 u61 61),Z2594,Z3582⟩,⟨(R u82 Z909 82),Z1653,Z2782,Z3808⟩,⟨(R u82 Z1120 82),(R u98 Z1938 98),(R u127 Z3063 127),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3957 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u23 Z1192 23),Z2086,Z3119⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4049 u126 126),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,Z1372,Z2332,Z3366⟩,⟨⟨Z615,Z4120,Z615,Z615⟩,Z1506,Z2655,Z3682⟩,⟨Z970,(R u98 Z1737 98),Z2898,Z3858⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3974 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1242,Z2179,(R u63 Z3236 63)⟩,⟨⟨(R u1 Z423 1),Z4066,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1407,(R u63 Z2396 63),Z3489⟩,⟨⟨(R (R (R Z666 u78 78) u79 79) u109 109),(R Z4136 u112 112),(R (R (R Z666 u78 78) u79 79) u109 109),(R (R (R Z666 u78 78) u79 79) u109 109)⟩,(R u63 (R u23 Z1562 23) 63),Z2697,Z3738⟩,⟨(R u82 Z1012 82),Z1792,Z2947,Z3885⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3995,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1282,Z2219,(R u127 Z3261 127)⟩,⟨⟨Z515,Z4082,Z515,Z515⟩,Z1432,Z2525,Z3542⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4155,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R Z1631 u16 16),Z2748,Z3787⟩,⟨Z1076,(R u98 Z1841 98),Z3007,(R Z3918 u78 78)⟩⟩,⟨⟨⟨Z276,(R Z4016 u126 126),Z276,Z276⟩,(R u82 Z1331 82),Z2243,(R u127 Z3299 127)⟩,⟨⟨Z546,(R (R Z4104 u103 103) u109 109),Z546,Z546⟩,Z1478,(R (R Z2616 u55 55) u59 59),Z3595⟩,⟨(R u82 (R Z916 u66 66) 82),Z1657,(R Z2801 u126 126),Z3826⟩,⟨(R u23 Z1132 23),(R (R Z1979 u40 40) u55 55),Z3087,Z3936⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3961 u79 79),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1222,Z2106,(R u127 Z3161 127)⟩,⟨⟨Z396,Z4054,Z396,Z396⟩,Z1390,Z2343,Z3424⟩,⟨⟨Z620,(R (R Z4124 u109 109) u112 112),Z620,Z620⟩,Z1513,Z2665,Z3688⟩,⟨(R u18 Z981 18),Z1746,Z2909,Z3866⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3978 u79 79),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1254,(R Z2196 u59 59),(R u127 Z3249 127)⟩,⟨⟨(R u65 Z440 65),(R Z4070 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1413,(R u63 Z2402 63),Z3496⟩,⟨⟨(R Z697 u16 16),(R (R Z4140 u112 112) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u63 Z1569 63),Z2719,Z3758⟩,⟨(R u23 Z1027 23),(R u34 Z1802 34),Z2960,Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3999 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1290 18),Z2223,(R u63 Z3265 63)⟩,⟨⟨Z519,(R Z4086 u112 112),Z519,Z519⟩,Z1438,(R u34 (R u18 Z2551 18) 34),Z3559⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4159,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1643,Z2752,Z3793⟩,⟨(R u18 Z1089 18),Z1866,(R u127 Z3049 127),Z3923⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4037,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1341,Z2257,Z3321⟩,⟨⟨Z558,(R Z4108 u103 103),Z558,Z558⟩,Z1490,Z2624,Z3615⟩,⟨Z926,(R u34 (R u1 Z1668 1) 34),(R u127 Z2837 127),Z3830⟩,⟨(R (R u23 Z1151 23) u55 55),Z2053,(R Z3096 u59 59),(R (R Z3940 u78 78) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3966 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1226,(R u34 Z2131 34),Z3194⟩,⟨⟨Z401,Z4058,Z401,Z401⟩,Z1395,(R (R (R (R Z2378 u78 78) u109 109) u112 112) u126 126),Z3458⟩,⟨⟨Z625,(R Z4128 u109 109),Z625,Z625⟩,Z1520,Z2679,Z3718⟩,⟨(R u82 Z998 82),Z1764,Z2921,Z3875⟩⟩,⟨⟨⟨Z185,Z3984,Z185,Z185⟩,Z1262,Z2201,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1423,(R Z2458 u16 16),Z3517⟩,⟨⟨(R Z749 u16 16),Z4145,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u127 Z1583 127),(R (R Z2726 u55 55) u61 61),Z3762⟩,⟨(R u23 Z1039 23),(R u98 Z1827 98),Z2966,Z3907⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4006,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1303 18),Z2231,(R u63 Z3269 63)⟩,⟨⟨Z525,Z4094,Z525,Z525⟩,Z1444,(R u98 (R u82 Z2577 82) 98),Z3575⟩,⟨⟨(R u82 Z902 82),(R Z4164 u126 126),(R u82 Z902 82),(R u82 Z902 82)⟩,Z1647,Z2762,Z3801⟩,⟨(R u82 Z1109 82),(R (R Z1900 u103 103) u109 109),(R u127 Z3056 127),(R Z3928 u103 103)⟩⟩,⟨⟨⟨Z315,(R Z4041 u112 112),Z315,Z315⟩,Z1362,Z2269,Z3327⟩,⟨⟨Z575,(R Z4112 u103 103),Z575,Z575⟩,Z1496,Z2641,Z3620⟩,⟨Z941,(R u98 (R u65 Z1694 65) 98),Z2872,Z3835⟩,⟨Z1182,(R (R Z2062 u103 103) u112 112),Z3106,(R Z3946 u78 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
