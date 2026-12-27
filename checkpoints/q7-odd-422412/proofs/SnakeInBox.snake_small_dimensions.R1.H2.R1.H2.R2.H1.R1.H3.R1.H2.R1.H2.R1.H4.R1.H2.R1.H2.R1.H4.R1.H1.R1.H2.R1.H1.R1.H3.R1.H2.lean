import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1872411 : Store4 := (node (node (node (node (node (lf 1138823) (lf 62128917192783) (lf 9664315408) (lf 1138823)) (node (lf 121508719730843) (lf 9224371956382669815962) (lf 16912449614) (lf 121508719730843)) (node (lf 97318524510351) (lf 1958123) (lf 97318524510351) (lf 97318524510351)) (node (lf 103916399648923) (lf 2056431) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 11476787339) (lf 16443416787) (lf 15704809578) (lf 11476787339)) (node (lf 1859747) (lf 14967062742) (lf 1859747) (lf 1859747)) (node (lf 106114751766673) (lf 1126034063570518194) (lf 106114751766673) (lf 106114751766673)) (node (lf 139100906021045) (lf 3211569) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12013707411) (lf 122609976533143) (lf 1573046) (lf 12013707411)) (node (lf 11745419399) (lf 130857454813350) (lf 11745419399) (lf 11745419399)) (node (lf 7852236853) (lf 16443580633) (lf 7852236853) (lf 7852236853)) (node (lf 1153027619828400288) (lf 3539291) (lf 1153027619828400288) (lf 1153027619828400288))) (node (node (lf 963853893275631750) (lf 1558296054712647754) (lf 1876154) (lf 963853893275631750)) (node (lf 129205167055019) (lf 131407411765419) (lf 129205167055019) (lf 129205167055019)) (node (lf 100617260679318) (lf 16846119099) (lf 100617260679318) (lf 100617260679318)) (node (lf 1663051) (lf 3539313) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1335435) (lf 14027423888) (lf 12886147096) (lf 1335435)) (node (lf 221207) (lf 68725718605853) (lf 221207) (lf 221207)) (node (lf 1071953480082866318) (lf 1657386792527921200) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1126003273486450842) (lf 2105597) (lf 1126003273486450842) (lf 1126003273486450842))) (node (node (lf 13624500363) (lf 16443416725) (lf 1523886) (lf 13624500363)) (node (lf 1482915) (lf 193520556769360) (lf 1482915) (lf 1482915)) (node (lf 102816619602099) (lf 68727329415221) (lf 102816619602099) (lf 102816619602099)) (node (lf 139101174472885) (lf 3293509) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 14161240211) (lf 999917328870719638) (lf 14631223386) (lf 14161240211)) (node (lf 11879653543) (lf 1908841) (lf 11879653543) (lf 11879653543)) (node (lf 16443154611) (lf 140753864818904) (lf 16443154611) (lf 16443154611)) (node (lf 1745101) (lf 3473761) (lf 1745101) (lf 1745101))) (node (node (lf 7969714099905612644488) (lf 122610379350227) (lf 1572942) (lf 7969714099905612644488)) (node (lf 8633859947400709554314) (lf 9224444023324234498218) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 106115288719513) (lf 1711436585663037500) (lf 106115288719513) (lf 106115288719513)) (node (lf 128656552321162) (lf 3449251) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 11208351879) (lf 133605092925651) (lf 12886179868) (lf 11208351879)) (node (lf 106113677893785) (lf 121510733389981) (lf 106113677893785) (lf 106113677893785)) (node (lf 62125695672337) (lf 1666395641519816754) (lf 62125695672337) (lf 62125695672337)) (node (lf 68723570810909) (lf 3482023) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 96216999387275) (lf 1540278906820018198) (lf 14631157850) (lf 96216999387275)) (node (lf 1876149) (lf 860261) (lf 1876149) (lf 1876149)) (node (lf 102816619585683) (lf 139104664576213) (lf 102816619585683) (lf 102816619585683)) (node (lf 9298023808193998979228) (lf 3457359) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 1237015) (lf 53332287234073) (lf 15704965226) (lf 1237015)) (node (lf 15637815465) (lf 15638012073) (lf 15637815465) (lf 15637815465)) (node (lf 9002857885867424759956) (lf 16980599027) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430052551) (lf 3342697) (lf 14430052551) (lf 14430052551))) (node (node (lf 102814874558611) (lf 121510733373595) (lf 1876160) (lf 102814874558611)) (node (lf 11879686315) (lf 1941613) (lf 11879686315) (lf 11879686315)) (node (lf 12416639129) (lf 139104664395965) (lf 12416639129) (lf 12416639129)) (node (lf 15906611405) (lf 3416479) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 13356032135) (lf 981902380739747986) (lf 1523875) (lf 13356032135)) (node (lf 105563922071696) (lf 995415378645057692) (lf 105563922071696) (lf 105563922071696)) (node (lf 97318524526737) (lf 134706483716275) (lf 97318524526737) (lf 97318524526737)) (node (lf 106115557187757) (lf 3522847) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 95667176464518) (lf 122610110881943) (lf 1425520) (lf 95667176464518)) (node (lf 100616656707719) (lf 2007269) (lf 100616656707719) (lf 100616656707719)) (node (lf 6863008549520194945170) (lf 9298262528114529304756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 141300197630113) (lf 3473751) (lf 141300197630113) (lf 141300197630113))) (node (node (lf 118209782161559) (lf 14564368537) (lf 1573050) (lf 118209782161559)) (node (lf 96218878664843) (lf 1630361895557480490) (lf 96218878664843) (lf 96218878664843)) (node (lf 100617327796375) (lf 16846315755) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564270279) (lf 3408241) (lf 14564270279) (lf 14564270279))) (node (node (lf 981870491076804746) (lf 9224371956933029675210) (lf 16913006716) (lf 981870491076804746)) (node (lf 12685025453) (lf 139104127639725) (lf 12685025453) (lf 12685025453)) (node (lf 12953526441) (lf 9445872513900345000124) (lf 12953526441) (lf 12953526441)) (node (lf 1504246261309063238) (lf 11678122000) (lf 1504246261309063238) (lf 1504246261309063238))))) (node (node (node (node (lf 1204359) (lf 53331750412305) (lf 9664593936) (lf 1204359)) (node (lf 121508719763613) (lf 1810525) (lf 15704342624) (lf 121508719763613)) (node (lf 131403519221927) (lf 16040943791) (lf 131403519221927) (lf 131403519221927)) (node (lf 102816351084699) (lf 2056415) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13624270987) (lf 14832836821) (lf 1335408) (lf 13624270987)) (node (lf 10773348927599370633250) (lf 1585320401323098192) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 106114751733905) (lf 1126034063570387122) (lf 106114751733905) (lf 106114751733905)) (node (lf 103916399599773) (lf 3244349) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 10403111059) (lf 999917878962176198) (lf 1491011) (lf 10403111059)) (node (lf 12282290311) (lf 127558517047462) (lf 12282290311) (lf 12282290311)) (node (lf 12416622771) (lf 16443580601) (lf 12416622771) (lf 12416622771)) (node (lf 11953940565911115726914) (lf 3318163) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 88520954929301) (lf 1558296054712647706) (lf 15704997994) (lf 88520954929301)) (node (lf 129204361715851) (lf 138004481728715) (lf 129204361715851) (lf 129204361715851)) (node (lf 106115288719541) (lf 68727329366109) (lf 106115288719541) (lf 106115288719541)) (node (lf 58829979639883) (lf 3359091) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 1335443) (lf 14027391120) (lf 11678220316) (lf 1335443)) (node (lf 221199) (lf 68725987057741) (lf 221199) (lf 221199)) (node (lf 1071953480082833550) (lf 1657386792527724592) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1126003273486385306) (lf 17249050817) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 7453250302387237781643) (lf 1540279456911474758) (lf 1573038) (lf 7453250302387237781643)) (node (lf 1417385) (lf 1859683) (lf 1417385) (lf 1417385)) (node (lf 100617462112403) (lf 16980549875) (lf 100617462112403) (lf 100617462112403)) (node (lf 106115557073053) (lf 3359055) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 14161436819) (lf 1777753) (lf 1491040) (lf 14161436819)) (node (lf 12416524455) (lf 1621353596925313064) (lf 12416524455) (lf 12416524455)) (node (lf 12685090997) (lf 140753864818872) (lf 12685090997) (lf 12685090997)) (node (lf 1876173) (lf 3490145) (lf 1876173) (lf 1876173))) (node (node (lf 7969822190145161560200) (lf 122610379350171) (lf 14362869846) (lf 7969822190145161560200)) (node (lf 8633913990596238000266) (lf 9224444023324234301610) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12953526455) (lf 1711436585662906428) (lf 12953526455) (lf 12953526455)) (node (lf 14832738507) (lf 3219847) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 13355835527) (lf 133605361361107) (lf 1425571) (lf 13355835527)) (node (lf 106113677893777) (lf 139103053717661) (lf 106113677893777) (lf 106113677893777)) (node (lf 62125695639569) (lf 1666395641519685682) (lf 62125695639569) (lf 62125695639569)) (node (lf 68723570745373) (lf 3547567) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 96216999387271) (lf 122610110882003) (lf 1425504) (lf 96216999387271)) (node (lf 1026919682631073954) (lf 1876195) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 133603213631667) (lf 139104664576181) (lf 133603213631667) (lf 133603213631667)) (node (lf 106115557171377) (lf 3359063) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 5838675991) (lf 14564384981) (lf 1491056) (lf 5838675991)) (node (lf 15637881001) (lf 1630362445917470794) (lf 15637881001) (lf 15637881001)) (node (lf 101717107957927) (lf 16980599019) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430036103) (lf 3359083) (lf 14430036103) (lf 14430036103))) (node (node (lf 102814874558603) (lf 122610245066955) (lf 15705047146) (lf 102814874558603)) (node (lf 12684992683) (lf 68727060930667) (lf 12684992683) (lf 12684992683)) (node (lf 12953526453) (lf 139104127525053) (lf 12953526453) (lf 12953526453)) (node (lf 14832738445) (lf 3473789) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 900812294115631238) (lf 1089988771796639890) (lf 1573027) (lf 900812294115631238)) (node (lf 1368227) (lf 1135028616763703452) (lf 1368227) (lf 1368227)) (node (lf 106114751783081) (lf 134706483585203) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115557187741) (lf 3195173) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1187857) (lf 119311441649815) (lf 16241770610) (lf 1187857)) (node (lf 12282306727) (lf 15638225095) (lf 12282306727) (lf 12282306727)) (node (lf 8929043885775664726162) (lf 17248985321) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1153027620096901296) (lf 3359067) (lf 1153027620096901296) (lf 1153027620096901296))) (node (node (lf 118209782145171) (lf 14564270233) (lf 1523790) (lf 118209782145171)) (node (lf 102815948431499) (lf 131407546245323) (lf 102815948431499) (lf 102815948431499)) (node (lf 101167352135846) (lf 16846315739) (lf 101167352135846) (lf 101167352135846)) (node (lf 15638012103) (lf 3457393) (lf 15638012103) (lf 15638012103))) (node (node (lf 1286173) (lf 9224371956933029675162) (lf 1876046) (lf 1286173)) (node (lf 15906250925) (lf 130307900154029) (lf 15906250925) (lf 15906250925)) (node (lf 12953526425) (lf 9445872513899808129212) (lf 12953526425) (lf 12953526425)) (node (lf 1504246261309063182) (lf 12214992912) (lf 1504246261309063182) (lf 1504246261309063182))))) (node (node (node (node (lf 1335431) (lf 62127843434513) (lf 11678187544) (lf 1335431)) (node (lf 121508719730837) (lf 68725987057755) (lf 15704391786) (lf 121508719730837)) (node (lf 792729753094504590) (lf 1958063) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 846779546229620890) (lf 1958111) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 11476885643) (lf 16443449557) (lf 16912769148) (lf 11476885643)) (node (lf 1384611) (lf 193520556802136) (lf 1384611) (lf 1384611)) (node (lf 797232803100295312) (lf 1126033512673722546) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 139100906021037) (lf 3309885) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 12013723795) (lf 999917878962176150) (lf 1491022) (lf 12013723795)) (node (lf 6715398561535624495238) (lf 130857454583974) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12685058227) (lf 17248886969) (lf 12685058227) (lf 12685058227)) (node (lf 1679561) (lf 3375457) (lf 1679561) (lf 1679561))) (node (node (lf 119307817394327) (lf 1558296054712582170) (lf 1523824) (lf 119307817394327)) (node (lf 129205167022219) (lf 138004481728683) (lf 129205167022219) (lf 129205167022219)) (node (lf 12416639157) (lf 68726792364093) (lf 12416639157) (lf 12416639157)) (node (lf 129207314768011) (lf 3424627) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 89070240874630) (lf 1728595) (lf 12215091228) (lf 89070240874630)) (node (lf 188431) (lf 68725987057693) (lf 188431) (lf 188431)) (node (lf 1071952929991475342) (lf 1657386792259289136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1126002723126591642) (lf 2105537) (lf 1126002723126591642) (lf 1126002723126591642))) (node (node (lf 1171471) (lf 1540279456911474710) (lf 1425486) (lf 1171471)) (node (lf 1482921) (lf 16309379299) (lf 1482921) (lf 1482921)) (node (lf 133602945179827) (lf 16443662549) (lf 133602945179827) (lf 133602945179827)) (node (lf 139101174472877) (lf 3408207) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 7748434236364146507923) (lf 53332287348761) (lf 1491045) (lf 7748434236364146507923)) (node (lf 15637749927) (lf 1908937) (lf 15637749927) (lf 15637749927)) (node (lf 16443187381) (lf 140753864687800) (lf 16443187381) (lf 16443187381)) (node (lf 125358554317000) (lf 3514795) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 1269787) (lf 121510733439179) (lf 14631305306) (lf 1269787)) (node (lf 4094042157) (lf 9224435015574619766954) (lf 4094042157) (lf 4094042157)) (node (lf 101717107875993) (lf 1711436585126035516) (lf 101717107875993) (lf 101717107875993)) (node (lf 15906480331) (lf 3375485) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 11208417415) (lf 133605361377491) (lf 1490979) (lf 11208417415)) (node (lf 106113677861009) (lf 139103053652125) (lf 106113677861009) (lf 106113677861009)) (node (lf 1369121227708629008) (lf 138005152948403) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1423171020843745308) (lf 3522833) (lf 1423171020843745308) (lf 1423171020843745308))) (node (node (lf 783705509597364358) (lf 119311441748167) (lf 1876142) (lf 783705509597364358)) (node (lf 100617059377319) (lf 1908965) (lf 100617059377319) (lf 100617059377319)) (node (lf 133602945163411) (lf 16980549845) (lf 133602945163411) (lf 133602945163411)) (node (lf 106115557105825) (lf 3408215) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 100615582834835) (lf 14564384969) (lf 16241836146) (lf 100615582834835)) (node (lf 1400875) (lf 1630362445917470762) (lf 1400875) (lf 1400875)) (node (lf 101717107957911) (lf 16980599003) (lf 101717107957911) (lf 101717107957911)) (node (lf 117661167575174) (lf 3457387) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 120409073885339) (lf 122610245066907) (lf 1572976) (lf 120409073885339)) (node (lf 11611234445) (lf 68727060930605) (lf 11611234445) (lf 11611234445)) (node (lf 12416622745) (lf 9445872513900345131228) (lf 12416622745) (lf 12416622745)) (node (lf 15906480269) (lf 3506557) (lf 15906480269) (lf 15906480269)))) (node (node (node (lf 9597722763) (lf 14564368595) (lf 1335374) (lf 9597722763)) (node (lf 1400995) (lf 1135028616763637916) (lf 1400995) (lf 1400995)) (node (lf 97318524493969) (lf 133605898215603) (lf 97318524493969) (lf 97318524493969)) (node (lf 139101174472891) (lf 3227941) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 10035389090457605750796) (lf 122609976631495) (lf 16912859260) (lf 10035389090457605750796)) (node (lf 100617059360903) (lf 15637995687) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929061900174174208146) (lf 17248985305) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1153027620096901280) (lf 3391835) (lf 1153027620096901280) (lf 1153027620096901280))) (node (node (lf 118209782145159) (lf 977398781112287384) (lf 14631256154) (lf 118209782145159)) (node (lf 129205167038635) (lf 131407546245291) (lf 129205167038635) (lf 129205167038635)) (node (lf 101167352135830) (lf 16846315707) (lf 101167352135830) (lf 101167352135830)) (node (lf 14564335817) (lf 3482023) (lf 14564335817) (lf 14564335817))) (node (node (lf 121506840682651) (lf 9224371956933029609626) (lf 15704342606) (lf 121506840682651)) (node (lf 15906349229) (lf 1067481769849749676) (lf 15906349229) (lf 15906349229)) (node (lf 7084382990303170461848) (lf 2105583) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1504246261309030414) (lf 12483428368) (lf 1504246261309030414) (lf 1504246261309030414))))) (node (node (node (node (lf 1204363) (lf 62128917192721) (lf 12215058456) (lf 1204363)) (node (lf 8117414155484147122316) (lf 53332555816989) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1071953480082866342) (lf 1657386792527921232) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1126003273486450858) (lf 140754267521246) (lf 1126003273486450858) (lf 1126003273486450858))) (node (node (lf 13624369291) (lf 16443482325) (lf 1491118) (lf 13624369291)) (node (lf 1417379) (lf 193520556802128) (lf 1417379) (lf 1417379)) (node (lf 1466419) (lf 2007157) (lf 1466419) (lf 1466419)) (node (lf 139100906021021) (lf 3547567) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12013756563) (lf 972895731106496662) (lf 14362787926) (lf 12013756563)) (node (lf 7046832169) (lf 130857051930790) (lf 7046832169) (lf 7046832169)) (node (lf 12148170901) (lf 15638143161) (lf 12148170901) (lf 12148170901)) (node (lf 1876169) (lf 3408225) (lf 1876169) (lf 1876169))) (node (node (lf 119307817394325) (lf 1558295504352788506) (lf 16912957564) (lf 119307817394325)) (node (lf 6862972516324592599178) (lf 9224444023324234498250) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 106115288719529) (lf 1711436585663037532) (lf 106115288719529) (lf 106115288719529)) (node (lf 119860459298954) (lf 3252619) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 10134610055) (lf 63228026216531) (lf 12483526684) (lf 10134610055)) (node (lf 157231907782670) (lf 121510733455517) (lf 157231907782670) (lf 157231907782670)) (node (lf 1450033) (lf 1990771) (lf 1450033) (lf 1450033)) (node (lf 1548349) (lf 3350935) (lf 1548349) (lf 1548349))) (node (node (lf 5301739535) (lf 1540279456911376406) (lf 14362722390) (lf 5301739535)) (node (lf 1482925) (lf 1089999767986790562) (lf 1482925) (lf 1482925)) (node (lf 133603213615283) (lf 16443662517) (lf 133603213615283) (lf 133603213615283)) (node (lf 139100905906333) (lf 3440975) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 954862087519248530) (lf 53332287332377) (lf 1876150) (lf 954862087519248530)) (node (lf 12416589993) (lf 1908905) (lf 12416589993) (lf 12416589993)) (node (lf 16443220149) (lf 140753059381432) (lf 16443220149) (lf 16443220149)) (node (lf 1630279) (lf 3539297) (lf 1630279) (lf 1630279))) (node (node (lf 6107144219) (lf 121510733439131) (lf 1572960) (lf 6107144219)) (node (lf 4094009357) (lf 9224444022773874507946) (lf 4094009357) (lf 4094009357)) (node (lf 12416639145) (lf 139104664527069) (lf 12416639145) (lf 12416639145)) (node (lf 14832771277) (lf 3391869) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 13355901063) (lf 133605092909203) (lf 1491107) (lf 13355901063)) (node (lf 88521156264080) (lf 1135028616763703500) (lf 88521156264080) (lf 88521156264080)) (node (lf 106114751783085) (lf 134706483716307) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115557187765) (lf 3473695) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 95667176464522) (lf 122610110881991) (lf 15704899690) (lf 95667176464522)) (node (lf 11745435815) (lf 1941733) (lf 11745435815) (lf 11745435815)) (node (lf 133603213598867) (lf 16980549813) (lf 133603213598867) (lf 133603213598867)) (node (lf 106115288670369) (lf 3424599) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 100615582834823) (lf 14564384921) (lf 16912924796) (lf 100615582834823)) (node (lf 102816082665643) (lf 1630362445917274154) (lf 102816082665643) (lf 102816082665643)) (node (lf 101717107859607) (lf 16980598971) (lf 101717107859607) (lf 101717107859607)) (node (lf 1646665) (lf 3375473) (lf 1646665) (lf 1646665))) (node (node (lf 120409073868939) (lf 122610245001371) (lf 16241918066) (lf 120409073868939)) (node (lf 15906218155) (lf 139104127639757) (lf 15906218155) (lf 15906218155)) (node (lf 106115288604825) (lf 9445872513900345131196) (lf 106115288604825) (lf 106115288604825)) (node (lf 8707854109071898132620) (lf 3383707) (lf 8707854109071898132620) (lf 8707854109071898132620)))) (node (node (node (lf 10403045515) (lf 14832804051) (lf 14631067738) (lf 10403045515)) (node (lf 1466531) (lf 14967070935) (lf 1466531) (lf 1466531)) (node (lf 106114751783057) (lf 1126034063570518226) (lf 106114751783057) (lf 106114751783057)) (node (lf 103916399665309) (lf 3326245) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 7674638256168252850316) (lf 122609976631447) (lf 1523894) (lf 7674638256168252850316)) (node (lf 12282355879) (lf 130857454813382) (lf 12282355879) (lf 12282355879)) (node (lf 1482805) (lf 17248985273) (lf 1482805) (lf 1482805)) (node (lf 1153027620096835744) (lf 3473755) (lf 1153027620096835744) (lf 1153027620096835744))) (node (node (lf 819738705199775878) (lf 1794139) (lf 1523808) (lf 819738705199775878)) (node (lf 102816082649227) (lf 138004616012003) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352037526) (lf 16846250171) (lf 101167352037526) (lf 101167352037526)) (node (lf 15638143177) (lf 3506545) (lf 15638143177) (lf 15638143177))) (node (node (lf 121506572230805) (lf 9224362949183415074970) (lf 917582) (lf 121506572230805)) (node (lf 97318524510375) (lf 1135037413527748780) (lf 97318524510375) (lf 97318524510375)) (node (lf 103916399648939) (lf 2105567) (lf 103916399648939) (lf 103916399648939)) (node (lf 1504245711217672206) (lf 12886081552) (lf 1504245711217672206) (lf 1504245711217672206))))))
set_option maxRecDepth 65536 in
private def p1872411 : Prog := (q (q (q (q (q (q (q (q (q (w 0xafa0eec1dd0399 0xfdc1eb4487855a 0xe4e1c983988913 0x57a1ccc0e10219) (w 0xaa2245c057017a 0x304162448d840e 0x4dc006437d86fa 0x50c09c448f813e)) (q (w 0x124e1e683ca8923 0xeea1d8c3dd0761 0x12561e283bb87ee 0xfb220fc41f0019) (w 0x109400644978776 0x106e20d800c884b 0xeda20cc4190019 0xfdc1d943b787d2))) (q (q (w 0x126620b800c8767 0x58224dc117037d 0xecc1e2449d817e 0x12861f883ee893f) (w 0x2ca251c0cd0165 0x105c21381970236 0x105e07c843f089e 0xdda252c1170165)) (q (w 0xe7a253c2b70572 0x4321c7c0a3071e 0xcac1a6439f803e 0x129608d84a48953) (w 0x6640dd80f1030d 0xae419784a28957 0x128e04d834d069e 0x12b60c48025030d)))) (q (q (q (w 0xbaa257c0e1020d 0xba2258c35f01c2 0xfdc1d544b3855a 0x7f425bc3c5096b) (w 0xef61f883bc8973 0x56a1cbc3b1072d 0x56a25dc09b013e 0x12ec05f84a5028a)) (q (w 0x2fc18282c4894b 0x12f605f810c8977 0xe0c06f839f0315 0x104c006439f870a) (w 0x107620e800c897f 0xc7a027c147009d 0x4f2260c2b30572 0x61a18ac149062a))) (q (q (w 0xd2a261c1970252 0x572262c2b50572 0xf6a263c0550262 0xfdc1e943918722) (w 0xf6e1f483e487a7 0xf8a1f2c075012d 0x52c0c443e387ee 0x12841ec43e98286)) (q (w 0x3ae07880ea87b3 0x62a1d5c4890755 0xf741ea426f84de 0x3cc07c810887ef) (w 0x1326110821a8913 0xdb2265c19d06f1 0xdec23c44cd85e6 0xd6c10a8280899f))))) (q (q (q (q (w 0x134e179830a89a3 0x92600a80190491 0x3226ac0d1069d 0x4cc0b040a5814a) (w 0x13660cc818a89af 0x7640ea44db8702 0xa6c0e4829c89bb 0xa761e683de8537)) (q (w 0xd221e6c227063d 0xd32168c2d104aa 0x12ca26fc34901a6 0x7ac13d44b38602) (w 0x3f405944e18502 0xd3426f83750296 0x7ec25b82a289c7 0x127c15444e58402))) (q (q (w 0x6f2117c22f09cf 0x1bc13244e98122 0xf741df44eb83c6 0x78c16c826107aa) (w 0x3406c80b285b3 0x61a06cc0c1016e 0xdd21eac149029e 0x125415243dd86a2)) (q (w 0xa7614e83ca892b 0xc1a1e5c1330641 0x21c20544ed8402 0xa961e382a489df) (w 0x57a196c32d063d 0x13a205cc0b902da 0xab419644e98336 0xf1415344f186b2)))) (q (q (q (w 0x13d6072848e89e7 0x39e09c800701cd 0xa8e183829d0545 0x13de2148133084d) (w 0x39a27cc2010545 0xb0400c80bb09ea 0x52405982cf057e 0xc0418f832505de)) (q (w 0x7340f682fb055a 0xd6421a841309e2 0x804273822a81cf 0x8ae067815e83db) (w 0xb3c16080cb069d 0x73417d80b289cf 0xd34110c221065e 0x13c618082ad09ce))) (q (q (w 0xafc21682c909f1 0x138c1bc44f5847a 0xcac0e6821d043e 0xa92271c35905ee) (w 0xd9c152c3ef07e2 0x138a1f8c28507df 0xe3421544e38712 0xab411084e709f3)) (q (w 0x10d4073824b0602 0x13e41c344fb8826 0xfc227cc30106b2 0x138c21e82f1064e) (w 0xfc6209843501ce 0xbbc0f0849504c1 0x8640e482ff01ee 0xfc4190804b09ea)))))) (q (q (q (q (q (w 0xab410682f106b2 0x97c27c84390602 0x39c271843d050a 0x109a1f8c413086a) (w 0x10bc126840502e2 0x2cc17d81cd0422 0x139c27883210286 0xd641f8824b09f6)) (q (w 0x13e41bf8301055a 0x10cc209843501ce 0x51c0a284ee87e3 0x884059828d0642) (w 0xafc16482cf0546 0xbc41ac81ed039e 0x10f418082ad041a 0x104c21a80e709c6))) (q (q (w 0x5d405941478402 0x93427384f1080a 0xbec0fa81470496 0x10bc0e68433085a) (w 0x9d410a821304d2 0x13e41bf83f10862 0xab407384350826 0xd9a073c4390602)) (q (w 0x7520a3c30707b2 0x5d615f82c10032 0x7b61c4832b07b9 0x70a109c20707f1) (w 0x12dc15341c38752 0x9d6017822183f6 0xa02151c4b90551 0xa40f342fb80ee)))) (q (q (q (w 0x320f3c2e905ce 0x5d41248245008a 0xe1c19e833b0582 0x9162098325063e) (w 0xb3c05980dd0851 0x9260a484350826 0x3427381350189 0xb040ba8019046e)) (q (w 0xc7c1bf8249057e 0x104c25983250052 0xd6407382ad05ce 0xb9c01482450602) (w 0xd6425982ad0602 0x540ad401981ce 0x5ac1a6402982ba 0x106020804e81cf))) (q (q (w 0x312027c09f0279 0xae419c40c58136 0x4f605082ae826b 0x3a209dc09f0275) (w 0x27c09c40e9813a 0x91615b82fc8273 0x1242124c2b705fd 0x27c18a42af813e)) (q (w 0xbfe14f84d085fb 0xb2a075c09d01d5 0x15c05c42b18562 0x6ce0d984a48173) (w 0x28a06cc09d01b1 0xe7405142cb8736 0xc561d383948147 0x28a165c3eb0595))))) (q (q (q (q (w 0xf0c0e140a387ce 0x26e04d800c8387 0x32054c0a90019 0x27400640a18142) (w 0x27e04f800c813b 0x32053c0a70019 0x108400643398846 0x1600280b2801b)) (q (w 0x2ca004c0090165 0xacc09e400b8016 0x4f61de83ac8167 0x27a19dc16b084d) (w 0x3a219ec009000a 0x87c1e64395804a 0xe7624b82648737 0x7ea1d3c28909d5))) (q (q (w 0x12c10c43a9805e 0xeb61ec83688433 0x240058005097d 0xf360ce837a8787) (w 0xeba1ecc20d0459 0xc4618881fb07b6 0x4921edc0110135 0xf9e0e081bd01f2)) (q (w 0xd321f5c2f3060d 0x10d41e143f1864e 0xa4c14a81cc8787 0x73c10682428527) (w 0x74415f424384c2 0x986180848683a3 0xc7a173c2ad05cd 0xcc61a883310422)))) (q (q (q (w 0xf0a209c0bb02bd 0xe3c1e844218192 0xa96152836a871f 0x76e16381db0581) (w 0x79a1e8c19d0315 0xb9e15682e703d6 0x6340c581450275 0x10d6039818a8847)) (q (w 0x12410d448781ca 0x73c15f404984fa 0x62a248c2ab0592 0x9f224ac19901ba) (w 0x4cc0ad449783d2 0xe5e1cb81fa894b 0xa3e148828f0399 0x5ac148c38d0375))) (q (q (w 0x12de12582a88967 0x73225cc301070d 0x742129c25504a6 0x7640ba41d1859a) (w 0x9640e64255857e 0x7bc0ee425984b6 0x12413c41dd8446 0xe340bd834e8093)) (q (w 0x62c023813a83df 0x804153425b830e 0x1346098816084f3 0x4d2271c1650699) (w 0x5bc1a744ef829e 0xe1a27ac2cf09e3 0x8dc15f44f986be 0x95411a801889f7))))))) (q (q (q (q (q (q (w 0x984156830103b2 0x76619784e28033 0x62211ac2cd0691 0x8041f542558266) (w 0xcbc097832284c3 0xddc0d38298859b 0xd44195838903da 0xc7c10c832083db)) (q (w 0xfae0cc81ba8433 0xe8227ec3270695 0xa7418542cb8596 0x13fe0b581bc8743) (w 0xc32108c2110659 0x83c116429d853a 0x14062478188865b 0xd3a281c3370699))) (q (q (w 0xd84214450582f2 0x14260cd84288a0f 0xb3c1f581970785 0xc3408781bb0852) (w 0x80415483c90722 0x92c1a3842d0592 0x12e21a3c4330872 0x1436214850b86be)) (q (w 0xd2c287c2250269 0xbcc28684368a23 0xaa41e483910616 0x8040dd810f0496) (w 0x12aa286c439087a 0x109a289c42909ee 0x10b228ac4f702b6 0x2bc288450d8a1a)))) (q (q (q (w 0x6f40dd8093024a 0x81c1d0848c8a23 0x143628684328743 0xa3425084fd06d5) (w 0x1424154840b078e 0x10f41258201031e 0xa9227ec42d0872 0x63c284840b051a)) (q (w 0x10cc27e850c854b 0x144227ec33b068e 0x14361128135015a 0xcbc28a85130841) (w 0x10860dd834b0a1a 0x8e400a804300c1 0x254213815b02ba 0x2bc0a481250312))) (q (q (w 0x4d2286c383015a 0x6f4214850d0032 0xa941a582250376 0xd2c193824b087a) (w 0x102c14683ee8033 0xc9c125843d0842 0x10dc17982a50696 0x10e41a583270032)) (q (w 0xcec1c1824b087a 0xe341a3843309fa 0xa34284840a8033 0xd1e1f8836a854b) (w 0x81c15383c70942 0x65c1e1812307f2 0x63c0e080f90852 0xa9621c81bd054a))))) (q (q (q (q (w 0xc341b5c2010859 0xa9a1f7c3c90722 0xb241f7836b86d6 0xfbe0dd810f069e) (w 0xd1c1fa849306d5 0x6421c83ef031e 0x4921a3c43d0866 0x1d40c580f109aa)) (q (w 0x24c28484290376 0xa34218840b0a0e 0x10f41528347050a 0x6619d80190866) (w 0x62a152c0c10215 0x2424c433b81be 0xd1e002844f0016 0x876112821d063d))) (q (q (w 0x432112c0e10315 0x61a075c10b01d6 0x113c1a3436b825e 0x48c0bb81c0868f) (w 0x4bc197832082ef 0xfc605b810687df 0x11e0c58047030d 0x12d40f083a90889)) (q (w 0x112403a840c8753 0xf141538285051a 0x4408343a98752 0x108608784270212) (w 0x10f6229820507f5 0xbea27ec2f10615 0x5140d842fb86c2 0x11404f450781f2)))) (q (q (q (w 0x143605f815e8a13 0xafc16380cd0189 0x14461a98386818b 0xde41bb81f10531) (w 0xc9c1d683088a27 0xc261a7834d0592 0xb1a1d6c37109dd 0x9f2277c0110026)) (q (w 0xbee17d821b043e 0xf2e1ab832b0795 0x514176817f0271 0xbdc1ee837703d6) (w 0x9b40bf82ec83d7 0x9ba136c3dd06ee 0xe1413e426f86e6 0x9cc1c342ed85de))) (q (q (w 0x604176427385b6 0xde2137c26f06f2 0xb740bf838704d2 0xabc136827304de) (w 0x94c0ef82190696 0xc7c02581eb039a 0x8741c4832b0642 0x4e413681ec839b)) (q (w 0x8740e680b1056e 0xc8418f804b03d6 0xdda0e6c3890656 0xad419e82f9034a) (w 0x137c1a482af0286 0x12c0e68389069a 0x7361958321063e 0xc320f5c2010801)))))) (q (q (q (q (q (w 0x8040fd41ed840a 0xc0c071810c8433 0xd5c1c583cc81c7 0xcf2134c283043b) (w 0x1062136c11b022e 0x9be2308009000a 0x996132813d03f5 0x1404e809b020d)) (q (w 0x7c1ed42738012 0x9ba157c109020e 0x11c157426f8016 0x9ce005827285bb) (w 0x7ea16ec2dd0315 0x8140f184d30756 0x78c1ce84cc83f7 0xbbe005841a85db))) (q (q (w 0x11c406b80df000a 0x1400482ee861b 0x5c422042ef88e2 0xa14176437382f6) (w 0x80c0f18220873b 0x7560ed81d48443 0xbac15581e10621 0x52c0c341db85d2)) (q (w 0x33c06581068623 0xf360d2825a8197 0xddc122c1f10489 0xa1c11043db86f2) (w 0xc460a183108443 0xf76101820708fd 0x7ae24681eb0551 0x7a20fcc1e303f1)))) (q (q (q (w 0x5820f4c28109c2 0x5e40024419817a 0xc0416244e182e6 0x145e1af80e88a2b) (w 0x91228cc32b06ed 0x9161bc837701c2 0x7020a6c14d0622 0x105e1c681bd082e)) (q (w 0x6fa1ccc3030731 0x70228dc441071a 0x65c1a3838d02f2 0x146e220851b0332) (w 0x45c08d8173068d 0x105c21384410a36 0x5340de44178882 0x5360cb83570716))) (q (q (w 0x42a152c4ef0549 0xe1400ac00f002a 0x146e0af815b0a12 0x71610481c50415) (w 0x53c1ea80250311 0x41a104c3830292 0x82e1c280f701f6 0xf561fa849304f1)) (q (w 0xdda28ec19d0375 0x147e1ab83370342 0x9ea290c1790a39 0xb02291c07506c2) (w 0xd140af4525859e 0x14a60b583ea8a4f 0x13a295c16b069d 0x14b60a4831b0096))))) (q (q (q (q (w 0x6ea297c14902b5 0x41a298c117035a 0x11402740218042 0x1442027c15f02b6) (w 0x8408545118606 0x14661a885188043 0xeb2299c305070d 0xd7c24a43ad844e)) (q (w 0x12c618184b0892b 0x1472295c38d0a55 0xe2428f451d8716 0x14661c485188a3f) (w 0xcf2243c35f090d 0xd741f7433d8016 0x7361a881cc87df 0x14c21f8c30507e1))) (q (q (w 0x17420c45318716 0x536057814c8833 0xe2173c35905cd 0xf4201bc0370002) (w 0xe34073403986ae 0xb9e18082e681cf 0x12f2137c46104dd 0x47c21e43d1860a)) (q (w 0x12f60b181ba887b 0x79e0e582b703cd 0xaa40f583dd0805 0xac61c782b083d7) (w 0xb1a1c7c0bf02b5 0x78c13341d583aa 0x23c0f1839684cf 0x61428b8188872f)))) (q (q (q (w 0x62228bc0070086 0x65c05784c3072a 0x14d602c815c872b 0x13e229bc35d030d) (w 0x3dc0c34539853e 0x2400580a08a77 0xcf229ec2b3000a 0x2c04d453f8252)) (q (w 0x150e08b83ea8a83 0x28e05183a30329 0xc5401e802f0889 0xfec103830b07c2) (w 0x3bc20680930896 0x105c07682f50326 0xf62208453087e 0x8540ca813f0275))) (q (q (w 0x148c1d281890096 0x70c1b0829f00ea 0xa1414584470892 0x934128824f0506) (w 0x110c0c7848d054e 0xac2025c207089a 0xa3c18981d70652 0xa0413e8455041a)) (q (w 0xc1c0f0811305fe 0x114417982d709a6 0x62406a80e1024e 0x105414f80750316) (w 0x3b6103844f089a 0xd9c08981410145 0x12c2051c2f309a6 0x12641d4842109fa)))))))) (q (q (q (q (q (q (q (w 0x3be24380470316 0x28c22880e10606 0x109c0768449050a 0x81c2268415031e) (w 0xe441e283e307a6 0x12c1e384a10792 0x24c1fd8091080e 0xf420684170896)) (q (w 0x44e21f844108a6 0x114422482850145 0x113420a835f06c2 0xb5c228413f840e) (w 0x9fc06a80e103c2 0xd9422480750316 0x5060c78283050a 0x28c22880e101dd))) (q (q (w 0xc14116820d0282 0x44c223824d00a6 0xf4c1c884a1027e 0xf141e483c70766) (w 0xfec20382070096 0x114c2138415089a 0x244049803d031e 0x105c220840d0896)) (q (w 0x8140ed404b887e 0x28e1fd8455088a 0x3be025828d0895 0x109c18180a308a5) (w 0x109c21e84448147 0x46c0dd41138882 0x1e20a0c179027f 0x64e023818b004e)))) (q (q (q (w 0x10fc1a380d704b5 0x12c42284195884e 0xa420e1c2f105e6 0x7840e1830b021e) (w 0xfec1b9802f0432 0x1ec0c78427012e 0xf1425a82010096 0x105c13c83c90722)) (q (w 0x110422980ef087e 0xb2c08a407b8896 0x804276830b018e 0x38418182dc818f) (w 0xbcc228811586be 0x1ec01d811f018e 0x63c2138415089a 0xe440258191007a))) (q (q (w 0x3bc21f82790792 0x1114225844108a6 0x6d41f883468077 0x110420b8199032e) (w 0xf6213843f01c2 0x99425c82770891 0x43401680a306c6 0x9b424c812f0182)) (q (w 0x9c08f81b90226 0x62c16e812700da 0x111401e8187008e 0x12c417481e10566) (w 0x11441af80e10606 0x105c21382f105e6 0x9e2208453087e 0xec22584b70611))))) (q (q (q (q (w 0x9c18583df0926 0x6dc0dc811308a6 0x10fc2208417021e 0xa341ea836c807b) (w 0xb740cd840d0896 0xd7c013803b08a6 0x10fc22084270606 0x133201ec03d088a)) (q (w 0x112c142804b87aa 0x114c21f83610892 0x111401e84510076 0x1d41ce844880f7) (w 0x66c0c5844b00da 0xec2208453087e 0x28e222803d08a2 0x1034225828d0095))) (q (q (w 0x1144222807b0146 0xf601d8453007a 0xfd424982790889 0x114401d8453099a) (w 0x109c21f803d01c2 0x9f414f84468097 0xb5c15481e1049a 0xfb41fa83d30926)) (q (w 0xd340a1834680f7 0x1104125838d09be 0x9fc02983d88147 0xb5c07681e1088e) (w 0xecc1e983e30722 0xe841e283c90222 0xda419380a30552 0x101c0c4820700f6)))) (q (q (q (w 0x2441b0807507f6 0x1034224819b0126 0x12c141828d050a 0xec2208453082e) (w 0x114406b80d5004e 0x109c21f803d01c2 0x68c29f40278896 0x61201dc18d0316)) (q (w 0xbaa01ec19f0252 0x48c29f404b8602 0x4cc29b407b8242 0x31e1c681408147) (w 0x182076c35706ed 0xd7c17440ef8476 0x59c065842a8223 0x48e14482ec8227))) (q (q (w 0x49e18281d30589 0xe2419a82230699 0x44007815e8283 0x4cc09481348023) (w 0x50e05e810c826b 0x8201ec0730079 0x16c0ae419181f2 0x57c05d853e836f)) (q (w 0x2ec0ea41b982ba 0x19411c80608387 0x344064852b02be 0x62425981bd0a7e) (w 0xa7c1c341d5871a 0xd2c287834e83af 0xd2a0edc179059e 0x5bc29e420782f2)))))) (q (q (q (q (q (w 0x6840c4421582ca 0xd541bc421986ae 0xe14152422d8712 0x2c002809c849f) (w 0x4ae095815a84a3 0xd2a132c357030d 0x674132427f8656 0xa260ce80ec84cb)) (q (w 0x56a0fac1f50491 0xb3c282424982d6 0x47c0df428b871a 0x61c0a98106837f) (w 0xa3e0998322851b 0x82a144c38b0511 0x2dc2924291817e 0x73615681cc854b))) (q (q (w 0xa9e28a80b30585 0xac607880fb05d5 0x56c01080150a11 0x146a00ac0bf0a1a) (w 0x52c0ad42cb8042 0x1440af4145828a 0xcd416d804885af 0xba601182b08093)) (q (w 0xea05ec0bd0595 0x37c0398021016a 0x10ac23880bd0836 0x37c21a42ed8706) (w 0xbfe100840285eb 0x14004809b02c1 0x21a180c53f0016 0x68c1c1803b01ea)))) (q (q (q (w 0x63407981b0810f 0x56a079c3830312 0x21c29f40f58176 0x194033815f019a) (w 0x5c4262834d0696 0x1941a6406786fe 0x3cc0c4815d029e 0x53e0b8838306fe)) (q (w 0x1cc104808705dd 0xd3c1a6841b019a 0x56c032806300ae 0x131c238837f02ba) (w 0x143c26a406382e2 0x1cc06f80670076 0xbb4215848b0836 0x131c238838306fe))) (q (q (w 0x18c094813302e2 0xf42031c4410132 0x122c20d80df0062 0x19e2158171098e) (w 0x41a031c44100c6 0xbfc200408782fe 0x9c22b41b187ba 0xfac07884d8804f)) (q (w 0x826104800885ff 0xbfe1c1837f05fd 0x2d4063811b010d 0xdfc2a184c50a7e) (w 0x6340da82ae810f 0x56c04d80df030e 0x131c00c848b010e 0xe0c1bf802702d2))))) (q (q (q (q (w 0xe0c256406380c6 0x6d616782c4810f 0xe0c041807d0311 0x4d61138134855f) (w 0x33429f80f105d9 0xd341a5806502be 0x4c41bf8171098a 0x20c0c58441026a)) (q (w 0x20e1c1806300fa 0x20c04c80670881 0xa6c135814e80cf 0x11040318067055e) (w 0x131403281b880cf 0x4d40b4837f069a 0x24414d826b05fe 0x19c013816900c6))) (q (q (w 0x128c1d6834c8107 0x56c0c4806506fe 0x9ac17f808302ba 0x244013829b02d2) (w 0x18e031838300ce 0xd2c11181df04b9 0x4640844067869a 0x8ac085408381ae)) (q (w 0x241284091816a 0xae415b80ec8213 0x2c004807881db 0xe0c0d2853a826b) (w 0xe0c0f282ea829f 0x26c0ad4171870a 0x9e20efc0050012 0x102113c201053a)))) (q (q (q (w 0x4240c642298452 0x4d40c6422b867a 0x13a09ac3830212 0x9e423242518176) (w 0x36c0c5425d878a 0xabe1c181a5053b 0x1e6000800300f1 0x866004853f0431)) (q (w 0xa7209ac33d0269 0x77a14ec3830346 0x6bc28c41df867a 0x5b420941af85f2) (w 0x21c014809c82db 0x70a15bc383030e 0x11fa0e1c385055a 0xbba175c47d05e6))) (q (q (w 0xa1c27542ed834a 0xbe60788108850f 0x5da183c37f09d1 0x2c0ef417786fe) (w 0x2b4057812483bf 0x7b60f684648613 0x142403b82af03a9 0xdfc076838300ae)) (q (w 0x5a4263819d056e 0x3ec135821c83ab 0x147400c42af85fe 0x6215bc37306fe) (w 0xdcc1bf81bd033a 0xabc1e143138852 0x10c40ea815f0192 0x64184802f0442))))))) (q (q (q (q (q (q (w 0x10b421b840b07f2 0xadc18980950866 0xdcc2138429060e 0x4d20eac42b06fe) (w 0x14f41c2838303ce 0x25604a8176826b 0x71c15a853902e9 0x6640ef853d026a)) (q (w 0x5d61c2837f032e 0x4d406e81930561 0xe0c15085350252 0x21c25f40dd870a) (w 0x3b403140878052 0x18e1c2837f0a7e 0x18c24a82770561 0x6f40dd80dd010e))) (q (q (w 0x10a4263830702ea 0x7541c2838306fe 0x18e215842702d2 0xa8402cc05902d9) (w 0x13a043c42700c6 0x794052404f8386 0x2e4056804e81bb 0x21c0b4829f0176)) (q (w 0x18c21581d5084e 0x5c40fa802a809f 0x674052807701ca 0x16415080dd0156) (w 0xae05c8169098e 0x3240af806503dd 0xac0de81bb01a2 0x18c04a8037009e)))) (q (q (q (w 0xdfc0ea842702d2 0x13ec273402b8856 0x992027c38506fe 0xb3c29540598212) (w 0xcf41c684c480c7 0x2561c684fe810f 0xb0a052c0ad04a1 0x59c05240b98476)) (q (w 0x3760948394814b 0x1502056c0ad03b5 0x12e209ac009000a 0x32429f416d86a6) (w 0x3b428e815d02be 0x9220b8c38b033a 0x137204dc00b0136 0x4920bac0170476))) (q (q (w 0x344160412581f6 0x142c06e41778176 0x14ac03281708327 0x5a41c5819d037a) (w 0x5c61ae828e82d3 0x12a20e1c38904fd 0x1cc14e41c78712 0x76e1c4852083ab)) (q (w 0xb320f3c38d0a51 0xd6c0eb41f586ba 0x82615c820883af 0x2f2048c3850121) (w 0xb3c02740bd870a 0x1160228516809f 0xb2a00ac3050029 0xe340564221870a))))) (q (q (q (q (w 0x94601182fa815b 0x86c10f81c9092d 0x3dc08441c983d2 0x16619e805881ef) (w 0x26a0f4c0f101d1 0x1604380050012 0x26e05a8303095d 0x126a132c131013d)) (q (w 0x1bc1cb41ab8356 0x9fe18184f884ef 0xa3e0b3811b0029 0x6da14ec1a90979) (w 0x3fc0c341b78262 0x35c08440ff82b6 0x3fe29f80fe855f 0x862158c1a30309))) (q (q (w 0xade1ab818b034a 0x36e15b80db0431 0x62c0c481310139 0xade02d84d08433) (w 0x11cc236826708d1 0x1a604c806884cf 0xa5a10cc33b0431 0x33c15742b98736)) (q (w 0x6f2067c10b021a 0x90c0fc410b89c2 0x78c1c184b50776 0x118c232820109e6) (w 0xa0c22f845d08b6 0xfa121c35d06b2 0x116201fc11f0126 0xfc1fe42cb86ba)))) (q (q (q (w 0x1394016802f0852 0xa6c14b845f03e6 0x7740f182cb08ca 0x118422e845b08c6) (w 0xa0c121824b0446 0xfe1ae835906a2 0xb9c15681f10571 0xb4c248826083bb)) (q (w 0x12d41e9839103f2 0xbcc10083ed07e6 0x120a0f9c1e3099a 0xc7a0fcc48504f2) (w 0xafa111c3490576 0xacc15a84c1047a 0xcc414c4243870a 0x98617382ad03e2))) (q (q (w 0x6fa111c223048d 0x35c19e40938126 0x80c13a412f825e 0x9d617a8500837f) (w 0x4be0c5812f0311 0x9e6061805d09ad 0xbd413a80710141 0xb3c0a8853c8533)) (q (w 0xdf403f80d7068a 0xa640c4818703a6 0x28203fc317063a 0x37c06c82cf024e) (w 0x67c0d1818d0212 0x85c18e807f0102 0xcfc252407f8566 0x1fc2208171017e)))))) (q (q (q (q (q (w 0x14f203fc4590a66 0x3c167810d01ae 0x74c0608247058a 0x13405040d9860a) (w 0xc64065824101be 0xb3c26f834f058a 0x2140d1853d016e 0x7d406c82990102)) (q (w 0xb52026c37f060a 0x216240847d05d6 0xf1404282d903f1 0x98c1df83bb07ee) (w 0x6240c3806d01aa 0x68c29e40858556 0xc5c26f8085033e 0xa0c026820d063a))) (q (q (w 0x2dc0da404d86fe 0x28c2204085860a 0x21429e81a301ae 0x134119823703ea) (w 0xb1a026c45900fe 0x1fe18281d30182 0x123c038809d030d 0xa92038c2f504ea)) (q (w 0x2040d1822b060a 0xa5c0e5807f00e2 0x1164026839b07de 0x3d2026c03f0536) (w 0x22040c133042a 0x13421540b783aa 0x6fc1fe404d88da 0xc140f9818f0126)))) (q (q (q (w 0x119422f801903c6 0xe3422d846308ce 0x1f40d5810a8127 0x31c0388243025e) (w 0x1c60cd838d0a66 0x1c4060c38d0031 0x10c2049c2830126 0x134049845d00e2)) (q (w 0x772026c29b007e 0x972026c04d007e 0xa0c20782870776 0x8d2038c45f08ba) (w 0xa54149809384a6 0x1341c4832b00e2 0x1c6231845b08c2 0x17a06ac04d039a))) (q (q (w 0x144c10f822300f2 0x5ec07b8039008e 0x94c0e384df02e6 0x67414484a703e2) (w 0xe2406a803f0882 0x24a06cc04d0656 0x129c149832b052a 0x35406c8389034e)) (q (w 0x28a049c04d007e 0x1c2012c255004a 0x9ba051c04d04c2 0xa4c12982d103b2) (w 0xcac1c48295035e 0x24c03880a308c2 0x20429e4071809a 0x28401281a1034a))))) (q (q (q (q (w 0x5c410b83cb04f2 0xa3c13740258656 0x1c2040c1ad0852 0xfc0268093004a) (w 0x106402d809c804b 0xc440ae403f82c2 0x1361c183010a7e 0x13405a80cb02bd)) (q (w 0x138c004404d870a 0x82004c37f0412 0x2405a84f101a2 0x432004c38506fe) (w 0x4c40ac809f001e 0x1c6007814280b7 0x24e1c28191073d 0x9ca043c12d010d))) (q (q (w 0x96a050c17902e6 0x14741ab819d02e6 0x5cc25382ae8147 0x14740ce81db0146) (w 0x32e1ab83cc8147 0x3560b2852f0699 0xb3c27a84dd0585 0x3d605982c681b3)) (q (w 0xea07bc01f07a1 0xd841c3407580ea 0x42e10082a28213 0x57a093c38b0995) (w 0x38405a815b00b6 0x4f40ff412f8606 0x226044808d04ce 0xef40ff808b04cd)))) (q (q (q (w 0x8c41dc83b50762 0x59406740898112 0x10ac22c8471060a 0x2fc215408b8882) (w 0xa44026408d8882 0x78c23980e10962 0x106a09ec47103c2 0x43400782390012)) (q (w 0xe142158471009a 0x1164220808d056e 0xcf40b7815e8287 0x27401f805d0252) (w 0x23415b814301be 0x1104215845908e2 0xa0c14284ce807f 0x1741ff813d037e))) (q (q (w 0x41c20d803301f2 0xadc1058093021a 0xe141c1837f0882 0x10ac01f80d708d2) (w 0xc4041403388b2 0xa840468032807f 0x56a019c46f08da 0x3d2041c4410116)) (q (w 0x20c2848133002e 0x43406f83990882 0x20e2158459070a 0x20c0b080910a7d) (w 0x1164238810d01ae 0x20e1c284410856 0x40404e80b3049d 0x22e22c80e101be))))))))) (q (q (q (q (q (q (q (w 0xf3c047c393011d 0x4640c581eb00da 0x22c026810701f2 0xdcc2048053049a) (w 0x11c426b815f09a2 0xe0c220842b08b2 0xa7c235846f070a 0x136041802d0066)) (q (w 0x16c02181a501e5 0x24c0538075008e 0x11c405780ab01ae 0xe0c220842b08b2) (w 0x10c0c64053870a 0x73c25d405b8262 0x8bc12580088117 0xcf410180d10116))) (q (q (w 0xc40ad814507fe 0x18420d8373073e 0x1164238810700b6 0xe141c184410856) (w 0x11a414f846b08de 0x20c007805300a2 0x11d2004c033009a 0x2c069808b0216)) (q (w 0x10c20483e9049a 0x40404e822100aa 0x3c029800901be 0x11c4041802d009a) (w 0xe0c220842b08b2 0x11a414f846b08de 0x110421580bf0066 0x11d410283fe8013)))) (q (q (q (w 0x78c239809b023a 0x10ac22c81ff03fa 0xb5c118400b8882 0x83c00583af076e) (w 0x10ac05a84a508ee 0x52005c4590882 0x222019c08b01a2 0xb41cc847303c6)) (q (w 0x83c12f80330016 0x2d4252847708d6 0x11a422c84410856 0x4c40c181c88017) (w 0x37c0ad803386c2 0x10ac05a84a50012 0x2c23684590882 0x11041828070809b))) (q (q (w 0x9441e840538856 0x16c029841b00ee 0xd8405a84a50012 0x13422c800b08da) (w 0x2d40af842b0882 0x4ba026c4410856 0xc2c17884b103ca 0x8140fe84b507ae)) (q (w 0x11d4234808b07fe 0xb408780d1023a 0x11b402683990136 0x10ac05a84590016) (w 0xeac0fe400b8882 0xbc410281cf0616 0x34425883ff0976 0xb40118031021e))))) (q (q (q (q (w 0x11a405a83990136 0x1104215845908ea 0x2d40bb81068047 0x1104215845901be) (w 0x106c01180b3060a 0x2c0db815f00ba 0x10ac22c80b5094a 0x48c23a400b8882)) (q (w 0x10440c7806f0047 0x36c01d821908f2 0x37c000844108e2 0xbb2026c42b08b2) (w 0x8c23c80538342 0x9da011c459031e 0x11d41ff802f040a 0x56429f81050232))) (q (q (w 0x1cc2088023030e 0x11c4026806d003e 0x10ac22c80df0882 0x141c00a404d80a2) (w 0x1d40c680db0432 0x11c4026846d00ee 0x37c000800b0882 0x1102026c42b08b2)) (q (w 0x10ac22c80df01ee 0x1044037802280ab 0x61424482ef007a 0x37c220810d02b2) (w 0xf02011c42b08b2 0x1b603783a7011e 0x1be08781fb08e9 0x68c0c28159020e)))) (q (q (q (w 0x1b4208803d05de 0x8c016803107fe 0xd8423c846d00aa 0x1104026838106ae) (w 0x10ac22c80df0016 0xac4177402380a2 0xf622c803d00e6 0x11641ab8053030d)) (q (w 0x41c174810c809b 0xd7c06f81590a7e 0x3dc0c640538606 0x8c239835f00a6) (w 0x37c005844108e2 0x1104286842b08b2 0x2fc252400b8856 0x2cc18282c68047))) (q (q (w 0x3c00b839900a7 0x56a02ac42b08b2 0x8c04680550a12 0x2c220842b08b2) (w 0x11a4220842b0a1a 0x110424e842a8017 0x149c00984ba8047 0x4e1828387019e)) (q (w 0x33c1af80b309dd 0x54c04f83050026 0x8c09981290262 0x1104215845908e2) (w 0x82004c00b0012 0xec0a98507060a 0x36c000818d0432 0x2c21580df02de)))))) (q (q (q (q (q (w 0x2400f84710882 0x2fc010401388b2 0xd7c236847300de 0x11e4009838106c2) (w 0x11a41ff816f01b6 0x11c4016801f0062 0x1164004800b0882 0xf4422040138856)) (q (w 0x116400480df0026 0x3e417740098856 0x61c08981070027 0x11641af80e10622) (w 0x240aa81570856 0x106a010c00b0882 0x116402d818d003e 0x2c220800902aa))) (q (q (w 0x104403684688047 0x11e40168051007a 0x11040048155009a 0x52c009402d8016) (w 0xb420d8043030a 0x41c011836108da 0x11640388113021a 0x240aa81570856)) (q (w 0x84239800b0882 0x2c0b2830c8013 0x5bc21584590882 0xc1400484410016) (w 0x2ec06c40098856 0x4e1a8831e8017 0x861bf8167027d 0xe0c01080ff0375)))) (q (q (q (w 0x2c40cb837f0a86 0x8e1ab837a8043 0xb72016c1e3037d 0xc606b8199022e) (w 0xee07e80fb0229 0xf6057833707b5 0x934154849f0659 0x13618181108087)) (q (w 0xa32010c1630041 0x150c08b80d70332 0x1561c2838306fe 0x7a407481e70275) (w 0x2a02dc18b0312 0xa2c06880bb0172 0x3c417c80010372 0xda005c16b03d2))) (q (q (w 0xcf41f5854300f6 0xe34262812900c6 0x8ec07a403782aa 0x7c030849509b6) (w 0x1ec1f3803500ca 0xcf41f5854301e2 0x56409481310266 0x5541c684c5001e)) (q (w 0x3bc153401f806e 0x2ac05682cf02d2 0x4c40998037003e 0x24007c00f02b2) (w 0x2cc0bb82f8803f 0x4cc1cc80bd00e2 0x99400881590252 0x5541bf84c5070a))))) (q (q (q (q (w 0x25c03e8022806b 0xbfc28e83e7024a 0xf9201bc1a506fe 0x147402d809500f6) (w 0x4a40988133033a 0x1ec109804280b7 0x6428e84310872 0x147403d80368087)) (q (w 0xdfc262842b0032 0xa9c167853d006f 0x4cc1c28035058e 0x15c0ac81550252) (w 0xdd201ac265002e 0x9ec13e84c905b6 0x62c170828080c7 0x50403383710436))) (q (q (w 0x12a031c36100c6 0x12e033836f04e2 0x12c01180490459 0xd8403181810306) (w 0xd84098813300b6 0x412024c38d0212 0x4cc1cc826d0066 0x62019c1290262)) (q (w 0xe3426280330092 0x15c0aa801102b2 0x2401a826500ba 0x4140bf81ba8067) (w 0x10c217403584da 0xd421984050876 0xcc004838d098a 0x14409481310266)))) (q (q (q (w 0x15c0aa801102b2 0x182019c26500ba 0xf42021c25304b2 0x7e00f803301be) (w 0xbc10282770815 0x1ec01c83f900e6 0x144094851d0016 0x10e40aa84c50066)) (q (w 0x4cc059842b085a 0x64215402f886e 0x10c403b80388093 0x4cc059802f0016) (w 0x12428e84c50252 0x55400f842b0066 0x2c24380968017 0x147403d819d012a))) (q (q (w 0x55426280330092 0x9a2005c01f0856 0xb240688227024a 0x43c03d8065069e) (w 0x10b40ce851d012a 0xd421980190872 0x5640948131001e 0x240058155098a)) (q (w 0x2c1c680088017 0xcf40b781b88017 0xda007c00b0252 0x15401580ab02d6) (w 0xbe070804c803f 0x7c0b584c5001d 0x2d40ef400f86fe 0x114054401f8042))))))) (q (q (q (q (q (q (w 0x130c0cb80dd01ca 0x131400f838303be 0xa405d816b06fe 0xdfc1c184ab02ba) (w 0x3e0b5800f0492 0xe141bf81d70049 0x2d40b38220803f 0x5ac00a40218236)) (q (w 0x3c22f4025822e 0x7040d981bc8053 0xd60b1850c8067 0xd41bf806501a9) (w 0x7b41fe4037817e 0xaa41e4839108b6 0xb24073824b0362 0x3c03080170976))) (q (q (w 0x524087812b0052 0x47c01a8037071e 0xa60b180bf002a 0x2fc014823901a9) (w 0x58c019837f006a 0x77a014c37f0162 0xdfc0b584c50042 0x10b2010c029004a)) (q (w 0x9240044025817e 0x111422d800b004a 0x150c05a853e804b 0x5ac1c6815f02ba) (w 0x24222802508f6 0x12ca012c45b085a 0x64a014c1ad0242 0xce1c68357001e)))) (q (q (q (w 0x924005c00b02bd 0x2bc065403582d6 0x2e005815a806f 0x90a022c38b0539) (w 0xd7c11240498706 0x1361ab81268097 0x140a009c32b0025 0xec01740518712)) (q (w 0xee1c4803c805f 0xf61ab838d0145 0x16202ac09900d5 0x29202bc19d01da) (w 0x1660b582cf0386 0xe340b584c50009 0x4b40ba8052800b 0x5ac0af824900a2))) (q (q (w 0xb1c17280ea80a7 0x204259405b80e2 0x1160b5851d008a 0x8428880530009) (w 0x5ac1c68531017e 0x10c2029c42900b2 0x10cc1fc8437005a 0xa0c014802500ee)) (q (w 0x1407d821d02da 0x40c01982f90072 0x13140078357070e 0x5ac00580c9071a) (w 0x30c25f8053008a 0x40c01982f9008e 0xe34262800f070e 0x1140b5800b0192))))) (q (q (q (q (w 0x16029819d06ae 0x5c02d400b8182 0xd41c385090022 0x2fc182838f0a1a) (w 0x2c010816b071a 0x117c1138464801f 0x10c00e81f70506 0x2cc16f82e301c6)) (q (w 0xd2c0ba82c9058e 0xbf404381c501aa 0x43c08b811f04da 0x54182828f070e) (w 0xd40af800b0042 0x5ac26280250492 0x3c0038001071a 0x405f80188003))) (q (q (w 0x9a000c38d000a 0x24000843f009a 0x1e1c18210800b 0x2e18f8341048d) (w 0x2c119831b0699 0xafc062803102fa 0xcf41c2838306fe 0x4cc02f8049009e)) (q (w 0x4c013400f826e 0x3e099800f047a 0xfc008c01b00d1 0x123c12080b70452) (w 0x74401582bf03de 0x13c19e8257070a 0x6c02a40158092 0xe1405b803f0452)))) (q (q (q (w 0xcf4015837f0a86 0x8041428146802f 0x1074212833905e6 0xd0c00b800d083e) (w 0x4c19380150592 0x74409b829f063e 0xcf40178257070a 0x3c0158049009e)) (q (w 0x104008400d8706 0x123c01880b7007e 0x95c19e800d047e 0xe141c1804f03a2) (w 0x3c0158049000e 0x1c099844a800f 0x1c03f84f6800f 0x6940a78022800f))) (q (q (w 0x574013400d86fe 0x33409a800d0686 0x8fc11e82bf058e 0xe0c00383250642) (w 0x1e024801f070a 0xc841a1815d087d 0xc9411e82bf047e 0x3e1c280070706)) (q (w 0x54c1bf82330699 0x85c09c82c70a5a 0xe14003800f047a 0xd0c120815e8023) (w 0x4e1c282c1058e 0xdfc11b82bd069d 0x5400582be802b 0xe14009815902a6)))))) (q (q (q (q (w 0x440078383063e 0x12003c007087e 0x2e00f80070632 0x3e0048001004d) (w 0x14f400f800b001a 0x421f4007800e 0x1c006c0090017 0x21411b834e800f)) (q (w 0x81a008c37f059e 0x1c1bf82cf0656 0x4400c40138012 0x24009837f02f2) (w 0xcbc0024007800e 0x108a002c01f000e 0xdaa001c00300f2 0x422a4007832e))) (q (q (w 0xc405040118012 0x6740dd80ed06ae 0x912009c3050716 0x45c02b80070666) (w 0xd5c1c580130236 0xa8413f4007833a 0x674025838b00ee 0xc135850a8027)) (q (w 0x61c0238013013e 0xf6c02580e100fa 0x6741ab8001009a 0x46c02b814d000e) (w 0x46c02b83370716 0x1c000803d0716 0xc06b80368007 0x109a001c001000e)))) (q (q (w 0x42001c0030002 0x6a401d400786ba 0xbdc12980508027 0xd5c009851f0006) (w 0x652009c1730162 0x140084015861e 0xe0018008800b 0x240ce80c70029)) (q (w 0xc013401186ae 0x142994003801a 0x3c0098010800b 0x421380010016) (w 0xc1c580048017 0x2c0038001001e 0x421f8001084e 0x12)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872411 : (runProg 5 (evenMask 217) (s1872411,get4 s1872411 0) p1872411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h15 h16 h31 h79 h97 h103 h112 h115 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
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
  have u32 := (R u63 (R u31 (R u15 Z1563 15) 31) 63)
  have u29 := (R u63 (R u31 (R u15 Z1569 15) 31) 63)
  have u27 := (R u63 (R u31 (R u15 Z1572 15) 31) 63)
  have u23 := (R u63 (R u31 (R u15 Z1573 15) 31) 63)
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s1872411 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z2019,(R Z3906 u103 103),(R u65 Z24 65)⟩,⟨Z707,Z2328,(R Z4113 u103 103),Z707⟩,⟨Z1158,(R u127 (R u115 Z2843 115) 127),Z1158,Z1158⟩,⟨Z1479,(R u127 Z3254 127),Z1479,Z1479⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2151 98),Z4008,(R u65 Z232 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2430 u79 79) u103 103) u112 112),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1222,(R Z2960 u123 123),Z1222,Z1222⟩,⟨Z1533,Z3546,Z1533,Z1533⟩⟩,⟨⟨(R u65 Z440 65),Z2214,(R (R Z4035 u27 27) u32 32),(R u65 Z440 65)⟩,⟨(R u115 Z962 115),(R (R u115 Z2642 115) u123 123),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨(R u18 Z1306 18),(R u124 Z3111 124),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z1657 u95 95),Z3741,(R Z1657 u95 95),(R Z1657 u95 95)⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z2297 u47 47) u61 61),(R Z4058 u29 29),(R Z560 u79 79)⟩,⟨Z1064,Z2742,Z1064,Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),(R u127 Z3166 127),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1852,Z3832,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z3925 u32 32),(R u65 Z29 65)⟩,⟨(R u31 (R u15 Z736 15) 31),Z2339,(R u31 (R u15 Z736 15) 31),(R u31 (R u15 Z736 15) 31)⟩,⟨(R Z1179 u95 95),(R (R Z2881 u55 55) u64 64),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z1496 u95 95),(R u127 (R u124 Z3291 124) 127),(R Z1496 u95 95),(R Z1496 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z2163 98),(R (R Z4018 u23 23) u29 29),(R u65 Z239 65)⟩,⟨(R u82 Z903 82),(R (R (R Z2460 u16 16) u47 47) u64 64),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1262,Z2972,Z1262,Z1262⟩,⟨Z1539,Z3639,Z1539,Z1539⟩⟩,⟨⟨(R u65 Z450 65),(R Z2222 u123 123),(R Z4040 u27 27),(R u65 Z450 65)⟩,⟨(R u82 Z997 82),Z2647,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R u124 (R Z3118 u123 123) 124),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1739 98),Z3761,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z613,Z2303,(R (R Z4067 u32 32) u103 103),Z613⟩,⟨Z1072,Z2748,Z1072,Z1072⟩,⟨Z1426,(R (R Z3199 u61 61) u64 64),Z1426,Z1426⟩,⟨(R (R Z1901 u97 97) u103 103),Z3861,(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2093,(R Z3946 u32 32),(R u65 Z126 65)⟩,⟨Z815,Z2364,Z815,Z815⟩,⟨Z1198,(R (R Z2934 u59 59) u61 61),Z1198,Z1198⟩,⟨Z1519,Z3335,Z1519,Z1519⟩⟩,⟨⟨Z329,(R (R Z2196 u47 47) u59 59),(R Z4024 u23 23),Z329⟩,⟨(R u82 Z914 82),(R u34 (R u18 Z2557 18) 34),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1273,Z2997,Z1273,Z1273⟩,⟨Z1552,Z3684,Z1552,Z1552⟩⟩,⟨⟨Z512,Z2241,(R Z4045 u27 27),Z512⟩,⟨(R u82 Z1009 82),(R u124 Z2693 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1337,(R u127 Z3151 127),Z1337,Z1337⟩,⟨(R u115 Z1780 115),Z3800,(R u115 Z1780 115),(R u115 Z1780 115)⟩⟩,⟨⟨Z650,Z2311,(R Z4072 u32 32),Z650⟩,⟨(R u82 Z1103 82),Z2753,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u124 Z1430 124),Z3222,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u98 Z1948 98),Z3875,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2112 u97 97),(R Z3986 u29 29),(R u65 Z130 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2377 u112 112),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1211,Z2947,Z1211,Z1211⟩,⟨Z1528,Z3467,Z1528,Z1528⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2203,(R (R Z4030 u23 23) u120 120),(R (R Z351 u79 79) u103 103)⟩,⟨Z951,(R u98 (R u82 Z2587 82) 98),Z951,Z951⟩,⟨Z1282,Z3016,Z1282,Z1282⟩,⟨Z1652,Z3721,Z1652,Z1652⟩⟩,⟨⟨Z548,(R u124 Z2265 124),(R (R Z4050 u29 29) u32 32),Z548⟩,⟨Z1052,(R (R Z2726 u55 55) u61 61),Z1052,Z1052⟩,⟨Z1381,(R u127 Z3161 127),Z1381,Z1381⟩,⟨(R u98 Z1827 98),Z3827,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨(R Z666 u79 79),Z2323,(R Z4078 u32 32),(R Z666 u79 79)⟩,⟨(R u82 Z1113 82),Z2788,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u124 Z1438 124),Z3226,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R (R Z1979 u47 47) u55 55),(R Z3900 u23 23),(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2020,(R Z3914 u120 120),(R u65 Z25 65)⟩,⟨Z713,Z2329,(R Z4136 u112 112),Z713⟩,⟨Z1162,(R u127 Z2847 127),Z1162,Z1162⟩,⟨Z1490,(R u127 Z3255 127),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2154 98),(R Z4010 u120 120),(R u65 Z233 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2456 u47 47) u64 64),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1225,(R Z2961 u123 123),Z1225,Z1225⟩,⟨Z1534,Z3601,Z1534,Z1534⟩⟩,⟨⟨(R u65 Z443 65),(R Z2217 u123 123),(R Z4036 u27 27),(R u65 Z443 65)⟩,⟨(R u115 Z963 115),(R (R u115 Z2644 115) u123 123),(R u115 Z963 115),(R u115 Z963 115)⟩,⟨(R u82 Z1316 82),(R u124 Z3112 124),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3756,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z592,(R (R Z2299 u47 47) u61 61),(R Z4060 u29 29),Z592⟩,⟨Z1065,Z2743,Z1065,Z1065⟩,⟨Z1421,Z3194,Z1421,Z1421⟩,⟨Z1866,Z3833,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z2062 u103 103) u112 112) u120 120),(R Z3943 u23 23),(R u65 Z31 65)⟩,⟨(R u31 (R u15 Z738 15) 31),Z2343,(R u31 (R u15 Z738 15) 31),(R u31 (R u15 Z738 15) 31)⟩,⟨(R Z1180 u95 95),(R (R Z2883 u55 55) u64 64),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z1497 u95 95),(R u127 Z3294 127),(R Z1497 u95 95),(R Z1497 u95 95)⟩⟩,⟨⟨Z244,(R (R Z2191 u47 47) u59 59),(R (R Z4019 u23 23) u32 32),Z244⟩,⟨(R u82 Z906 82),Z2488,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1264,(R u124 Z2992 124),Z1264,Z1264⟩,⟨Z1540,Z3680,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z452 65),Z2223,(R (R Z4041 u27 27) u112 112),(R u65 Z452 65)⟩,⟨(R u82 Z998 82),(R (R Z2671 u51 51) u60 60),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u82 Z1325 82),(R u124 (R Z3119 u123 123) 124),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1740 98),Z3762,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z617,Z2306,(R Z4068 u32 32),Z617⟩,⟨Z1074,Z2750,Z1074,Z1074⟩,⟨(R u124 Z1427 124),(R (R Z3200 u61 61) u64 64),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u98 Z1936 98),Z3868,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2096,(R Z3982 u23 23),(R u65 Z127 65)⟩,⟨Z817,Z2374,Z817,Z817⟩,⟨Z1201,(R (R Z2935 u59 59) u61 61),Z1201,Z1201⟩,⟨Z1520,Z3339,Z1520,Z1520⟩⟩,⟨⟨Z332,Z2197,(R (R Z4025 u23 23) u112 112),Z332⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 (R u82 Z2577 82) 98),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1274,Z2998,Z1274,Z1274⟩,⟨Z1643,Z3716,Z1643,Z1643⟩⟩,⟨⟨(R u15 Z519 15),(R u124 Z2252 124),(R (R Z4046 u27 27) u120 120),(R u15 Z519 15)⟩,⟨(R u82 Z1011 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1369,(R u127 Z3152 127),Z1369,Z1369⟩,⟨(R u115 Z1792 115),Z3801,(R u115 Z1792 115),(R u115 Z1792 115)⟩⟩,⟨⟨Z652,Z2313,(R Z4074 u32 32),Z652⟩,⟨(R u82 Z1107 82),Z2755,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u124 Z1433 124),Z3223,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u98 Z1949 98),Z3877,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z2114 u97 97),(R Z3988 u32 32),(R Z190 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2378 u112 112),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1213,Z2948,Z1213,Z1213⟩,⟨Z1529,Z3489,Z1529,Z1529⟩⟩,⟨⟨Z353,Z2205,(R Z4031 u23 23),Z353⟩,⟨(R u115 Z952 115),(R u115 Z2623 115),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1285,(R u124 Z3108 124),Z1285,Z1285⟩,⟨(R Z1654 u95 95),Z3733,(R Z1654 u95 95),(R Z1654 u95 95)⟩⟩,⟨⟨Z554,(R u124 Z2269 124),(R (R Z4053 u29 29) u103 103),Z554⟩,⟨Z1057,Z2729,Z1057,Z1057⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 Z3162 127),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1828 98),Z3829,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z671,Z2325,(R Z4107 u103 103),Z671⟩,⟨(R u82 Z1115 82),Z2789,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u124 Z1439 124),Z3227,(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R (R Z1982 u47 47) u55 55),(R Z3901 u27 27),(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2021,(R Z3922 u23 23),(R u65 Z26 65)⟩,⟨Z716,Z2332,(R Z4158 u120 120),Z716⟩,⟨(R Z1176 u95 95),(R u127 (R u115 Z2850 115) 127),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z1494 u95 95),(R u127 Z3260 127),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2157 98),Z4016,(R u65 Z237 65)⟩,⟨(R u82 Z901 82),(R (R (R Z2458 u16 16) u47 47) u64 64),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R Z1231 u120 120),(R Z2964 u123 123),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1535,Z3603,Z1535,Z1535⟩⟩,⟨⟨(R u65 Z446 65),(R Z2219 u123 123),(R (R Z4038 u27 27) u103 103),(R u65 Z446 65)⟩,⟨Z964,(R (R u115 Z2645 115) u123 123),Z964,Z964⟩,⟨(R u82 Z1319 82),(R u124 Z3115 124),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1735 98),Z3758,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z598,(R (R Z2300 u47 47) u61 61),(R (R Z4061 u29 29) u120 120),Z598⟩,⟨Z1069,Z2744,Z1069,Z1069⟩,⟨(R u124 Z1424 124),Z3197,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z1898,Z3837,Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2064,(R Z3944 u27 27),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u31 (R u15 Z741 15) 31),Z2345,(R u31 (R u15 Z741 15) 31),(R u31 (R u15 Z741 15) 31)⟩,⟨(R Z1181 u95 95),(R (R Z2884 u55 55) u64 64),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z1499 u95 95),(R u127 (R u124 Z3297 124) 127),(R Z1499 u95 95),(R Z1499 u95 95)⟩⟩,⟨⟨Z300,(R (R Z2193 u47 47) u59 59),(R (R Z4022 u23 23) u103 103),Z300⟩,⟨(R u82 Z907 82),(R u115 Z2525 115),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1265,(R u124 Z2994 124),Z1265,Z1265⟩,⟨Z1541,Z3682,Z1541,Z1541⟩⟩,⟨⟨Z455,Z2230,(R Z4042 u27 27),Z455⟩,⟨(R u82 Z1000 82),(R u124 (R u115 Z2681 115) 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),(R u124 (R Z3120 u123 123) 124),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3763,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z618,Z2307,(R Z4069 u32 32),Z618⟩,⟨(R u18 Z1087 18),Z2751,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1428,(R (R Z3201 u61 61) u64 64),Z1428,Z1428⟩,⟨(R u98 Z1937 98),Z3873,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2102,(R Z3983 u27 27),(R u65 Z128 65)⟩,⟨Z820,Z2375,Z820,Z820⟩,⟨(R (R Z1203 u23 23) u32 32),Z2945,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R (R Z1521 u29 29) u32 32),Z3399,(R (R Z1521 u29 29) u32 32),(R (R Z1521 u29 29) u32 32)⟩⟩,⟨⟨(R Z347 u79 79),Z2198,(R Z4027 u23 23),(R Z347 u79 79)⟩,⟨Z948,(R u98 (R u82 Z2583 82) 98),Z948,Z948⟩,⟨Z1277,(R u124 Z3003 124),Z1277,Z1277⟩,⟨Z1646,Z3718,Z1646,Z1646⟩⟩,⟨⟨Z541,(R u124 Z2257 124),(R Z4047 u27 27),Z541⟩,⟨Z1023,(R (R Z2722 u55 55) u61 61),Z1023,Z1023⟩,⟨Z1370,(R u127 Z3153 127),Z1370,Z1370⟩,⟨(R (R Z1794 u97 97) u103 103),Z3806,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨Z654,Z2315,(R (R Z4075 u32 32) u120 120),Z654⟩,⟨(R u82 Z1108 82),Z2768,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u124 Z1436 124),Z3224,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u98 Z1950 98),Z3878,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u98 Z2145 98),(R Z3994 u103 103),(R u65 Z221 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2379 u112 112),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1214,Z2958,Z1214,Z1214⟩,⟨Z1530,Z3491,Z1530,Z1530⟩⟩,⟨⟨(R Z377 u16 16),Z2207,(R Z4033 u23 23),(R Z377 u16 16)⟩,⟨Z960,(R u115 Z2630 115),Z960,Z960⟩,⟨Z1286,(R u124 Z3109 124),Z1286,Z1286⟩,⟨(R Z1655 u95 95),Z3735,(R Z1655 u95 95),(R Z1655 u95 95)⟩⟩,⟨⟨Z558,(R Z2271 u112 112),(R Z4055 u29 29),Z558⟩,⟨Z1058,Z2730,Z1058,Z1058⟩,⟨(R (R Z1390 u95 95) u123 123),(R u127 Z3163 127),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1836 98),Z3830,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩,⟨⟨Z701,Z2326,(R Z4109 u103 103),Z701⟩,⟨(R u82 Z1120 82),(R Z2802 u120 120),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1441,(R u127 Z3250 127),Z1441,Z1441⟩,⟨(R (R Z1983 u47 47) u55 55),(R Z3902 u29 29),(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2031,(R Z3923 u27 27),(R u65 Z28 65)⟩,⟨Z722,Z2333,Z722,Z722⟩,⟨(R Z1177 u95 95),(R (R Z2880 u55 55) u64 64),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z1495 u95 95),(R u127 (R (R Z3263 u95 95) u123 123) 127),(R Z1495 u95 95),(R Z1495 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z2160 98),(R (R Z4017 u23 23) u27 27),(R u65 Z238 65)⟩,⟨(R u82 Z902 82),(R (R (R Z2459 u16 16) u47 47) u64 64),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1235,Z2965,Z1235,Z1235⟩,⟨Z1536,Z3620,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z449 65),(R Z2220 u123 123),(R Z4039 u27 27),(R u65 Z449 65)⟩,⟨(R u18 Z983 18),(R (R u115 Z2646 115) u123 123),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u82 Z1322 82),(R u124 Z3117 124),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1737 98),Z3759,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨Z604,(R (R Z2302 u47 47) u61 61),(R Z4064 u29 29),Z604⟩,⟨Z1070,Z2747,Z1070,Z1070⟩,⟨Z1425,(R (R Z3198 u61 61) u64 64),Z1425,Z1425⟩,⟨(R (R Z1900 u97 97) u103 103),Z3854,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2076,(R Z3945 u29 29),(R u65 Z125 65)⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z2362,(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨Z1182,Z2912,Z1182,Z1182⟩,⟨Z1500,Z3328,Z1500,Z1500⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z2195 u47 47) u59 59),(R Z4023 u23 23),(R u15 Z309 15)⟩,⟨(R u82 Z910 82),(R Z2539 u97 97),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1268,(R u124 Z2995 124),Z1268,Z1268⟩,⟨Z1546,Z3683,Z1546,Z1546⟩⟩,⟨⟨(R Z510 u66 66),Z2236,(R Z4043 u27 27),(R Z510 u66 66)⟩,⟨(R u82 Z1007 82),(R u124 (R u115 Z2682 115) 124),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R u124 (R Z3122 u123 123) 124),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨Z1746,Z3764,Z1746,Z1746⟩⟩,⟨⟨(R u15 Z622 15),Z2309,(R (R Z4070 u32 32) u112 112),(R u15 Z622 15)⟩,⟨(R u18 Z1093 18),Z2752,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R u124 Z1429 124),Z3220,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u98 Z1942 98),Z3874,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2106,(R Z3984 u27 27),(R u65 Z129 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R Z2376 u112 112),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1210,Z2946,Z1210,Z1210⟩,⟨Z1527,Z3464,Z1527,Z1527⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z2201,(R Z4029 u23 23),(R (R Z350 u79 79) u103 103)⟩,⟨(R u115 Z950 115),(R u98 (R u82 Z2586 82) 98),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1280,(R u124 Z3004 124),Z1280,Z1280⟩,⟨Z1649,Z3719,Z1649,Z1649⟩⟩,⟨⟨Z546,(R u124 Z2259 124),(R Z4049 u27 27),Z546⟩,⟨Z1051,(R (R Z2724 u55 55) u61 61),Z1051,Z1051⟩,⟨Z1375,(R u127 Z3154 127),Z1375,Z1375⟩,⟨Z1799,Z3826,Z1799,Z1799⟩⟩,⟨⟨Z664,Z2317,(R Z4076 u32 32),Z664⟩,⟨(R u82 Z1109 82),Z2787,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1437,Z3225,Z1437,Z1437⟩,⟨Z1955,Z3881,Z1955,Z1955⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),(R u98 Z2148 98),Z3998,(R u65 Z231 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u127 Z2420 127),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1216,(R Z2959 u123 123),Z1216,Z1216⟩,⟨Z1532,Z3496,Z1532,Z1532⟩⟩,⟨⟨Z403,Z2209,(R (R Z4034 u27 27) u29 29),Z403⟩,⟨(R u115 Z961 115),(R (R u115 Z2641 115) u123 123),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1288,(R u124 Z3110 124),Z1288,Z1288⟩,⟨(R Z1656 u95 95),Z3738,(R Z1656 u95 95),(R Z1656 u95 95)⟩⟩,⟨⟨(R Z559 u79 79),Z2276,(R (R Z4056 u29 29) u112 112),(R Z559 u79 79)⟩,⟨Z1063,Z2731,Z1063,Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),(R u127 Z3165 127),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1839 98),Z3831,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨Z704,Z2327,(R (R Z4110 u103 103) u120 120),Z704⟩,⟨Z1156,(R Z2805 u120 120),Z1156,Z1156⟩,⟨Z1478,(R u127 Z3251 127),Z1478,Z1478⟩,⟨(R (R Z1984 u47 47) u55 55),(R Z3903 u32 32),(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872411 ok1872411)
