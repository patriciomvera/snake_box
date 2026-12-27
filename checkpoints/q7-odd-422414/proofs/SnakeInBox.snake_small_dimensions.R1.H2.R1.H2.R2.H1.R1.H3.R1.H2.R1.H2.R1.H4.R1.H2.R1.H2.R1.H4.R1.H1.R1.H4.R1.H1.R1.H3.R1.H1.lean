import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s1240926 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7315365933) (lf 1089990970819895442) (lf 8255135803)) (node (lf 10134659219) (lf 101167352037526) (lf 123709622395033) (lf 3391803)) (node (lf 50031738724379) (lf 106115557138589) (lf 53332555800657) (lf 3309941)) (node (lf 53330676293661) (lf 6107537483) (lf 111830139851395719213367346) (lf 1490998))) (node (node (lf 13355901063) (lf 4362477585) (lf 14832803989) (lf 1007711)) (node (lf 47830836387863) (lf 106115288719513) (lf 121510733439179) (lf 3211591)) (node (lf 6862900449933387776138) (lf 4228341791) (lf 942179) (lf 3506557)) (node (lf 106113677893785) (lf 14832771277) (lf 13724918087124272185396) (lf 136351925076026))) (node (node (lf 5033517067) (lf 133602945163411) (lf 119311441649815) (lf 3187075)) (node (lf 118209782145171) (lf 32439015923739) (lf 53332555767837) (lf 3490139)) (node (lf 8117288054694580748428) (lf 696397) (lf 16644907176) (lf 117657408552976)) (node (lf 12081004712) (lf 5436448785) (lf 8121147447) (lf 138555109113976))) (node (node (lf 9731956871) (lf 12685090997) (lf 66526963769369) (lf 3408159)) (node (lf 119309428007063) (lf 68723570860061) (lf 123709890928797) (lf 3441003)) (node (lf 87971601760398) (lf 5436416071) (lf 139104127393965) (lf 136349643374616)) (node (lf 11879653513) (lf 50033618214931) (lf 136905641107641) (lf 11879653513)))) (node (node (node (lf 9799024774) (lf 15906218155) (lf 6241853525) (lf 114852675792889672658288700)) (node (lf 14161207443) (lf 35737953558553) (lf 9150562459341049888920) (lf 3350935)) (node (lf 102815008792731) (lf 139101174472861) (lf 106390194929471084095537184) (lf 3424633)) (node (lf 53330676293649) (lf 120410282221707) (lf 16376553682) (lf 1785946))) (node (node (lf 13745036271623) (lf 105564995944592) (lf 52232775721031) (lf 778303)) (node (lf 47832447049751) (lf 136901614297241) (lf 120960977617098) (lf 3342675)) (node (lf 1286173) (lf 96718788228421268288241696) (lf 1612353544764801094) (lf 3408255)) (node (lf 123708011454621) (lf 8707854109071898132620) (lf 136905641320661) (lf 136352327729216))) (node (node (lf 11476787339) (lf 1089973376486105234) (lf 118761685926038) (lf 3416479)) (node (lf 118209782145159) (lf 94905178124557991190806554) (lf 68725718556701) (lf 3408225)) (node (lf 18144022454295) (lf 1745101) (lf 6644391979) (lf 136349106503696)) (node (lf 100616656707719) (lf 15101206733) (lf 974935) (lf 100616656707719))) (node (node (lf 711647915559436422) (lf 1499191) (lf 136903762043093) (lf 3178789)) (node (lf 6789122479188201341064) (lf 68723839311901) (lf 139103053717661) (lf 3408241)) (node (lf 35736342749213) (lf 7047028745) (lf 7315726385) (lf 102265050841116)) (node (lf 1400875) (lf 12470512453668838203410) (lf 136905573990584) (lf 1400875)))) (node (node (node (lf 4764917767) (lf 12684992653) (lf 14564368595) (lf 139104597409980)) (node (lf 15944596496403) (lf 66524816023605) (lf 51133398278219) (lf 3473729)) (node (lf 120407060603019) (lf 9298023808194401697948) (lf 123709890961617) (lf 3539321)) (node (lf 123705863954589) (lf 5436448843) (lf 2007157) (lf 2064508))) (node (node (lf 110511187370119) (lf 63225878470707) (lf 52232641470487) (lf 8658067553)) (node (lf 87421443301511) (lf 106115288604825) (lf 120410617757850) (lf 3473751)) (node (lf 85837127663781805736280084) (lf 106115557171377) (lf 1908841) (lf 3539327)) (node (lf 123708011454609) (lf 1712327) (lf 139104933028021) (lf 133055269191766))) (node (node (lf 13624500363) (lf 4094107701) (lf 53332287348821) (lf 3547567)) (node (lf 1253401) (lf 103366643826858) (lf 139103322218715) (lf 3514795)) (node (lf 86441664369572614550765582) (lf 5839052807) (lf 1630370141894688810) (lf 1245208)) (node (lf 3288670247) (lf 15101206673) (lf 66528306077785) (lf 3288670247))) (node (node (lf 97316511015053) (lf 93696104730988573316399126) (lf 123709622509721) (lf 3162411)) (node (lf 7969822190145161560200) (lf 106115557187765) (lf 9298167940976408625308) (lf 3506545)) (node (lf 53328528793625) (lf 13490512009) (lf 1657395038865129520) (lf 136349911810076)) (node (lf 12483657899) (lf 133605361361107) (lf 1024123) (lf 12483657899)))) (node (node (node (lf 10134610055) (lf 1450033) (lf 14832836821) (lf 1056887)) (node (lf 1237015) (lf 66524279021593) (lf 104576584825608357357961242) (lf 3195205)) (node (lf 102815008776331) (lf 4362592315) (lf 123709823844560) (lf 3391869)) (node (lf 106113677910161) (lf 7315628109) (lf 68727329415253) (lf 136351656640566))) (node (node (lf 900812294652559497) (lf 102816619602099) (lf 103367511432038939215052822) (lf 8658034753)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 68725987057755) (lf 3359067)) (node (lf 103914386186389) (lf 106115490054320) (lf 8121032777) (lf 1179664)) (node (lf 160532187676712) (lf 1630351) (lf 1135043461982617780) (lf 138553095848026))) (node (node (lf 1215980696489771014) (lf 12416622771) (lf 66526426882073) (lf 3522841)) (node (lf 84628054252200188107194376) (lf 1548349) (lf 139103053766861) (lf 3424615)) (node (lf 87421577519247) (lf 118210990497927) (lf 892973) (lf 117657945423896)) (node (lf 11879653543) (lf 50033618231379) (lf 113643749955258445950943288) (lf 11879653543))) (node (node (lf 7674638256168252850312) (lf 100617327796375) (lf 136904298930389) (lf 3408183)) (node (lf 32437539397651) (lf 139100906021045) (lf 6376087639) (lf 3424627)) (node (lf 35736342732825) (lf 14564270217) (lf 67627817787475) (lf 123155906297886)) (node (lf 3288703019) (lf 133605092909203) (lf 8255332443) (lf 3288703019))))) (node (node (node (node (lf 1138823) (lf 11879686315) (lf 1744981) (lf 2072701)) (node (lf 10403094675) (lf 100617260679318) (lf 136904298930329) (lf 3440955)) (node (lf 50031738740763) (lf 139101174472885) (lf 53332555735073) (lf 3342709)) (node (lf 35736342700049) (lf 6107521035) (lf 111830139851395719213236274) (lf 1523770))) (node (node (lf 13356032135) (lf 106114751766673) (lf 1761367) (lf 1007679)) (node (lf 30238247673863) (lf 136902151184567) (lf 121510733439131) (lf 3342663)) (node (lf 8043492070650799079562) (lf 4228309023) (lf 7047241799) (lf 3539325)) (node (lf 123705863938201) (lf 15906513101) (lf 13724936101522781667380) (lf 138550948364346))) (node (node (lf 9597722763) (lf 133603213598867) (lf 118211661586583) (lf 3293443)) (node (lf 100615985488007) (lf 94905178124558541550665754) (lf 68725987057741) (lf 3539291)) (node (lf 8117414157133615939724) (lf 178126521466952) (lf 15638003880) (lf 119856431841296)) (node (lf 1368103) (lf 6510223433) (lf 974963) (lf 1368103))) (node (node (lf 10671497359) (lf 16443187381) (lf 66526426767385) (lf 3440927)) (node (lf 119307817394325) (lf 35738221977629) (lf 139103322218701) (lf 3457387)) (node (lf 87421510402190) (lf 5973286983) (lf 16913375436) (lf 138548666662936)) (node (lf 15637815465) (lf 63227757748243) (lf 136904835801273) (lf 15637815465)))) (node (node (node (lf 1105927) (lf 12685025453) (lf 7852466261) (lf 114852675792889672121417788)) (node (lf 12013756563) (lf 66524816023607) (lf 9150593986187708924056) (lf 3375425)) (node (lf 120407194837147) (lf 139100905971869) (lf 106390194929471084095471648) (lf 3449251)) (node (lf 88521357631641) (lf 14698504331) (lf 16376553650) (lf 1835104))) (node (node (lf 22541666230281) (lf 105564995911824) (lf 52232775720983) (lf 14093889000144529768510)) (node (lf 87421443301523) (lf 106115288703129) (lf 990912328639266970) (lf 3359063)) (node (lf 51131384569877) (lf 96718788228421268288176160) (lf 1612353544764801062) (lf 3441023)) (node (lf 106113677861009) (lf 14027415751) (lf 136905641320629) (lf 138551351017536))) (node (node (lf 13624270987) (lf 1482805) (lf 118761685827734) (lf 3449251)) (node (lf 6715326495144419672198) (lf 103916399648923) (lf 68725718491165) (lf 3440993)) (node (lf 86440483642843358226989070) (lf 14228750536) (lf 1630370142565974090) (lf 138548129792016)) (node (lf 12215189671) (lf 14027432081) (lf 974903) (lf 12215189671))) (node (node (lf 1187857) (lf 93696104730989123407855638) (lf 119311441764505) (lf 3260709)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 139103053652125) (lf 3441009)) (node (lf 53328528793629) (lf 14027399367) (lf 7315529777) (lf 105563585773596)) (node (lf 3959775243) (lf 120410953392339) (lf 136904768684216) (lf 3959775243)))) (node (node (node (lf 4765048839) (lf 15906349229) (lf 14832804051) (lf 139104597278908)) (node (lf 46731190542357) (lf 66524279119897) (lf 51133398278171) (lf 3522881)) (node (lf 120409073885339) (lf 9298023808194401632412) (lf 123709890961569) (lf 3187075)) (node (lf 88521357598865) (lf 6241755211) (lf 68727597867123) (lf 102266795671606))) (node (node (lf 92919001391241) (lf 63225610002451) (lf 103367511432038939215151174) (lf 8658067521)) (node (lf 100615985504407) (lf 136902151184553) (lf 1810525) (lf 3490135)) (node (lf 88521223397517) (lf 106115557171361) (lf 991337) (lf 83572547584016)) (node (lf 7084274890716363292816) (lf 1663175) (lf 1135043461982863540) (lf 136353804124246))) (node (node (lf 918820095555379338) (lf 7852204085) (lf 53332287348809) (lf 3383707)) (node (lf 84628054144109948558278664) (lf 103366643826842) (lf 123709890977949) (lf 3539297)) (node (lf 88521357615255) (lf 1468220762355195910) (lf 1941613) (lf 100065759117336)) (node (lf 3825541159) (lf 123709085556881) (lf 66528305946681) (lf 3825541159))) (node (node (lf 97316511015049) (lf 101717107957927) (lf 136903762043081) (lf 3162419)) (node (lf 1269787) (lf 106115557187757) (lf 6510338139) (lf 3539313)) (node (lf 53328528793617) (lf 14564335817) (lf 1657395038864932912) (lf 138548935098396)) (node (lf 11544125578) (lf 120410819158163) (lf 8389615707) (lf 11544125578)))) (node (node (node (lf 11208351879) (lf 4362477613) (lf 16443449557) (lf 1056863)) (node (lf 30238247673875) (lf 106115288719541) (lf 104576584825608357357895706) (lf 3293509)) (node (lf 120407194820747) (lf 4362592311) (lf 123709823844512) (lf 3416479)) (node (lf 123705863954577) (lf 14027432139) (lf 68727329415221) (lf 138550679928886))) (node (node (lf 1138699) (lf 133602945179827) (lf 103367511432038389123694614) (lf 1056865)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 53332555816989) (lf 3391835)) (node (lf 121508719763613) (lf 106115490054304) (lf 8121032745) (lf 100065222246416)) (node (lf 1417385) (lf 114362766901390) (lf 8121147507) (lf 136354475212896))) (node (node (lf 87420906365067) (lf 12685058227) (lf 66526963769429) (lf 3391773)) (node (lf 88520954929289) (lf 35738222026781) (lf 121510733389981) (lf 3457383)) (node (lf 720663361889681550) (lf 14430036103) (lf 8389500973) (lf 119856968712216)) (node (lf 12416524455) (lf 63227757764691) (lf 113643749955258445950812216) (lf 12416524455))) (node (node (lf 5570224147) (lf 828762948696850582) (lf 123709622493337) (lf 3506487)) (node (lf 50029725442067) (lf 103916399599773) (lf 6376087583) (lf 3506547)) (node (lf 53328528777241) (lf 15638012041) (lf 64329148555315) (lf 133051511095326)) (node (lf 4094009387) (lf 133605361344659) (lf 8255332411) (lf 4094009387))))) (node (node (node (node (lf 1204359) (lf 12684992683) (lf 6241820755) (lf 114852675792889672658419804)) (node (lf 10403111059) (lf 1515577) (lf 136903761928345) (lf 3522875)) (node (lf 87421711769747) (lf 106115557073053) (lf 53332287299617) (lf 3375481)) (node (lf 53328528744465) (lf 1486237360156401674) (lf 111830139851395168316571698) (lf 1572928))) (node (node (lf 7305658333200028598407) (lf 106114751733905) (lf 52232775721043) (lf 974943)) (node (lf 47832447000599) (lf 101717107875993) (lf 121510733373595) (lf 3162443)) (node (lf 8043618171440365453450) (lf 1581121) (lf 7047012391) (lf 3359103)) (node (lf 106113677893777) (lf 15906611405) (lf 13724936103172250435636) (lf 123158187999296))) (node (node (lf 11476770955) (lf 837769598330101906) (lf 118761685926086) (lf 3326211)) (node (lf 118208171532423) (lf 94905178124558541550600218) (lf 53332555702301) (lf 3318163)) (node (lf 8117414155484147122316) (lf 1679561) (lf 7315677259) (lf 123154966773776)) (node (lf 3691323431) (lf 5436416017) (lf 7986896983) (lf 3691323431))) (node (node (lf 10671480971) (lf 12685058197) (lf 103972048106303450790821912) (lf 3490079)) (node (lf 119309428072601) (lf 35738221912093) (lf 123709890863261) (lf 3285391)) (node (lf 1318945) (lf 5973352521) (lf 15906472108) (lf 1277980)) (node (lf 12416524425) (lf 63228026183699) (lf 136905574121688) (lf 12416524425)))) (node (node (node (lf 1543626759) (lf 11879686285) (lf 7852499029) (lf 139104664395965)) (node (lf 14161240211) (lf 66524279136297) (lf 1794139) (lf 3408193)) (node (lf 120407060603027) (lf 139100905906333) (lf 106390194929471083827036192) (lf 3473785)) (node (lf 88521357631633) (lf 119860459298954) (lf 134156727763122) (lf 1982578))) (node (node (lf 40133852274697) (lf 1466419) (lf 48934106488855) (lf 8658067577)) (node (lf 100615582834835) (lf 136902151184565) (lf 120960977617050) (lf 3408215)) (node (lf 85835946946058649289785356) (lf 96718788228421268019740704) (lf 1612353544764571686) (lf 3473791)) (node (lf 123705863905425) (lf 1712331) (lf 139104664576213) (lf 119861129461846))) (node (node (lf 11476885643) (lf 4094074931) (lf 118211594469526) (lf 3482023)) (node (lf 7895918115861830975622) (lf 103916399583387) (lf 123709890978005) (lf 3473761)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 1630370142565974058) (lf 85772107743256)) (node (lf 11275657350) (lf 15101206729) (lf 7986667575) (lf 11275657350))) (node (node (lf 26939175837705) (lf 93696104703966975552176150) (lf 123709622509769) (lf 3309861)) (node (lf 7969822190145161576596) (lf 68723570745373) (lf 8265136760400524181660) (lf 3457393)) (node (lf 18144022437905) (lf 14564270279) (lf 7047094321) (lf 117658213859356)) (node (lf 1342104577746755594) (lf 133605092925651) (lf 1121530463204868280) (lf 1342104577746755594)))) (node (node (node (lf 9597689991) (lf 15906218125) (lf 16443416787) (lf 139104060407996)) (node (lf 954862087250813074) (lf 66524816023593) (lf 51133398212635) (lf 3547567)) (node (lf 102815008776339) (lf 9298010295745849426076) (lf 123709890896033) (lf 3219847)) (node (lf 106113677910169) (lf 7315497035) (lf 66528306159701) (lf 117659958689846))) (node (node (lf 756688309946753158) (lf 11289668611578937106450) (lf 103367511432038939215151126) (lf 1056889)) (node (lf 118208171548823) (lf 136902151184537) (lf 53332555817045) (lf 3539287)) (node (lf 103914654638235) (lf 106115557105825) (lf 860233) (lf 85771570872336)) (node (lf 8264866511433774596240) (lf 13624729743) (lf 1117027414004367540) (lf 138552827412566))) (node (node (lf 1171471) (lf 7852236853) (lf 66526963769431) (lf 3326223)) (node (lf 84628054252200188107210772) (lf 103366643761306) (lf 139103053766869) (lf 3359079)) (node (lf 88521357615247) (lf 14430052551) (lf 1024109) (lf 102264782405656)) (node (lf 3825606697) (lf 1008921229187940496) (lf 66527500640313) (lf 3825606697))) (node (node (lf 7674566190327676371080) (lf 101717107957911) (lf 119311441666201) (lf 3326259)) (node (lf 32437673631771) (lf 106115557187741) (lf 6510338135) (lf 3359091)) (node (lf 53330676293663) (lf 15638077641) (lf 1657395038596497456) (lf 1294366)) (node (lf 12483649674) (lf 133605361377491) (lf 8389615675) (lf 12483649674)))) (node (node (node (lf 13355835527) (lf 4362477609) (lf 14564368533) (lf 1056831)) (node (lf 47830433718291) (lf 136901614297269) (lf 104576584816600607743361050) (lf 3342661)) (node (lf 120409073901723) (lf 4362592287) (lf 123709823778976) (lf 3441021)) (node (lf 123708011454623) (lf 14832738507) (lf 68727597867093) (lf 123157785346106))) (node (node (lf 2885804043) (lf 102816619585683) (lf 119311441748167) (lf 1056833)) (node (lf 100615985488019) (lf 9150449853405299277976) (lf 68725718605853) (lf 3440987)) (node (lf 121508719730837) (lf 106115489988768) (lf 136904835670185) (lf 102264245534736)) (node (lf 1482921) (lf 1712209) (lf 991351) (lf 136355683172466))) (node (node (lf 9731956875) (lf 12148170901) (lf 66526426865689) (lf 3522845)) (node (lf 101715631349911) (lf 68723839311931) (lf 139103053766813) (lf 3359083)) (node (lf 87971601793174) (lf 117661167575174) (lf 8389501005) (lf 123155503644696)) (node (lf 15637749927) (lf 63228026200147) (lf 113643749955258445145505848) (lf 15637749927))) (node (node (lf 3422773267) (lf 101167352135846) (lf 136903762026649) (lf 3522871)) (node (lf 32437539397643) (lf 139100906021037) (lf 6376054815) (lf 3539315)) (node (lf 35736342732817) (lf 8560262142083443769480) (lf 64329148424243) (lf 136350046027806)) (node (lf 4094042157) (lf 981902380739747986) (lf 1007707) (lf 4094042157))))) (node (node (node (node (lf 1204363) (lf 11611234445) (lf 7852433491) (lf 114852675792889672658419772)) (node (lf 12013723795) (lf 31339772813337) (lf 8265118743802991411352) (lf 3277117)) (node (lf 87421711769739) (lf 139101174472877) (lf 106390194929471084095537232) (lf 3408249)) (node (lf 53330676293657) (lf 14698520779) (lf 134706483585203) (lf 1753174))) (node (node (lf 1122313) (lf 97318323159184) (lf 48934106587207) (lf 974911)) (node (lf 47830836371475) (lf 136901614297257) (lf 120410684874907) (lf 3162451)) (node (lf 8043618172539877081226) (lf 35738221944865) (lf 6644359207) (lf 3383707)) (node (lf 123705863938193) (lf 14832738445) (lf 139104933028083) (lf 133053792796736))) (node (node (lf 10403045515) (lf 1089971177462849682) (lf 972895731106496662) (lf 3350935)) (node (lf 118209782210711) (lf 94905178115550791936065562) (lf 68725987057693) (lf 3375457)) (node (lf 1302559) (lf 1745097) (lf 7315677227) (lf 133050571571216)) (node (lf 3691307015) (lf 6510223377) (lf 7986896951) (lf 3691307015))) (node (node (lf 10671480967) (lf 16443220149) (lf 123709622509781) (lf 3522847)) (node (lf 119309428007049) (lf 68723839311917) (lf 139103322218653) (lf 3375473)) (node (lf 18144022470681) (lf 7047159881) (lf 7315726417) (lf 100066027552796)) (node (lf 15637881001) (lf 12470404365078758055954) (lf 136905574121656) (lf 15637881001)))) (node (node (node (lf 4764852231) (lf 15906250925) (lf 7852433429) (lf 139104597410012)) (node (lf 14161436819) (lf 66524279136281) (lf 52233044189259) (lf 3440961)) (node (lf 102814874558603) (lf 7084401006900703232156) (lf 106390194929469984315408416) (lf 3506553)) (node (lf 106113677910173) (lf 1679437) (lf 16309174450) (lf 2031736))) (node (node (lf 110510650499207) (lf 63225610018867) (lf 52232641470535) (lf 1056893)) (node (lf 118207768879251) (lf 136901614280857) (lf 120960977551514) (lf 3424599)) (node (lf 85837127537679366701088780) (lf 96718788228420168508112928) (lf 1612353544361918502) (lf 3506559)) (node (lf 123708011454617) (lf 14027415695) (lf 139104933028053) (lf 123159664394326))) (node (node (lf 13624369291) (lf 7852171315) (lf 1777753) (lf 3514795)) (node (lf 7896026202252887867526) (lf 102816351084699) (lf 123709890977997) (lf 3490145)) (node (lf 86441664369572614550798350) (lf 5839069255) (lf 1630370142565777450) (lf 86871619387416)) (node (lf 1384489) (lf 14027399313) (lf 2039929) (lf 1384489))) (node (node (lf 44531361882121) (lf 93696104730989123407757334) (lf 136904298930391) (lf 3326245)) (node (lf 7969822190145161576584) (lf 95507501207548606221221916) (lf 9298154428528259072156) (lf 3482023)) (node (lf 35736342749209) (lf 15638012103) (lf 1657395038865129552) (lf 133051376877596)) (node (lf 102815948431499) (lf 118211795902611) (lf 8389615731) (lf 102815948431499)))) (node (node (node (lf 13355786375) (lf 8707709976289488486540) (lf 14295916693) (lf 1056891)) (node (lf 954862087519248530) (lf 66524816023577) (lf 104576584825608357357961290) (lf 3178821)) (node (lf 120407194820755) (lf 9298023808193998979228) (lf 123709622460577) (lf 3375485)) (node (lf 123705863954585) (lf 6241787981) (lf 66528306159669) (lf 133053121708086))) (node (node (lf 900812294652502150) (lf 11289920813158069854226) (lf 103367511405016791359471638) (lf 8658034785)) (node (lf 100615582834823) (lf 136901614182553) (lf 53332555817037) (lf 3211609)) (node (lf 121506840682651) (lf 106115288670369) (lf 860201) (lf 86871082516496)) (node (lf 8265006124671490523280) (lf 1663119) (lf 1135041812513849524) (lf 133055537627226))) (node (node (lf 17043571204107) (lf 7852171285) (lf 53332287348761) (lf 3424537)) (node (lf 84628054252200188107210760) (lf 102816283967642) (lf 121510733455517) (lf 3408231)) (node (lf 88521357582479) (lf 13490512007) (lf 893005) (lf 105563317338136)) (node (lf 7046832169) (lf 1728595) (lf 113643749955258445950943320) (lf 7046832169))) (node (node (lf 7674638256168252850316) (lf 101717107859607) (lf 136903762043033) (lf 3359031)) (node (lf 50029859676187) (lf 139101174472891) (lf 6510338079) (lf 3391859)) (node (lf 18143888220177) (lf 15638143177) (lf 1990771) (lf 105563719991326)) (node (lf 1417261) (lf 120410953375891) (lf 1007731) (lf 1417261)))) (node (node (node (lf 11208417415) (lf 3288670225) (lf 16443482325) (lf 1007735)) (node (lf 30238650343447) (lf 106115288719529) (lf 104576584825607806998102042) (lf 3162439)) (node (lf 120409073868939) (lf 4228341815) (lf 123709555343520) (lf 3473789)) (node (lf 88521223381137) (lf 15906480331) (lf 68727597867061) (lf 133053390143546))) (node (node (lf 5033385995) (lf 133603213631667) (lf 119311441748119) (lf 3162371)) (node (lf 118208171532435) (lf 1531963) (lf 68725987057749) (lf 3473755)) (node (lf 6936696433977169445004) (lf 106115221553312) (lf 16644907208) (lf 105562780467216)) (node (lf 1482925) (lf 6510223437) (lf 8121147479) (lf 138554706460786))) (node (node (lf 87420906365063) (lf 16443154611) (lf 66526963769417) (lf 3359007)) (node (lf 119307817394327) (lf 68723570860085) (lf 139103322218709) (lf 3391851)) (node (lf 87971601793166) (lf 1646665) (lf 8389500973) (lf 133051108442136)) (node (lf 12416589993) (lf 63228026216531) (lf 136905641238713) (lf 12416589993))) (node (node (lf 5570453523) (lf 101167352135830) (lf 136904298930377) (lf 3359035)) (node (lf 50029725442059) (lf 139100906021021) (lf 1843297) (lf 3277173)) (node (lf 53328528777233) (lf 1663051) (lf 111830139851395719213367378) (lf 138549069316126)) (node (lf 7315267629) (lf 1089988771796639890) (lf 1007675) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e123e1c3f50889 0x1f1e39c87c58442 0x14a23e4c3730695 0x1f1c2ba47cb8b7a) (w 0x1b5639386d48f9b 0x1a2c32fc7270cbd 0x1f46393868a8f9f 0x1a4a034c04900d1)) (q (w 0x3cc16946938ca2 0x1f5638587088fa7 0x1c2c37547d78d1e 0x88419647d98e12) (w 0x1f761b9848a8fb7 0x1e0223ac4750695 0x197c38247df8636 0x1f8e38586ca8fc3))) (q (q (w 0x1f9e28687e58e12 0x16f42eb47e98bb6 0x197c36347eb8a66 0x194c392862a8fdb) (w 0x1fc639387048fdf 0x1fce32587090bb5 0x1b1c3fac7270e49 0x1b5438247f78c56)) (q (w 0x16f429987eb0a52 0x19fe393867e8ff3 0x9fa3fdc64d0db5 0x1fd438247fd83b6) (w 0x19da3ffc62b0feb 0xe6c3e447f18fe2 0x200639386e68f93 0x9fa401c6510ccd)))) (q (q (q (w 0x1cbc3154805847e 0x18ac32887308e5f 0x26413f46678cce 0x20260588160900f) (w 0x202e1e381850a19 0x20362de85c90f65 0x174021822b042d 0x1f32407c1c10092)) (q (w 0xc643c147cd8a66 0x19ce38986729023 0x16e2409c0c702c5 0xdcc225481584c6) (w 0x1f642b8481786d6 0x155429988198bba 0x1f4a40dc5bd0c5a 0x82430847d385b2))) (q (q (w 0x19fc345481d840a 0x20860ce8160903f 0xc7419587cf02a1 0x208e15581c08f9f) (w 0x1b22412c4810a3d 0x572413c7190e36 0x20a63ba8787016a 0xcaa415c6530e2d)) (q (w 0x1b44367482d8632 0x1c6438d868c905f 0x22419c32b1063 0x1ae241ac10d0222) (w 0x20de36386b98e4e 0x1c5a340c71b0d01 0x13e43da48398d72 0x191c34e47b98f72))))) (q (q (q (q (w 0xd2a41dc66f0686 0x138c26f883d879a 0x20f241fc51b0a3e 0x1cac3154841899e) (w 0x210e1e4851c8e57 0x120423d834b09c6 0x137c1a54845907e 0x83c19e484789c6)) (q (w 0x208a424c3070c2a 0xe1c25748238562 0x11d2426c4d91097 0x194004446b88d6) (w 0x1e1c27a878a88eb 0x21461e4834a909f 0x214e3bf84fd0f69 0x215608b811b0011))) (q (q (w 0x176a33bc7270ced 0x19dc34548578fae 0x19ea137c26f10b3 0x1c2c357467b8c9e) (w 0x1aaa42ec66310b7 0x2186382885f8e4e 0xd2c2da83a30c1d 0x2196377872c90c7)) (q (w 0x3a615080b301d1 0x1b1a433c4d90695 0x1c6c38c486990be 0x193e327866490d7) (w 0x1aaa332c1dd0381 0x17bc30446ab8fa2 0x21be34b834290db 0x191e0dc86470cdd)))) (q (q (q (w 0x2ae08a80ab02b9 0xb42337c5a70bd1 0x21c617983390406 0x17a42f585ab0cc9) (w 0x21ce08e81628ccb 0x2243ac3f70891 0x143a43bc119022a 0x169c2c54879904e)) (q (w 0x21f638d86ba90f7 0x78c0e0487f8d5a 0x82c2f485eb04ce 0x220e1ce851c9103) (w 0xcec19f84831101 0x25a442c2a1035e 0x4f61328421027a 0x221e3ba84fd0f0d))) (q (q (w 0x146c09ec0810279 0x1e0a444c0f101de 0x25a445c7750642 0x107413280830272) (w 0x2cc074888902ba 0x20e15081af0676 0x1dca074c38b0951 0x1c9209cc2dd05b6)) (q (w 0x1f46315832b0fa2 0x22263b282e90f21 0xc763ba831d0f09 0x1eca446c5330a59) (w 0x1dea447c77d09fa 0x199c0a848918a42 0xbc411c82d09127 0x2b411e827e912b)))))) (q (q (q (q (q (w 0x226632686ec912f 0x226e3c384550f1d 0x1c1444ec7270db9 0x22863ec85dc913f) (w 0x228e0dd81bf0575 0x1a0c37cc70b0df1 0x229608981b48d07 0x1bd236ec8010db9)) (q (w 0x76c0e548018e4e 0x229e03380088397 0x1b9a418c8310651 0xe8427848a99002) (w 0x20ae41586f489e3 0x8c417085810c12 0x1772455c6210c36 0x192c38e48ad8e0a))) (q (q (w 0x22325c7090c12 0x22c606288af817e 0x22ce12c826105a5 0xb0a45ac86b0e0d) (w 0x22de194881f903e 0x19a445cc7130c7d 0x176a45dc1b90002 0x11842ed48bd8b2a)) (q (w 0x1df62c9877c917f 0x1c12460c71b0ded 0x9aa461c5811002 0x1c1433c85db0856) (w 0x1bd437b86530c92 0x176a324c6290c36 0x10c4212826b0fe2 0x188430d86490b06)))) (q (q (q (w 0x1c6c36b44318c52 0x1df43bf46498dee 0x190431f80008cf3 0x30c05e80088c7f) (w 0x1bde3f9871c8c83 0x160a3bec86b0dd1 0x45c004477f8b26 0xa2414587608fe3)) (q (w 0x231e18a8338918b 0x23263c0828b0f09 0x22465c11d0959 0x194434248cd810a) (w 0x1a1614788be8ca3 0x58245fc67f0e2d 0x164c21848cf80ce 0x143c3f285dc8863))) (q (q (w 0x234629985dc8a1f 0x183a326c64d0d21 0xb6c45b48d38b22 0x22de31486210c36) (w 0xcb4326c64d0dd9 0x235616c86128ddb 0x219a46bc231116d 0x106c2da44d589aa)) (q (w 0xca442c826a90cf 0x15fc2a988d291b3 0x236e25182d491a7 0x13de3c584f70ee9) (w 0x1b8a46ec35509a9 0x99c2da46e38dde 0x183a377c6150c1e 0x1c6c36f48df8aa6))))) (q (q (q (q (w 0x238620a83fe8dbf 0x229a471c063036d 0x107c30a48e580ca 0x1a9e38986a691cf) (w 0x143e1e385330a1d 0x1a92474c5910bb5 0xd0c1c286970e26 0x1a962668840870b)) (q (w 0x1f6a420c51b0a3e 0x184a3edc6290c36 0x186c46848eb85ee 0x155430548ed8c4a) (w 0x23c62dc858a91df 0xd2a3d4c28f0f51 0x1134224835508ce 0x11b41aa844a91e7))) (q (q (w 0x23de1fa84b091eb 0x1b6247cc5550ae5 0x1ff40e646d98e16 0x23ee0ed81cc8ffb) (w 0xd2a428c3cd10a1 0x133425448fd899e 0x24061d8844491ff 0x240e00f80230899)) (q (w 0xeea482c4190695 0x112a483c01b0046 0x1462484c85108ce 0x11b41a5490b875a) (w 0x1132487c467121b 0x244e004891186b6 0x112c1cd836b0695 0x11fc1a549158a32)))) (q (q (q (w 0x246642883ba922f 0x194e32986f50afd 0xd2a37ac9090775 0x98c2db49098826) (w 0x58a48dc5e50bd6 0x133447e491d91ca 0x248622c85da923f 0x8a611581bb0451)) (q (w 0x1112115c387121d 0x234c2a543ab8756 0xfac428851891a7 0x16442f24923887e) (w 0x96415c49258a62 0x17a40f385428573 0xeb428e49278bca 0x24ae20888509253))) (q (q (w 0x21540ac80210775 0x12a426784b1107a 0x1943f8415991fe 0x20840ae87f180ce) (w 0xeea0acc19d02b2 0xa0a41ec3d100c6 0x24b604588ff8ffa 0x24261e683c91211)) (q (w 0x110c21f83bb0a36 0x24c6480851e925f 0x24c422084671231 0x1940af804f125e) (w 0xcfc130833c8883 0x24660de81bf044e 0xd0c00088b90d2d 0x24401680290d2f))))))) (q (q (q (q (q (q (w 0x5dc06a80d70126 0x183413385b88127 0xbdc17a84ee9173 0x67422088ae925f) (w 0x113404680088883 0x6740ae80470772 0x112a220c4411042 0x57a457c46f0772)) (q (w 0x8fc141493380b6 0x3140338820926b 0xe8428d44418882 0xd2424489378a3e) (w 0x15943074939868a 0x220a49dc34b0836 0x1e1a441c38d075a 0x13e43c444418882))) (q (q (w 0x12c2220c441127b 0x57c044893f876e 0x11040ce811702ba 0x250e11f82d69283) (w 0x6e24a2c2f305a9 0x82c19d483b9076 0xdcc28d4947867e 0xb6430a49498a3a)) (q (w 0x253620d860e9297 0x179c4a381e3044d 0x2504472494f867e 0x129425181589283) (w 0xeb4495815892a3 0x57c4a8851d0a36 0x566220819d1282 0x1d42220c93d0f0d)))) (q (q (q (w 0x9ac495c7810512 0x182a4a0c6250c52 0x188430d8555097a 0x16c0cd815e92a3) (w 0x23dc04480ce92a7 0xf1c28649558962 0x2566032816092af 0x46c3c186010f11)) (q (w 0x1b44378495b8232 0x257620f85888de3 0x20b24afc3f1095a 0x1d9416d881f903e) (w 0x256c08387831022 0x256e079800910ee 0x17924b0c4d10c25 0xd2c1fe853d08e6))) (q (q (w 0x79c2f449638826 0x216419641e78bca 0x184c3c8485984d6 0x53442e843492cb) (w 0x142242ec6210c3e 0x3cc259814d0fda 0x1fb61fa88f70952 0x259e258839d0959)) (q (w 0x532342c5c10d09 0x163a4b4c4fd0142 0x1c6c330496b847e 0x18ac3fa85da8cc3) (w 0x25b62dd85930feb 0x183a3fbc7f70a11 0xba4194496f8426 0x161c2da49718c66))))) (q (q (q (q (w 0x215c194497384be 0xb042c246398c72 0x15542a542c18aa2 0xdc401b48578be2) (w 0x21a42864017802e 0xc840a640378872 0x68419d43718206 0x198633086ba92eb)) (q (w 0x25de081849b06e2 0xf861f083d90d2d 0x25e6240847b0695 0x177248bc479122d) (w 0x1f9e29984610fce 0x25ee1ed822f1075 0x25f624c88370a11 0x25fe3a882970bb9))) (q (q (w 0x15c2367c6f10d9d 0x19b40dc8537043a 0xb9c1a1869b0d8a 0x1814305840b04aa) (w 0x162a10ec6e70e2e 0xf0c2b742e7847e 0x42c0af46f18a6a 0x16c0c9815a9303)) (q (w 0x9ac33d86b282b7 0x1abc3f185088cf7 0x1dd408387648d5f 0x14223f1c17102f6) (w 0x7640e6498388c2 0x261e184833a930b 0x18aa4c4c1710ea1 0xbfc3b2498b8e52)))) (q (q (q (w 0x12e425d8791131b 0x259625c8965131f 0x25924c8c4b90fed 0x1c6c39449658966) (w 0x1a741a147198e32 0x264e19187808d3b 0x1f2c31588650db5 0x17cc4c846db8a66)) (q (w 0x264623c892690cb 0x182a359c6d10d65 0x1cc238cc62b0e32 0x22fc30549958ca2) (w 0x222c2fa82e10586 0x22c004811f0f06 0x1d940798855045a 0x65c18e4835906a))) (q (q (w 0x1fac3ec856e917f 0x1a5433e49978a66 0x18ac13587310cfb 0x266e052828f1333) (w 0x11224cec2e10ec9 0xb0a010c4450042 0x1b3c283499f85c2 0x1c2c35e49a18ade)) (q (w 0xb443c147098e12 0x269616c82e11347 0x269e39c80630ee9 0x249a4d4c44f0889) (w 0x11bc28c49ab88de 0x20440ce8784935b 0x1ffc3f549af9116 0x9fc00f81cc8fff)))))) (q (q (q (q (q (w 0x8fc3c049b184fa 0x142a4d9c88b0646 0xb744d14837906e 0xaa43a849b585b2) (w 0x26e616a8782936f 0x26ee39c81730ee9 0x14624dec0a90299 0x1dd24dfc3a50746)) (q (w 0x249a4e0c783023a 0x270e1a58917082a 0x1dd24e2c9690ee9 0x271e1918785033a) (w 0x1f1c14b81ad0ea1 0x1b9c38285710bba 0xbdc44549c98f0a 0x14cc3e549cb863a))) (q (q (w 0x273e42d8434939b 0x8ec2c549d18d96 0x26dc3c0423b8b56 0x18124dbc5cd08ae) (w 0x6bc3a849d38efa 0x27563c088c9051e 0x183a4ebc8890651 0x26243ba49d98b4e)) (q (w 0x2445880af1313 0x2776063844c93b7 0x270618f83231381 0xcfa4efc5e104fd) (w 0x211c4ec48819102 0x18bc31d87910f16 0x674444878493c3 0x146428f84e513c7)))) (q (q (q (w 0x146c0c889e293cb 0x150a4f1c9e50742 0x279e14089e583ba 0x141a4f4c0a10ea1) (w 0x1ce24f5c43910d2 0x1a6c1a149ed878e 0x27be14b87508d37 0x16242c7825f0b71)) (q (w 0x27ce0ce893693e3 0xca24fac7e50bad 0x6244d349f79192 0x2bc3a849a782ea) (w 0x27e622784610892 0x4144fdc05f0011 0x1ce408388b102c2 0x62441487750eca))) (q (q (w 0x108c0b281750302 0x3dc4c687829163 0xcac3c2498d8206 0x1b0636886c093fb) (w 0x18aa368c11f0961 0x16f436d4995932a 0x1ffe2de87fe8db7 0x1c9c0d786e70f99)) (q (w 0x18ac22c87250ea2 0x1e124ffc5bd0ffe 0x6bc45f49f793ee 0x26ce4d98774917f) (w 0x1f7a500c31f0f05 0xb0a501c811047e 0x31c3ef4995932a 0x264c3ba4a05863a))))) (q (q (q (q (w 0xc7408e8810940f 0x282e26f860e9413 0x1e02506c60f0f21 0xb6419c4a0f8152) (w 0x147420c851e9423 0xe6e1cd851c9427 0xc7250ac8470c1d 0x28243c24a178362)) (q (w 0x28664e087810546 0x1e1250dc8610865 0x28764d98a0313e6 0x8fc3c289d50651) (w 0x1dd43c189e313e6 0x1aec24c80f70202 0x1ca4393871b0d16 0x59450e862b0e4a))) (q (q (w 0x1d941d084b30a3e 0x138c3c885f309ca 0x1aee31a878e8be7 0xa8c2f4472593c2) (w 0xef41e887cc8e4f 0x278619287c68e53 0x281245cc41f1171 0xc945044a05864a)) (q (w 0x1fae31a87ea9413 0xdc2342c6370d09 0x18ec405437189f6 0x1fe631a87f89017) (w 0x255a45ec5bb1179 0xc8c4de49578c76 0x10c62df8430937b 0x22aa4bbc60112ed)))) (q (q (q (w 0x13d401b48ab8b8e 0x21962798864806f 0x268227ac4f513d5 0x13cc4be49a18c76) (w 0x1f9e31b87e692fb 0x8722e6c5cd1335 0x18ec287421d8c66 0x190c000450f8b7a)) (q (w 0x632280008c87 0x6e2322c6690371 0x19b40dc46698cd6 0xd0e34c83428373) (w 0x18aa335c7310c55 0x1c6c32d462b8e5a 0x195e38586568cb7 0x197232cc6950cb1))) (q (q (w 0x1c4c34f465d8d2a 0x19c638986708cdb 0x19a21a1c7150685 0x1b1432146698dca) (w 0x1a56362869a8c87 0x19d232ac6890ca9 0x1a2400046758d12 0x1a2620a89728003)) (q (w 0x25da34cc4fd1379 0x18d43e6469b89f6 0x18c631888648d3f 0x271a362c5bd0fcd) (w 0x25fa372c7810fbe 0x1faa385c44f08e2 0x1d42389c5c91436 0x265c4ff8459117e)))))))) (q (q (q (q (q (q (q (w 0x18b41de855507a2 0x1b9411f89ae8e2b 0x1e1c22087148e37 0x1e3c48087890bfa) (w 0x107c28c851b0f22 0x164420d85ad0b52 0x28543c845a98b12 0x14cc2b785530aaa)) (q (w 0x22644e1878f0e5b 0x172420a85fd0c56 0x1cc61a583ed0f0e 0x1cc431a89c30f1d) (w 0x146c2c583bd0e36 0x104420a84410a32 0xd2c2d4841307da 0xa8c3c045a98f12))) (q (q (w 0x1f3618f87850e63 0x1e023f3c101133d 0x1d92432c31f018e 0x242a4b9c4bd0352) (w 0x13342c484a90836 0x16a61a585a907e2 0x162a485c08f0b15 0x23940b04977943a)) (q (w 0x10fc2c5871b1366 0xd2448583fd12ee 0xff24bbc5a90b12 0x25fe2c4890b9216) (w 0x1d443ba810312d1 0x266e0b281a30322 0x1474396c3bd0e59 0x1a043f3876509ca)))) (q (q (q (w 0x17f4315898b1132 0x1c14468499f8b7a 0x24dc22785bd0fde 0x220c37a49bd851e) (w 0x13ec3ba895911ca 0x26f43c046f58f12 0xe8c28e4883847e 0x267c3c884e3142a)) (q (w 0x1d4437a88830f06 0x24dc21e8471087e 0xff411687890bfa 0x146237ac349011e) (w 0x18ac44c872d0be6 0x58a2f9c5bd0bfa 0xd6c47289e112b6 0x1e141ce83bb0886))) (q (q (w 0x23944f9819b0a32 0x17cc27d87750792 0x594047822d07ae 0xca446a87908be7) (w 0x6443c2876512e2 0x266404f8775033a 0x1a4c0b2878113aa 0xdfc1dd48838cd6)) (q (w 0x40c0a7849f00aa 0xb6c19448d58bfa 0x6443c28765052e 0x1e0c46a8775033a) (w 0x1b043498883047e 0x17f4397866b0c9e 0x1e42441c165045a 0x285414b88d59036))))) (q (q (q (q (w 0x66c1cf878513c2 0x1dd447283bb033a 0x144c3a8888309f6 0x113c21e84710a2e) (w 0x23c1fe86f50be6 0x1e242d483490b16 0x16241eb85bd12ee 0x126408087648be7)) (q (w 0x25c237ac4b309ca 0x17cc3c74883852e 0x13944cd88428be7 0x193c34087e70eca) (w 0x17242fe872f1316 0x249c237890a92b7 0xd242f985891217 0x249c3c745f38b52))) (q (q (w 0x18d4485878e92ef 0x16a41a485f30b12 0x242e1e485188be7 0x266e1a489f109c6) (w 0x16a24cfc3651075 0x1c6c421499b9336 0x26f614b832c9087 0x6740cd87850f8e)) (q (w 0x11c43ba86930ea2 0x1fac22084fb0e22 0x59422787890ffe 0x210c1e489c78a3a) (w 0xd242c789f109c6 0x1e3c2c885fd0b52 0x266e3c485f31336 0x57c0ae8019019d)))) (q (q (q (w 0xc5411f82430596 0x1e1427289470676 0x210c23784830bc2 0x287438d89b31406) (w 0x1e1238dc5a70b56 0x26405a81591282 0x110427d84490eea 0x8fc3c085cb0fde)) (q (w 0x19f432887e70f06 0x1e242fe87230e2e 0x1c6c11685a70f22 0x16a42f9899b0b1e) (w 0x25062aa86048fcf 0x12cc27287650fce 0x1e442c887890bfa 0x16a42f9899b0b4e))) (q (q (w 0x152a3f3c5a91216 0xf840dc83830ab6 0x71c293834f0d2a 0x10e41ec81d3050e) (w 0x29421a899904e2 0x1acc33e823f0f02 0x1cbc33587830dbe 0x1d442e4895b1316)) (q (w 0x11bc24187870882 0x8b438d87e7089e 0x17f42d4838f0b1e 0x266c2d387910f12) (w 0x30c4c242718be6 0x1e0419f827f04fa 0x2044445831f0f0a 0x1822143c783135e)))))) (q (q (q (q (q (w 0xf6625984e5133a 0x6fc293c04d03e5 0x22e42dc82d305a2 0x22447f455b908e) (w 0x27cc18b471b800a 0x250c1698775040a 0x1f9e3b280f301ee 0x2694169804d0245)) (q (w 0x1c5c30482d913c6 0x1f9e3f384990d72 0x1d943c885ab0e36 0x12cc27288470ab6) (w 0x24dc4d786e50a32 0xf5c2c887890bfa 0xd241e486290b0e 0x22e62d485f304e2))) (q (q (w 0x211c2ad8815050d 0xc09182d292b7 0x73419981a9033a 0xa0c13181db057a) (w 0x1c6c244843f04fe 0x14744d786e5117e 0x8140f9495b92b6 0x267616b899b85a6)) (q (w 0xa1c4d2c007011a 0x256c23785e107fa 0x16a41a483c91172 0xa1e2f982710b0e) (w 0xeea45cc7ef0d15 0x1dd447289cd069a 0x110427d854907f2 0x1b543f782c5093a)))) (q (q (q (w 0x1c8c38b86510d72 0x1e0c1ec810105c2 0xe843b287910ab6 0x12cc1ce84e5108e) (w 0x16443c485fd0692 0x1e3c2de858707ae 0x17cc138890b093b 0x12622a4c5a9050e)) (q (w 0x1c5c43e86090fa6 0x1e022adc7ef1316 0x26942ad85cb0fce 0x1e441eb87890bfa) (w 0x156e27287650966 0x1c8c4f086930655 0x278c0cd87850c12 0x156c27d877513e6))) (q (q (w 0x24dc0b287890bfa 0xcaa2adc4b30f22 0x27cc0cd878513c2 0x1ae437a84fb0eea) (w 0xb8439187170d26 0x1d942ad878307b2 0xf5c3c485fd09ca 0x242c3c8893702ca)) (q (w 0x16a42a485ab0b4e 0x17cc13885870b22 0x12744e343d9850e 0xa1c3c783c904e2) (w 0x17f42f9859107b2 0x1e0224ec5a90f12 0x1acc21a80a50e36 0xff43a885c90e5e))))) (q (q (q (q (w 0x11bc24187870882 0xa1c1ec844f093a 0xd2413883d70b0e 0x17cc3c485fd0b52) (w 0xa1e317879084e3 0x17cc13886bb0b4e 0x133c1c384a884e3 0x4741c484ae87b3)) (q (w 0x9fc00f80cd0012 0x22fc24485e104fa 0x147428c89af0dca 0xd24421858b0792) (w 0xfec1fa85a9099e 0x19ec21a438984e2 0x12240cb87750152 0x147428c89d5089e))) (q (q (w 0x8b411f87810792 0xf5c2d484cf0692 0x9c41fa87870b92 0x10d224ec78f0712) (w 0x275405485db10c2 0x37c3ba827f0f02 0x113c24480e5032e 0x16441e4851d0a32)) (q (w 0x133c1a4849d0b16 0xfd43c385c907ae 0x1e3c13885a907b2 0x221c08e884a893b) (w 0xf641fa84cf093a 0xb0a24ec2710b52 0x1dd43b282db01ea 0x6bc0cb81a30f0a)))) (q (q (q (w 0x8b428e85190912 0x133c1a4858b0e5a 0x1a043f786e70f1e 0x1e0c2ff83891316) (w 0xfd43c385c9093a 0x152613885a907b2 0x14641de83d313fd 0x113c3ff455b926e)) (q (w 0x133c2a485910ab6 0xf641c483f50f0e 0x17fc3c785a904e2 0x122224ec49d0f06) (w 0x147428c8549832e 0xd2424e88870792 0x16a41ec83f5099e 0x133c485449d84e2))) (q (q (w 0x17ce17b89608ab7 0x17c414487910f0a 0x216c33e872b04d6 0x1e0405284350d6a) (w 0xeea33dc22d047e 0x2843ba838711ca 0x17242198435069a 0x169c33d858a8deb)) (q (w 0x17fc2f887830f22 0xf2437a885b0e56 0xa0c3c0472d8b92 0xb0c21b822d014a) (w 0x20b4345867f10be 0x1d943c182db120e 0x1e143e3834d06ba 0x66c079811d02a6))))))) (q (q (q (q (q (q (w 0x5641dd81650322 0xe1c472851d095e 0x1cb431088870792 0x156c22784830ea2) (w 0x1e1c2e48389093a 0xf641eb83f507f6 0xe262d48271099e 0xe8c39243d98d76)) (q (w 0x12a41cf8724893b 0x25a4079884a8ab7 0x1e1233fc165099e 0x1dd40ce87258c7a) (w 0x127428e861d0cfe 0x1bd435a8803099e 0x1d442ad83d707f6 0x26b422784830f0e))) (q (q (w 0x186c1ec849d0a32 0x16a413884cf0712 0xe26475879084e3 0x1a621ecc67d04d5) (w 0x104c4ae449d81ee 0x162c20a858e8ab7 0x19fe0a787748b53 0x285a37ac8491275)) (q (w 0x1b8c315472d8336 0x25cc3e246e390ae 0x1b9c38b85730c0a 0x1f9e10985648fa7) (w 0x212e50588438c26 0xef41e887c70ae5 0x57c021814090c3 0xf5c2c44141820e)))) (q (q (q (w 0xf4c0d3851c91d7 0x1240f943d389ca 0xb4c16b82f31217 0x1df4303495b82be) (w 0x1aa24aec5730efb 0xa5445d46a98002 0x15c05382e305ca 0x534195832d001a)) (q (w 0x1fbc327868b029e 0x1fd2006c9e10e5e 0x25a202bc5c1051e 0x6a43a8876501ee) (w 0x1c6214ac165035e 0x2f413f42e38aaa 0x273a38cc24105cb 0x185245dc66308b2))) (q (q (w 0x27843e8497385ee 0x30406480088fa3 0xb740898782938f 0x273e4b883290eca) (w 0x5bc3b2810b0ee9 0xa5c4e789d582f2 0x278e0ec827c939f 0x251c4a782270b0e)) (q (w 0x1f424a3c2a3067e 0x17c40cd81911112 0x12b24a7c1650f22 0x10d407989eb87ae) (w 0x253c3ba80a112d2 0x17c4397864f0d66 0x250a4a7c1650f22 0x199a4cdc23f1336))))) (q (q (q (q (w 0x199e050896910ba 0x15542bf882b0c09 0x21762c985bb0a42 0x5324ffc5f907be) (w 0x1e1a501c72f0c9e 0x106425989ff1262 0x1e2426f87910826 0x9c43c6834b099a)) (q (w 0xa843a849318a2a 0x24c6498878e93ff 0x116424c87090fd5 0x1b5a384c5f907be) (w 0x273430286d790d6 0x11141a685210aaa 0x1d4407b87090f0e 0x12cc0ce81af0eea))) (q (q (w 0x13843b284130832 0x164c26687890bf2 0x137c3c882710f1a 0x27bc2ec47098696) (w 0x1c743f787d5117e 0x1e1444486090e2e 0x1064259851f0e12 0x13343c485f909c2)) (q (w 0x9c43c685930b76 0x14cc1a584df0f22 0x1e1434989d68e13 0x17640b2819d0e22) (w 0x1d443c0828f0a3e 0x23cc3ba80b5018e 0x1c24314844109f6 0x1e2420984e10832)))) (q (q (q (w 0x1e342c985bb099a 0xd2c26f879104e2 0x20e424c47098a66 0x126443f84349073) (w 0xf7c22c80a110ff 0x1c224ebc5bb0bf2 0x249a384c78f1262 0x1c241a5841f0832)) (q (w 0x1cc619187308e13 0xace15682b30381 0x1262498c8b90651 0x1d4407b89690cc2) (w 0x5940ce81af0eea 0x1e0c432888a93df 0x1e0c40887cc90cb 0x1c8c349832e8f9b))) (q (q (w 0x10d4355832c9417 0x1dd422c82970142 0x1f1c3c2831d0ea2 0x69c0d481a30322) (w 0x4243c14a1582ca 0xba44198608942f 0x286e2fc8593097a 0x20ea50ec14d0ee9)) (q (w 0x220c3a84a1f8a76 0x1f1c39181ad0d26 0x12f41748a1b0c12 0x5942c987850bf2) (w 0x286e384851a9107 0x272c10c82850671 0x1c143c885750bba 0x1ac442f84bd1132)))))) (q (q (q (q (q (w 0x28407b843513ae 0x1d4422c819d0eea 0xf7c50a8765117e 0xa5c4504a218b76) (w 0x14cc51087850d3e 0x1e342dd845907a2 0xef445f875104e2 0x17e425e885c9143)) (q (w 0x1e444e5861290bb 0x1e140d4876510ba 0xf5c20a8a05018e 0x1e1c1d884450896) (w 0x9c43c685191142 0x1b9637287090696 0x21760ce82950ee9 0x1f442a9894b0f21))) (q (q (w 0x21743c288611106 0xf7c50a876507a2 0x1fbc37381650e12 0x17e42dd872f0c9e) (w 0x112a450c2710f1a 0x3dc0a683b10132 0x6a40ce87650eea 0xf4434f851902ca)) (q (w 0x14641de88a10f0e 0x193c3f786e70e12 0x16ec50d86e50e5e 0x9c43c685f90f1e) (w 0xa5405088ba8d3f 0x6743ba85bb07be 0x185214ac1af0ea2 0xcac43082d90aa6)))) (q (q (q (w 0x1f1c3f7868b0dce 0x29421a46e587a2 0x164c2aa89969143 0x14741de86f50f22) (w 0x113c38482710f1a 0x45400d80089177 0x5840ae89590506 0x10d42c18099045a)) (q (w 0x176c382885f1002 0x84c49d494b8b76 0x164c3c886130c1e 0xa5c3ef88111296) (w 0x1c2445d8785063a 0x1d4420d844f0bf2 0x119c3c383df08f6 0x22ee138878d0696))) (q (q (w 0x160c21a822d100d 0x230435982850f02 0x262c397896d00ae 0x1e4202bc5930b76) (w 0x15e22780570dea 0x160e3c2829712d9 0x16ec3f786e710c1 0x1e4430785530bf2)) (q (w 0x1c2428e80570b06 0x1d4420d844f0bf2 0x119c3c383df08f6 0x22ec138878d0696) (w 0xe2202bc69f0f1e 0x1dd407b89d7097a 0x192c2ed4389833a 0x16ec2c984bd05d2))))) (q (q (q (q (w 0x1f9c30745838bf2 0x1e4437ac6130c97 0xe243c282970b06 0xf7c50a8765135e) (w 0xb6449843898b76 0x1e143c882970c26 0x17e41c482951106 0xf7c50a876502ca)) (q (w 0x1e1c3a880570b76 0x113c233847b0836 0x1e3c384834b0d3e 0x10d202bc2710f1a) (w 0xecc22242958142 0x160e1f583898952 0x1c5234fc3ad0951 0x201e31187158b26))) (q (q (w 0x192e3c8864b12c1 0x1e1c34f8415100e 0x1e3428d85190b06 0x201e384834b04e2) (w 0x1472441c05f02c1 0xd2c40384110d3e 0x227c42b48bb8e12 0x227e2c985210fd6)) (q (w 0x12a41bf878f0f1a 0x24c42f987909263 0x28243c288bb135e 0x113c208841b095a) (w 0x1c241a58271100e 0x17ce02b87890f1e 0x12b407985f70019 0x1c52403c7390b76)))) (q (q (q (w 0x192e20a864b0bde 0x1e143ba8765100e 0x6bc0d681970346 0x1c241a584590ea2) (w 0x1c560b282710f1a 0x16ec2f788b9139d 0x112401088cc900f 0x1c242c1834a9173)) (q (w 0x198c2bc87f28b07 0x16ec4b486671406 0x343b245798142 0x65c0d187850eea) (w 0x3639c8165035e 0x6743c286e5129d 0x343a889690eea 0x3cc2fb866b1006))) (q (q (w 0xf440b285bb095a 0x160c3c387150c96 0x1c241a5851b0a32 0x1e243c782710f1a) (w 0x1e0a006c5f300ae 0x1a2c08e87ef0bf6 0x27542bc83290eea 0x201c3c8896105b2)) (q (w 0x15e607985bb052e 0x25a22c1c3bd0a39 0x8c42e6464b82da 0x243c180c30f02) (w 0x1dd408b811d1042 0xf441d787390c96 0x19ac3c288030a3a 0x3cc2dd85f70af2))))))))) (q (q (q (q (q (q (q (q (w 0xebe25484ad009e 0x1e14401819d1389 0x5942fb85790cd6 0x3cc22785bb075e) (w 0x106c3c38751095a 0x34233841108f6 0xd2c02b87890be6 0x9c43c6878f0e12)) (q (w 0x1f1c14b86ec801b 0x66c3a887850e52 0x14640b28197033a 0x13ec3ba86290a36) (w 0x146434f80578f12 0x164c2a98a0c875f 0x1f5444c85db10c2 0x11643ed868f0d22))) (q (q (w 0x1d443c28739052e 0x221c0cb819d0336 0xebc20a83eb0f0e 0x16ec28d851902ca) (w 0x152a02bc78d00ae 0x164c44e879111be 0xca431c857b0d16 0x1e1414b82db116e)) (q (w 0x16ec4948165033a 0x18a4138878d0f1e 0x1d941bf88870c42 0x3cc08e810b0f06) (w 0x221c25484ad0ea2 0x104423d841b0882 0x3402b844f08ce 0x1e3c384834b04e2)))) (q (q (q (w 0x157c2ae883a801b 0xcec105822680af 0x8b42c043af867e 0x3423c8a1a88cf) (w 0xf7c329447b8696 0x14842c887870fa6 0x15544e18927088a 0x1e3428c83bd0762)) (q (w 0xd2c23c870904e2 0x1ce400686270c46 0x15763c4847b0e5a 0x1e442bcc5af0de9) (w 0xd2c384855d0af7 0x270c254455d801a 0x15742e6c519075a 0xd2c00684790e12))) (q (q (w 0x16443f787d28abb 0x1e342fc89910b86 0x14641e88739077a 0x11ec2ae87890aaa) (w 0x3423c870904e2 0x34384857b0696 0x11e42e6447b8696 0x1c2423d855d8696)) (q (w 0xdfc254447b801a 0x19342ba45cd87ae 0x20cc4a845f3865a 0x15ec325c62905d2) (w 0x1e140c8876502ca 0x13ec3ba819d0f8e 0x14641e8851b0f12 0x3423d855d08f2))))) (q (q (q (q (w 0x1c6a006c34b0e12 0x26f43a8447b811e 0x6a40d187850f8e 0x25d22aec1a702ca) (w 0x222c3c082f50542 0x15ee0a38323063a 0xcfc10581e1044d 0x20e04182a10676)) (q (w 0xc72329c01d0899 0xcea333c1a90322 0x1e143a883090542 0x1852372c17502e2) (w 0x15fa376c4b3131e 0x2d422447098922 0x13a4275834a8e2b 0xc24394c61509d3))) (q (q (w 0x5ac0ba87650f0a 0x263439487648fa7 0x10644a6472981ee 0x127a403c6ef0fe7) (w 0x61c3a842c18582 0x218645887509067 0x1002458c3d70889 0x22de22584450112)) (q (w 0x1c5407983d70931 0x218245dc7751052 0x1b943b24861830e 0x1e12372c16502d6) (w 0xfb42c448cd865a 0x67c3a848df8b5a 0x10e403d83e8833f 0x224004407b8866)))) (q (q (q (w 0x574025805f07d3 0x24a60af84ad095e 0xc0c498c2250381 0x212419d833f1277) (w 0x6040bf87850e72 0x23ac21a494b82ca 0x15fc03f83e691d7 0x208c3a843e78b02)) (q (w 0x6040bd894b0f0a 0x31405c89889297 0x2d450e494d93b6 0xe4c2a5494f8132) (w 0xfd41c443938732 0x182441385088713 0xf9c03f86a88733 0x17440e3857f0b02))) (q (q (w 0x1e043e5852f0076 0x8405d834d0012 0x113c4fc8449088a 0x11843a8845b08aa) (w 0x1aa62c9894080ff 0xb5234cc6990ee9 0x161c169495185ee 0x274428449598c26)) (q (w 0x26261ac834a92d3 0x2be05c80af0011 0x2e6257808d07fd 0x6e24c8c08f1349) (w 0x4f4078421b8436 0x86a09ec33b01de 0x1fd419686950b2e 0xa5c29d8539117a)))))) (q (q (q (q (q (w 0x1fbc0b287851392 0x19ac349872b0faa 0x15a4196421b8b76 0x1e1410d82970e16) (w 0x11c43a8844f02ca 0x19ac349872b0faa 0x27a421a421b8b76 0x2012385c44f0902)) (q (w 0xcb43c08099050a 0x3dc0b4849d029a 0x3c4040809682d3 0xbf40e0408181de) (w 0xf5c2c3867a81e3 0x19ee0858764893b 0x135e26d84d70695 0x1d4402d81850e71))) (q (q (w 0x574414815f129a 0x136e0b287870eea 0x24a23fac2a30671 0x182a402c10b031a) (w 0xdfc4694827904e 0x22f625684af07ae 0xa0c14082590491 0x1e1415a875091a7)) (q (w 0x11cc234834a9253 0x265e118878288d3 0x2696242847d0695 0x246a4dec2b5067d) (w 0x16dc2f449c3883e 0x2e605c84a8938b 0x12b24e4c2b50bd5 0xb7441649cb821a)))) (q (q (q (w 0x16c414e85e6939f 0xb54045824693a3 0x14c42b749d585a2 0x191433881ec93af) (w 0x19c611e828283db 0x226430289250add 0x2496364886b0d9a 0x16da4edc29d0bd1)) (q (w 0x20cc3c249e984ce 0xd1c1a4800c9067 0x150c0de85b693f3 0x1d440528780941b) (w 0x70215bc2a7056e 0x250ac30b061a 0x1e0c16081eb07ca 0x12dc25a86ed0d3a))) (q (q (w 0x17e42a585530aa2 0x1f4e3e987748583 0x286e04c80c71439 0x162a50ec23d0011) (w 0x16ac4ed49df93be 0x20c6418860893b7 0x12ec3098a150ec9 0x154c3084a218966)) (q (w 0xc1c0c087849447 0x98450a81c10eca 0xe941cf84a8944b 0x136626c89d8944f) (w 0x11a2514c1870a19 0x28a2513c3f5144e 0xa8c3a8878508ae 0x8fc1694a298552))))) (q (q (q (q (w 0x11a451384d89457 0x289e08e82d489b3 0x7043ba881d05fa 0x1e0413582b70152) (w 0x169c1168259047e 0xabc41942b7850a 0x57a419c1c10566 0x5d43b287750226)) (q (w 0x288a516c1650302 0x1b9c285856f144a 0x9840784a238d8e 0x28be179833881e3) (w 0x2662518c23f1361 0x8b413a87810b96 0x63c3ba49998132 0x6340af4a338eca))) (q (q (w 0x1dd43b28a3580c6 0x28de07981030202 0x150a51cc1090ec9 0x28f619f8a3b83c6) (w 0x524079815d0ee9 0x1b0421a84990132 0x1cbc0a4c1650d66 0x1e1c2e283df0c62)) (q (w 0x1dd433d84da947f 0x1fda33dc17102f6 0x11dc3a8867b0b86 0x1e12520c44f0846) (w 0xb642b8833b064e 0x1fbc37382e30aaa 0x25340b0432782ca 0x136c39c87e300c6)))) (q (q (q (w 0x5940b881850eea 0x1d442e1863109b7 0x28fc227842308ee 0x57a318c5ef089e) (w 0x1d9439c810b00c6 0x5c40bd81850eea 0x1041c247e382ca 0x18142a68599070b)) (q (w 0xf0c1df86e3147f 0x1b7c28385210aaa 0x1fbc4c586c70e2e 0x1e2452087870b8a) (w 0x1e342f7844f0c62 0x6143a846318f22 0x18c6318878a9483 0x136a521c5c30f19))) (q (q (w 0x29163fb84db8846 0x1e2c23b87511486 0x291e3c685f9089e 0x52639781490fed) (w 0x1e1c2e28a4987be 0x1e343c585f9148e 0x239433f4a47889e 0x17dc3f7467f80aa)) (q (w 0x19ec525c5090d8e 0x113c21184770ea2 0x293e1c380b8949b 0x121423e84d50696) (w 0x1f8c525878c88fb 0x293423e8751089e 0x1e2c52387891486 0x292223ec6310f1a))))))) (q (q (q (q (q (q (w 0x74441d44858bf2 0x7ec2cc859b0c63 0x15c4378856f0722 0x1b8c295854d0c0a) (w 0x1b7c17185210aaa 0x262c37387170db2 0x1e342fc87ef0e56 0x25022cdc7910a62)) (q (w 0x1e342fc87ef0e2e 0x166c2f285910f22 0xd1c2d789268b37 0x1d444e48784948f) (w 0x29163fb8a4510c2 0x4524c1c70f01 0x152c3c283830546 0x142c2b68567065a))) (q (q (w 0x1adc522846509b6 0xf741f2869d0686 0x16442f5857f050a 0x249c2988535071e) (w 0xd54294852f0696 0x148452388b7069a 0x1b1c36c86f90dbe 0x1fbc395898b0d16)) (q (w 0x1e342fc848d0b9e 0x1e121eec59b0846 0xf721f2c9c910c2 0xf763c5847d1486) (w 0x1196030805d0011 0x18fc29883510a51 0x16142c8807d0bca 0x169203ec5210afe)))) (q (q (q (w 0x166e2bf8585049e 0xfc1c0807d10dd 0x1b6437c84970932 0x1cac22984510d82) (w 0xf7c2fc84850e5e 0x57c3ba403f8f1a 0xad43c28175134e 0x5942bf85910bd2)) (q (w 0x1e0c51c877480fb 0x1e1411881750302 0x17a451482b50f02 0x15fc2c2807d0b22) (w 0xa1415a88cc80fb 0xf7401f878688a3 0xfe23e878b1486 0xd2a1eec4571141))) (q (q (w 0x8cc00044858af2 0x1a8c2c287810076 0xd4c1eb80bb129a 0xd8c00984450896) (w 0x1e1c294852b069a 0x15e429883e48af3 0x142c283867b0ea2 0x155451f43e58f0e)) (q (w 0x1b7c3f787170dc6 0x1fda2d2c5f71316 0xeec205838b129a 0x1a842bf84650686) (w 0x112c1a983d707ee 0x14ac1a68013088a 0x1be436c87870a52 0x12a233dc5c30e56))))) (q (q (q (q (w 0x15fc1eb844511ba 0x17942a5859106fe 0x1e4433d85310ace 0xf0c1e387390b4a) (w 0x1b7c1f283bd077e 0x262c36386d90df2 0x17dc29087ef0e56 0x1e343c485c30f0e)) (q (w 0xb6451289fc87cb 0x288c30882b50ad6 0x19ee2a9868b0bd2 0x1794351c39113ad) (w 0x181437885910b4a 0x1b9c29086e30aaa 0x1ade2fb87ef0e2e 0x5ac3fb842d1125))) (q (q (w 0xf1c0bf850a885b 0x1dd403187391127 0x137402a8765085a 0x1b1c21180b90776) (w 0x1fda216c34d0fde 0x18443a88a2508ae 0x154c3f785e90cf6 0x1e040e2897a8cf7)) (q (w 0x15fc2c0822d04fa 0x14f433d85910bbe 0x152c1a585570ab2 0x70c216837f070e) (w 0x14c4294852b069e 0x1cac37c86d90a42 0x17dc2e1898b0dbe 0xcb449445df8f1a)))) (q (q (q (w 0x142c3fb856d08ae 0xa143f786c70d16 0x1f8c0c089288adb 0x137429487650ada) (w 0x1b6421180b9085a 0x28944d1442d8e56 0x109c31f87f703d6 0x1e022b6c1e906a2)) (q (w 0x14dc2b3897b1452 0x794437856d0a52 0xdf42ab855906be 0xecc2a585510696) (w 0x8b4216837f070e 0x15fc2c083db07c6 0x177c2f285eb0b22 0x148435b8791148e))) (q (q (w 0x1be436c87ef0d8e 0x170c4c586df0e56 0x1e343c483e50bee 0x269c516899687b7) (w 0x28a43c285810f02 0x17942f589c90b22 0x1f421385290a62 0x142c28387e30ea2)) (q (w 0x1b6437c83db077a 0x14843f7872b0d8e 0x1e242e183e50bee 0x11f43c6878b007e) (w 0x1f64d38a2c807f 0x15ca1edc26705a5 0xd5445b43e58d9e 0x164c436442d868e)))))) (q (q (q (q (q (w 0x15b63f2850888fb 0xd0c00986a106a5 0xf0c1df85950a56 0x1b6436d87ff0a66) (w 0x148428385bb0e56 0x1e3c2dd87ef0d8e 0x184a2efc4230bee 0x104c20a8775131a)) (q (w 0x112c22280b5129e 0xd342bc8791116e 0x148436d85330d52 0x1cbc32787ef0e2e) (w 0x16ec39586f90db2 0x1e24211878d0bee 0x177c2308751089e 0xd0a31fc78d0f1e))) (q (q (w 0x142c1a986a1077e 0x1f2c29585790026 0x1d441eb857f0ba2 0x117c22d846100fe) (w 0x18fc24685df089e 0x1b643f786c70a42 0x1e3c2dd872b0df2 0x1fe211878d0bee)) (q (w 0x15642b881f90a99 0x14ac34a81d30372 0xefc2ca85970bba 0x14843ff85330786) (w 0x1b643f787050dce 0x16ec4c586df0e56 0x226c28381f98bee 0x16ec3f786c700fe)))) (q (q (q (w 0x1fe3c685f70f1e 0x1e2a2bcc3430d41 0x70201fc03f00fe 0x88c49d407f8606) (w 0xa1439c833f0676 0x141c2ee8785078e 0x1fe183807e8b2b 0xcea2efc34709d9)) (q (w 0xa14464863f85ee 0x1dd4063891c8cf7 0x25f407986b78206 0xfe411f87890f06) (w 0x162c3c083d707ea 0x18142c885cb0b12 0x17c42aa86c910d6 0x1f2c2e487868f97))) (q (q (w 0x1e442f886c70fde 0x1f96151833a8f97 0x126423b81031175 0x136c3c487830ea2) (w 0x1e041eb83f5047e 0x172c2c4858b0f0e 0x16443e581650b92 0x1ae43f7886b0c0a)) (q (w 0x17c43c786c70d92 0x1682081c7910aaa 0x7323e5c6950e02 0xa04077835b0066) (w 0x59415480bb0896 0xce26d875108ee 0x1d943c282b512e9 0x1e2445d816b02ea))))) (q (q (q (q (w 0x18142c8858907ea 0x1cbc16c87170d82 0x1e042e582e30fde 0x136c3a884770066) (w 0x5942aa85f10846 0x1e0415483269143 0x1dd437180a90a46 0xeec0b0875106fe)) (q (w 0x11941a680990fc6 0x100c219843507fa 0x162c3e583d7011e 0x18142c882550b12) (w 0x1fbc39787170d66 0x22843c385c905c6 0xf1c1df83c30e72 0x14242838165077a))) (q (q (w 0x1e442f885550206 0x1e3c01f85770f16 0x8fc35b87828207 0x12642e580f30f02) (w 0xfe43c485fd0fde 0x16242c583d707ea 0x40c2d386c70d72 0x1d2193c03f0f1e)) (q (w 0xfe43088465042a 0x16244198a2506f6 0x17a42f281e7124e 0xf1c3a8873908ee) (w 0x141c0b284db077a 0x40c2d383270a12 0x8563c5803f0f1e 0x1dd4193c8e510e5)))) (q (q (q (w 0x26411f87810152 0x17fc21a87890f06 0x1fbc1eb808f0bfa 0x217c2e485890b16) (w 0x24121bdc5a70d8e 0x17f40a44403873a 0x128442189d88293 0x1e1223bc5a7070e)) (q (w 0x1e0c15b807d0c7e 0x216c33e872b0bfe 0xeec1a684330d6a 0x11940a4878908ee) (w 0x16242c583d7011e 0xef41e387390b92 0xdec284850702ca 0x40c2d382150f0e))) (q (q (w 0x40e01f878b0f1e 0xe2c3ba84db0fd9 0x2ec4e380c70ea2 0x16444bf42158132) (w 0xf5c2c88588856f 0x754323437b8ffe 0x1a742b885dd03fa 0x1b9c38283bf0786)) (q (w 0xb8c4d0859f0b3a 0x17c42aa87ff0fde 0x1e2c3c885bd0a66 0x13744e5463f8206) (w 0xfec3ba816b0eca 0x165226ec46500c6 0x59443086c70e0a 0x16f42fe87f70fde)))))))) (q (q (q (q (q (q (w 0x88c41145958a66 0x1ade17b833b067a 0xf1c3a887850e72 0x141c0b284db10c2) (w 0x1c3c3c1882f0a12 0x16443ff87eb0bfe 0x16543c483f50b12 0x5242fe837a8b2b)) (q (w 0x5262ca87870b7a 0x2a43a881950ee9 0x1e04464867b014a 0x162c1eb823f086a) (w 0x17743c185910b12 0x1fbc3ea85ff0fd6 0x16f436386cb10be 0x1b94507437b8a66))) (q (q (w 0x59404c81610eea 0x164435988ea8cf7 0x1b962de87ff0e5e 0x1e0c03e86b70f09) (w 0x137433d86e50bfe 0x1f8c1e387510e72 0xdec284850702ca 0x16543c381490f12)) (q (w 0xfc3c581030c7e 0x1c8c401837080fb 0x95420587ca8207 0x182c30283bf0293) (w 0x113c2aa89250de2 0x21ac36688990f1e 0x1e442bb861f0d92 0xdc63c5803f00fa)))) (q (q (q (w 0x1b1c1b885f10fdd 0x30422443718f22 0x251c22444dd87f2 0xcc3a887850176) (w 0x136e0b284db10c2 0x1e0c3ba81030c09 0x25ac04c80c70b22 0x1812081c4490b12)) (q (w 0x24d20a4c60b0292 0x110c2cac23f0ffa 0x28dc1dd878306b6 0xf5c24b849906fe) (w 0x40e26e84650206 0xecc2c7883511ed 0x1e243e183f506b6 0x52438b86b90206))) (q (q (w 0xd941e383bf0e72 0x155426d850b077a 0x172c2e487810f0e 0x1e3c22785770c3e) (w 0x14dc0fe86688207 0x16842b785730dfe 0x5242058255077e 0x1b9c38b86f10c0a)) (q (w 0x17c42aa87ef05c6 0x1e2c3c883710206 0x40e03e803f0aee 0x162c3c082750895) (w 0x1e1c49385cb06de 0x17942f4878b136e 0x113c01f81030b4e 0x1e221b2c78f00fa))))) (q (q (q (q (w 0xeec1bf8477092e 0x1b041e3873908ca 0x169c3f7872f1446 0x236c309437187ae) (w 0x17fc3c4878301e2 0x70440e83710bfa 0x16242c5808f04b2 0xd94493836f06ea)) (q (w 0x17a42f281e70a62 0x1e2c3c781030b4e 0x40e03e844f007e 0x3c3c481511175) (w 0xd341a987c30022 0x1e140e881ab0a5a 0xd0c10e81b90d42 0x7f42cf87390d2a))) (q (q (w 0x181428283c7077e 0x1b0436c856f0ae2 0xb8c37387170c9e 0x15543f7872f0e56) (w 0x115422f87910be2 0x11843a885bd08b6 0x14cc22785cf1136 0x40c3c5803f00fa)) (q (w 0x1c541aa87d2801f 0x4c1a9421d888a 0x125c2a286db0a56 0xd0c350821d07ae) (w 0x142c2b785530aae 0x1fbc37386c70a66 0x1cac36c872f0d82 0x71c02c421d8b7a)))) (q (q (q (w 0x1e0401d852d02a2 0x2ec057834d0eea 0x112422287150132 0x1ca41d28958815f) (w 0x28dc3ba8783131a 0xd54221834b02c6 0x1194079837f0776 0xf5c1fc8499092e)) (q (w 0x1ce434e8655015e 0xef428283c7077e 0x237c2998455043a 0x1b04327845f08b6) (w 0x16f439586d90e5e 0x173c44d84610ea2 0x23741c440af889e 0x17f405741518f86))) (q (q (w 0x226c00781510f12 0x1f422781030b9e 0x27da007c03f0f16 0x1c0201fc2d905ee) (w 0x1bc41c2407d8d2a 0x1b8c36f88990a9a 0x170c290898b0c56 0x12aa057c5550bde)) (q (w 0x2ba081c44d076a 0x3c25c84c3097e 0x2be3c8878d0f16 0x23620a8c3f30959) (w 0x280a10ec5c70462 0x32404c87810b82 0x1dd4004878f1222 0x42c08685f108d2)))))) (q (q (q (q (q (w 0x3a4256838701e6 0x12cc1c483f50952 0x1e2405784c70eca 0x1e2c00787910972) (w 0xd0e1fd89ca821b 0xbc050819f00f1 0x257c1eb834b086a 0xf402c402f895a)) (q (w 0x86401780f3029e 0x243ba85230ae2 0xe1c40286e30a9e 0xd441dd837f0716) (w 0x1954353807b069a 0x1ce434e886f08ca 0x12fc2aa89570786 0x1d941a185770986))) (q (q (w 0x193c37384b3098e 0x262c36f872f0d66 0x1fbc363850d077a 0x12e43c480af0be2) (w 0x1e1c2e48791001e 0x1f1a017c78b021a 0x15cc4e4837d079e 0x1fbc2aa86e713ae)) (q (w 0xd2c2f883570062 0xe2c1c383f10012 0xc63c884af095a 0xb2416282df046d) (w 0x29c0a78001007a 0x280c32786810152 0x17d433a872f1316 0x1e0c00487750016)))) (q (q (q (w 0x3cc08981110216 0x1a743a885c90062 0x140444d845308ae 0x1e1c1a1802f089e) (w 0x1d940578577021a 0x131c25f84c30f12 0x12cc3c587910972 0x1044200400b801e)) (q (w 0x14ac0098528805f 0x12442a582c10ace 0x180c29081f90b36 0x230436f872f0d82) (w 0x17e439586d91316 0x12d41e186950e02 0x1434007878b096e 0x17e400587ef0d8e))) (q (q (w 0x1e24521878d0f16 0xb0450d8a488063 0xf5c24884930892 0xd9c2f285910afe) (w 0x14a4297878f0a62 0x2c007878b0db6 0x1b043278521089e 0x262c46086df0e5e)) (q (w 0xf62fc872b0db2 0x14ac29988b10b35 0x19b438083530026 0xd341b1886f0d2a) (w 0x12dc0058603007a 0x1e1c3c5800f096a 0x262c4608521089e 0xc42fc872b0db2))))) (q (q (q (q (w 0xf63c4878d1486 0x20b424f8a370f8d 0x1fbc397868b0d82 0x27d428640598f0a) (w 0x1ee35986fa80f3 0x14844c588c10b35 0x115422986950e02 0xf42e283df0062)) (q (w 0x1e2425b84b50bf2 0x2c301800f0f16 0x45c3ba40318f1a 0x154079867f029e) (w 0x40f58782807b 0xf9c3c283e305ee 0xb642c880130656 0x185430785290a56))) (q (q (w 0x152c2a9856b0ace 0x21bc1bf86a70aa2 0xf5c20284a90d3a 0xe4c2e1848d0966) (w 0x166a000c5f70a42 0x42bf840d00fa 0x14341c981f90786 0x1b1c36f88c10db2)) (q (w 0x1fbc4c5872b0d16 0x3c3c585f70a42 0x170c018800b0c06 0x3a445c40018f1a) (w 0xd5436d897680fb 0x15fc1dd8591069a 0x170c03e83d7094e 0x15a422885ea814f)))) (q (q (q (w 0x152c21385290a62 0x2e4380837f0b36 0x115c52386950ea2 0x1e1c44d845508a6) (w 0x17dc22785c30c06 0x1f9a054c78d0a42 0x1644309860f0746 0x1f405383d70afe)) (q (w 0xe4c45e803d0152 0x193c36f88c10db2 0x1cbc4c5872b0d16 0x10242fb85210fde) (w 0xc42e18001089e 0x3c259878b0f1a 0x1ffc3c740018016 0x191a018c5910b4e))) (q (w 0x73c3c285d90522 0x183c50a83090b22 0x15bc2a985590c2a 0x1cac3f787d50dce) (w 0x2c25985330bfa 0x1a7428084bb0eca 0x1e2c25b84b508be 0x7d801e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8929233008367006892064),(5,9298167889841197924384),(6,123708749971584),(7,1008876691584155710),(11,109412682498185),(16,118761685926023),(23,1089990971155439762),(24,626471715550547962787571367998),(25,9187446923242286882849),(27,2596440612436383308479007469862934),(30,86446276474486834407653408),(31,6490997527957057816882524291842080),(43,4612176956971091918888),(44,2141045783903923834894153634513384259264667680),(52,770202407363797126),(60,21270102396309607776060447882545332256),(61,3039575),(62,4543576700442391130646885177999392),(63,139101174472872),(64,534854176828936409132123234440),(65,68009198620782046374731920),(73,5679292589441038684265956960772106),(85,842261101920067731),(87,9298249007413330690110),(92,8929215044004330766538),(116,120960977617035),(120,1139514622124433576),(129,66499000721098268334014607),(156,1134992872366907451),(158,66801121396443998319747208),(160,8117288055794293702795),(164,517250467903362317216321232516758247145544),(168,990912328840200339),(172,123708011438175),(173,5866758253904959512715),(180,29233222083966982191117784658039782249159008182301),(220,222104838832168),(229,12416630951),(243,136905573990569),(246,2140056523923073073162),(266,40379742752039550175730095740624240702),(269,2509129235656079486027952497514073480889991230),(270,21269980570614019579738161400655380502),(276,12886352016),(277,1013430327245988043),(285,136905506611381),(311,97020650734929353638199318),(312,16309297352),(323,2064513),(330,846786653651262990050518097945),(345,136902151184556),(347,1094494570581491829),(348,7084382990303103352984),(369,316950433490457337960266711100),(370,828762948696793235),(371,134156727574711),(398,12886196287),(403,986391133402874002),(417,1094495670428213395),(445,7160317061195884515131308534063166),(452,1094495670428696791),(460,21270183535851542438757256940415844384),(461,1013430876196397216),(469,972895731106586827),(471,869295894427861136),(489,123708816728209),(492,130870573684138970530070550),(493,1103484725191131290),(494,846786653761970476090539827225),(496,27506272503542194532073478),(498,1589841044454375472),(500,116008611299462),(513,121510599155912),(534,1089990971088363721),(536,309521584070567438007627341874),(544,14631485535),(562,9799082127),(563,111832242798235620190609506),(564,136903762043084),(565,119311441690777),(570,87420973473926),(573,14161469587),(574,114852675792889122835365948),(578,1139547609688015048),(590,22199065248920338369706624422154833395965990780953),(618,139103053766856),(619,121510733349021),(620,9335174031209609765079),(628,139103053611165),(632,9298167940976408666268),(634,2596440612436530886939045735743510),(635,15033679967),(647,36573585126072380175941649),(659,11544125595),(676,614086269569752754112901161119),(685,16309264597),(686,96722367329169363535077438),(694,113945981302062516437450784),(700,179775788908616),(701,86321930952735),(705,123709823385681),(714,1094477526070378630),(722,174245343444563721665845651304305673175102),(724,16309199026),(742,120960976576587),(751,8265136760399987286172),(761,316944085080139150590644453408),(789,15643415502336132104254),(792,25390246441294180282368039),(796,2454463750953219159591777213022240),(800,100615985488010),(801,222652312666118),(802,213308745809960),(803,224853617901608),(804,3039591),(805,316950432494211544844140281885),(806,3023169),(808,3547451),(809,968389378673074311),(811,3449113),(812,3547417),(813,3416349),(814,3547421),(815,3383583),(816,2842911),(818,9187573042176412975271),(819,123705863938111),(820,220455571390504),(821,15938563407515484930110),(823,1139547611231617208),(824,842273746773524627),(825,3186995),(827,3383607),(828,9298275992726473170974),(830,3547447),(832,3416379),(833,3039547),(834,13872496542762679066649),(836,136355885244595),(841,3547457),(843,3099395317538511470598),(844,10552249226735435120666),(845,27808651491856696322809878),(846,224306009833544),(847,120960977617105),(849,13577853047339399880779),(850,123709890978001),(852,114852675792889672994021468),(853,2810177),(855,103670111835338168452448288),(857,3514711),(860,3383643),(861,2031745),(864,3514715),(866,36573585135075181384171545),(871,3023201),(872,986403780672577675),(874,3383655),(875,3121511),(876,3449191),(877,38690127778211556011589694),(878,3023211),(879,3416427),(881,316950433490457340159424282686),(882,4928942483214115004068333101760534),(886,9335115453619940073563),(887,9335169527061367455956),(888,1657395038865072201),(890,139104597278924),(891,115154907229776732419194936),(892,3449203),(900,7504793646388295530872059091181643),(901,6937141223058191542801367428644895),(905,36574286111354382474428486),(906,972895731106177177),(908,1094475876803010707),(909,116010759110803),(914,1572993),(915,1121530462130938039),(917,15495841549746455691326),(918,123705863839807),(919,15790989454925808517182),(920,1121502422502989855),(958,111528129788949442427977788),(959,916113412504594915006008148018),(980,9150449786876590481433),(988,1135026967227105375),(994,12885303313),(995,12886081585),(996,119311240405195),(997,36272091640008665385730100),(998,136901681422399),(999,2596381181642057859973874815516686),(1000,2920983932452488951620466905677856),(1002,3449209),(1003,3088705),(1004,3088753),(1005,11806344084876599492625),(1006,9150593986187708997784),(1007,12214345791),(1008,3088671),(1009,120403033071641),(1010,1121502422705299616),(1012,21270102396309607517792516752657547296),(1013,206716307144792),(1015,15237587132714521968702),(1016,120407194820751),(1017,139104060383445),(1018,1121502422705299632),(1020,544999333163630662),(1021,3481959),(1022,824256599552082054),(1023,38690127778221451616387134),(1024,3383667),(1025,3547423),(1027,9335169527061367455961),(1028,720663361822507143),(1029,12986944728738331566097),(1030,16644751479),(1031,71333707753763123043098763),(1032,12482781247),(1033,968374535870169230),(1034,1135043461982617785),(1035,118211527385238),(1036,316949224417018740242431541296),(1037,563016479780831280),(1038,139104596893867),(1039,21270122547481245141431125732409737242),(1040,1013416029701980302),(1042,1013424278857842841),(1043,106692426510490925192151100),(1044,720660613042978846),(1045,3121523),(1047,3514721),(1048,21270183535851542254159195319573086240),(1051,104879037654952797627088928),(1052,115154685747236362636640282),(1053,3099395317540793450536),(1054,1013420980121624721),(1055,139103322177696),(1056,123709756735648),(1058,139103321718937),(1059,139103322218696),(1060,1139531664957218976),(1061,9335151503315935338700),(1062,139102919434394),(1063,15034138719),(1064,15101231313),(1065,1135024764445753439),(1066,120407194820742),(1067,199019994038346),(1068,21270041417842830387157462955218698262),(1069,3449175),(1070,86446498006562400165879870),(1071,3383639),(1073,626472622208433566263493066932),(1074,118209983471679),(1075,1117027414004408500),(1076,2892119),(1077,3416445),(1078,114852675792886374056296508),(1080,869297544769192109),(1082,986407080079573139),(1083,102815008776326),(1084,115154907121676045832028192),(1085,139104933011634),(1086,3416411),(1087,20273120492813733996099497613586546710),(1088,9187451432342425895072),(1089,720663361621205127),(1090,1121520015226888345),(1091,14362591327),(1092,138548934615101),(1093,12483543103),(1094,1612355194971537446),(1095,1117010365936238687),(1096,133051510972446),(1097,106390194929471084095053841),(1098,869297544702107818),(1099,842274297670213779),(1100,3481969),(1101,136353803935833),(1102,3383659),(1103,563016481593032778),(1105,1116994424628682904),(1106,554663333188281714081323483280),(1107,87420973473930),(1108,3039601),(1109,2535588437305806314868764947439645),(1110,124524082331790107717861432),(1111,1121520016703013007),(1113,102816753819802),(1114,3121529),(1119,123705863905343),(1121,113945760035721320269103154),(1122,1116976274834137143),(1123,623980117333645621126086623388),(1125,990912328639144095),(1127,87971601760391),(1128,13872528070710259286072),(1129,8929061901822569136274),(1130,1134973632456884272),(1131,2332712332674627857776404397793306),(1132,21270041417842830534735921893435768854),(1135,139104530129109),(1136,1103514963975757970),(1137,67706930173310499902652559),(1138,10671505551),(1139,1139545411738575036),(1140,113648066524898540779143224),(1142,1693419986720849976),(1143,14020102025499227422780),(1144,9298276039462093226162),(1145,1013428127752880278),(1146,123709488177302),(1147,1094495120404332698),(1148,1657395040005783600),(1149,12416508038),(1150,1013431426891808968),(1151,100617260548230),(1152,118761685926097),(1153,118211594215559),(1154,121510599164104),(1155,114362766647431),(1156,123709890912465),(1157,11544125583),(1158,1013429227600117964),(1159,123709622509772),(1160,118211594076295),(1161,968389378673098890),(1162,68010194893611054520688790),(1163,136904298930380),(1164,106115020095632),(1165,9298280542513307254996),(1166,87421510402194),(1167,123709890977992),(1168,930969599633477189228986564633),(1169,8302025745498273112215),(1170,7160307149515320967720155426291792),(1171,136905573990600),(1173,100065759207481),(1174,824243954027487366),(1175,66801195268999683409158331),(1176,869293696008683665),(1177,720663361889640587),(1178,1094477526070509718),(1179,123709555318944),(1180,9150598488137598763160),(1182,14630510679),(1183,120410617364623),(1184,14020102025499227619420),(1185,1094477526070542490),(1186,869297544030929050),(1188,123709823721632),(1189,9335043387779564445725),(1192,1139516821147566234),(1193,1013397337668722827),(1194,601705055234623060131726942342),(1195,12986944728738331623441),(1196,76473524199153047258488986),(1197,7121285483449478799514),(1198,316950433490448338456788041776),(1199,133605361361050),(1200,1139544861244612796),(1201,616567892193558650589977845906),(1202,1098981119925919835),(1203,120410617782426),(1204,21270041497080665636292930020198055958),(1205,133604757168311),(1206,2596457951153937287611640585895992),(1207,1139544860908822701),(1208,96718677547956825762299933),(1209,1139540462862344379),(1210,869298094524833945),(1212,123709622419609),(1214,2596450515956845183492593700569114),(1215,1099011914372661460),(1216,986376289995956366),(1217,871548477747684348347361263641),(1218,11879637126),(1219,1139516820946157725),(1220,968390481809039495),(1221,15348267597156779278398),(1222,1139514615680720923),(1223,851283140420542555),(1224,14161502355),(1225,12214329375),(1226,2596450522303779392825907806093338),(1228,458091919537511694457350111288),(1229,1094477526070411402),(1230,102816283836554),(1231,26901698904263237090770984),(1234,136903761952921),(1235,78621591478305),(1236,118211594469465),(1237,1121530462735098056),(1238,1121520017039089872),(1239,123707541692479),(1240,101167352135848),(1241,133602676555839),(1242,801734200549449789),(1244,103365502779450),(1245,86871083065377),(1246,1121502421899804825),(1247,130307229155533),(1248,120406925631543),(1249,76171514217785310546993368),(1250,76171514204260216671240372),(1251,118209782145162),(1254,196820702347334),(1255,96718788498638895130738720),(1256,1139547610493149365),(1257,111528129788949442427977820),(1258,8929070911221921120426),(1259,1657452764567797840),(1260,1139547611231781084),(1261,1121529912375042229),(1262,968389381894627487),(1263,9187573042726101729430),(1264,9664208945),(1265,828762948696940713),(1266,15638003879),(1267,1049448676689633430),(1268,1135041812513849533),(1269,120960977158227),(1270,9664471121),(1271,306286201120012960183126893805252010033181),(1272,1135043461848400082),(1273,1013428677173059743),(1276,15101239424),(1277,716152614832693386),(1279,106115288719384),(1280,12482764855),(1282,118207633956927),(1283,12215107647),(1284,120406925647935),(1285,115154906977543263422382112),(1286,9298262528114864849096),(1288,106115221553213),(1289,123709354016928),(1290,139100905865373),(1291,87421711769658),(1292,1121516716154904639),(1294,842273747645841542),(1295,36573880237942166513942572),(1296,9335151471971598573659),(1299,986391685037899935),(1301,1094478076094898330),(1303,869297544769175725),(1304,1094477526137757864),(1305,106113676853276),(1306,87421711761553),(1309,15638003889),(1310,1049448677293621408),(1312,83569393541137),(1319,8929215044004330766541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1240926,get4 s1240926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1240926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c21f89e70bcd 0x125416140a783ce 0x16f44c580590d02 0x15941a280a70f1e) (w 0xf5c1fc822d048a 0xc24185830d0f06 0x25942c4858b05b2 0x12cc30786131442)) (q (w 0x12ec3b2800b0002 0x1662fe878b001e 0xc43c785bd00f9 0x1f6000800b0b4e) (w 0x25fc053c3490ac9 0x183c3098059061a 0x425985fd00fa 0x1e2425d87650016))) (q (q (w 0x1a1202cc78b001e 0x1dd43c0814d0fc2 0x11340628099042a 0x164404583550012) (w 0x237c2c4858f0916 0xe1c079846b0ea2 0x12a407484ad0f1e 0xe241fa844f09b2)) (q (w 0x400784b30f16 0x15d203ec0590016 0x2a61e389570d9e 0xad40788213061d) (w 0x1d443098a15055e 0x169c4ec81e70bd2 0x1e1c227889b08ae 0x1e0c2ff899481e3)))) (q (q (q (w 0x159442680f30596 0x162c16c8213045a 0x1e02086c60f0c26 0x25ac079811d0d32) (w 0x266c01f4111895a 0xeec1c584a705a6 0x161c3898465069a 0x200c08883d707f6)) (q (w 0x1c441de87390d26 0x1fac3c1850d12ae 0xc43c785ff06f6 0x3c408685910b4e) (w 0x16403e87870b92 0x12cc3c5800b0002 0x26043ba4001801e 0x119447289ba8017))) (q (q (w 0x5940b9800a807f 0x1e04019878e8017 0x17242e585bd0f0e 0x8644de878e8067) (w 0x1b9c2b785730a66 0x5d43c280330fde 0x17c44c087750aaa 0xd0c01f800b0e72)) (q (w 0x1d943f18751015e 0x1e4425c84c70f12 0x428181650966 0x10d2005c78b001e) (w 0xf7c219403387be 0x252c4248784807f 0x24c202cc1650302 0xcec19e861304c6))))) (q (q (q (q (w 0x202203ec3091092 0x4140838009134e 0x5d43a88775146a 0x59403e8785030e) (w 0xcea03ec0590eca 0xc2442481c10562 0x6243a887851232 0x1d9403e8739030a)) (q (w 0x40b2800b00b2 0x63c5800f0966 0x18e2005c5930ffd 0x1112007c5930b76) (w 0x57202cc35507f2 0x10b43c3407d817a 0x1a5a057c5770b8a 0x441a78599013a))) (q (q (w 0xf7c01f857f086a 0x11bc24187870ea2 0x18c2008c5c3089e 0x9540fd859906c2) (w 0x15bc294852b0ae2 0x12cc29882e30c0a 0x153400885191236 0x21ac44c83830702)) (q (w 0x1acc36c86f90dbe 0x1cac4c5862b0dc6 0x1e342e185210e5e 0x17c400089f910a2) (w 0x26d2008c7910aaa 0x1243e789630b0e 0xfe3c28055101e 0xdfc028869b1371)))) (q (q (q (w 0x2644e3803f0776 0x16447a844513b6 0x172c3c3878106aa 0x5941a287890b92) (w 0x11fc28c84b30a3e 0xfe4fc885104e2 0xcb43c18a2b1255 0x19ac171869305ba)) (q (w 0x1e143e38775007e 0x6440d181370276 0x12cc27781a70352 0x158c28f851902ca) (w 0x44138834508fe 0x17c400089f910a2 0x1b8a008c7890f22 0x14842c986a90e12))) (q (q (w 0x21ac39586f90f12 0x443c785bd1316 0x1ffa01fc7910be2 0x27e4227846d056e) (w 0x443c787910be2 0x401f878d04e2 0x14642ae84ee81e3 0x9c41a280f10a3e)) (q (w 0x19ac349803f0f1a 0x2144008878f0b7a 0x1e442f8800113f2 0x11bc26780b88023) (w 0x2c3c7403f922e 0x44fc844f007e 0x1484371837f0022 0x1e442f8878d0b86)))))) (q (q (q (q (q (w 0x246c35185a48017 0x1aa4006878f06be 0x2c28c84b3099e 0x18ac371886b1132) (w 0x1e342e185211316 0x17c400089f910a2 0x4424687910aaa 0xa5c41087848017)) (q (w 0x1f543ba85dd11ca 0x1b9439580990142 0x20343a8853307f6 0x12043c789f10f0e) (w 0x27e4227847f08da 0x9c400887910be2 0x1112078c0010016 0x5220cfc3f506aa))) (q (q (w 0x173c2f289d70782 0x526302859106be 0x12740a484590f1d 0x16242c587510e72) (w 0x1e0c2c881af0362 0x222417086050f0a 0x18ac171886b1132 0x67c3c385c91316)) (q (w 0x146425984d30eca 0x15dc13880f10a3e 0x17c42aa80110016 0x44fc88510f22) (w 0x4616c87d08017 0x16443ba86130336 0x10d42bf87850142 0x1acc37c852110ba)))) (q (q (q (w 0x19ac397872b1006 0x14741ef85c502ca 0x120c42387870ea2 0x27e4428847f08de) (w 0x113c2fc80010016 0x67410d84888143 0x341c7878f032e 0x214400588470a3a)) (q (w 0xeea078c00113f2 0xe7c4c6814f00aa 0x1bbc309877502ca 0x3442380f10a3a) (w 0x400589f910a2 0x1e3c2dd866b1006 0x9f2078c78d0bf2 0x16143c08149845a))) (q (q (w 0x1e1c3a883df051e 0xa14078846d0902 0x14ac2ee834d0386 0x148429985910db6) (w 0x1ffc36c86f90faa 0x2843c785bb0e56 0x1e243c685f90002 0x4416940a1889e)) (q (w 0x8b43ba87830336 0x1e1407980f70202 0xf7c42e84990b0a 0x200c36086f90a42) (w 0x19ac397872b0f0e 0x5943c485f9085a 0x211c05784b30a3e 0x146427387650f1a))))) (q (q (q (q (w 0x44fc88510142 0xc44bf40118016 0x27e4227846d0bfa 0x44138800b0f12) (w 0x266447a40a18002 0x17a44bf858b050a 0x9c400589f90b4e 0x17f405080010022)) (q (w 0x23943ba40af8f12 0x12641bf80f70776 0x16422283d7092e 0x5a43c1405986aa) (w 0x1dd43e887c705b6 0x11643a88197035a 0x25fc42e80310f0a 0x200c36080590f0e))) (q (q (w 0x16f4335872f0d26 0x1d942fe80af0f1e 0x14640b284b309ce 0x27e442880a10a3e) (w 0x44138800b0f12 0x16d44b040118002 0x1bbc2b281bf0426 0xf2050c4d1122e)) (q (w 0x16ec1dd866b1006 0x2e4254878f087a 0x2841c3884d007e 0x17dc28e81650a32) (w 0x2c00884d10f1a 0xf600089f910a2 0x10d43ba8099064d 0x4441eb83fb0e16)))) (q (q (q (w 0x1c143c1880310be 0xc43f585ff0e22 0x1e1c406810d0b22 0x9c423f846d0f1e) (w 0x14742278165007a 0x2c00884d10a32 0x600089f910a2 0x17a2005c07f0675)) (q (w 0xf7c4f740118b62 0x147423f88468063 0x18ec000403d8a3e 0x430b8030807f) (w 0x2018c1a90eca 0x216c14a40a1850e 0x21740ce86630eea 0xf7c39280010c32))) (q (q (w 0x1e1c3a8878d0a3a 0x120c13888470792 0x423f891708de 0x28401f878b0f12) (w 0x2be00086bb089e 0x1e3421680310f0d 0x12cc057883f0f12 0xfc3c580a1108e)) (q (w 0x53433080588063 0xa8c3c0809f12fe 0x3dc01885a70bd2 0x6bc0ce87510eea) (w 0x20fc0b287890c2e 0x1d9442384df0966 0x4057851909ce 0x1c94050803f0f16))))))) (q (q (q (q (q (q (w 0xc600086bb0002 0x145431a84850f1d 0x20fc01883c9079a 0xfc3c580a1015e) (w 0x9c452740318002 0x245c237847909a2 0x1e4431d878b08fe 0xfe01880010c5e)) (q (w 0x1aea02cc3c9122d 0xf6201fc001007e 0x15fc3c186fd0462 0x54c1eb824705a6) (w 0x205c2228099017e 0x27e3c0878d06d6 0xa1a050c6430e01 0x18ec3c5851909a2))) (q (q (w 0x18bc2428790815f 0xf2442883cd099a 0x1aec31d878b015e 0x60008031007e) (w 0x28f2018c20f0c21 0x222a01fc5e306ee 0x1422057c18f05ea 0x2bc3b284c7104e)) (q (w 0x78c2aa833905b2 0x4311861d0a86 0x1e2c3c8803f02ca 0xfe2f18377089e) (w 0x28bc078c2f10381 0x4464d9878c821b 0xfe01f83770a7d 0x5362f3841b0b6d)))) (q (q (q (w 0x26cc191827d0f01 0x6fc0a6414f8eea 0xcec19c81a5044e 0x1a7429b864682d3) (w 0xbb42cc83bf0786 0x182c302857305d6 0x226443585550ae2 0x131c28486cd0d92)) (q (w 0x188c30e81690eca 0xce410c844f0f22 0x1e34000833b02ca 0x1b3444c88f882d3) (w 0x1ce40d1c3c712ae 0x1e4430e8169044a 0x59419c8219089e 0x255a0b4c0010676))) (q (q (w 0x7020d3c3c707ca 0x69c39c82250446 0x5a42f385ab0aaa 0x86422787910c3a) (w 0x419d81650672 0x179a0b4c03f0f16 0x21ac47741eb84ce 0x1d9426385090d92)) (q (w 0xe620fcc165015e 0x2bc3b28215898e 0x4311861d02ca 0x18744ae421b85b2) (w 0x1ce41e385550c46 0x86410581c1044a 0x179c2c8821b067e 0x40b482d903d6))))) (q (q (q (q (w 0xfc227878b0f22 0xe3c378869c807f 0x9b20b4c61d08d2 0xf7401b857d0a4a) (w 0x16640b48787014a 0x1b4c33e86270f1a 0x18142b786c710be 0x131c364886b0c46)) (q (w 0x1b3444c861d0aaa 0x41e3844f1016 0x4bc07f878882d3 0x26c03683f50c86) (w 0x3642c487870146 0x101c20783dd01aa 0x1c0c0b485770b42 0x87c17586470372))) (q (q (w 0x15542b9860b0c0a 0x197442f889910d6 0x1b1c36686c90cb2 0xf1c40584c70da6) (w 0x6640c787390eca 0x189c311861d02ca 0x178414285cf089e 0xad43a882b303ee)) (q (w 0xa8c3c083230eea 0x6140d1409b8002 0x86411180a38e72 0xbcc3a8809b067a) (w 0xfc3e682b3056a 0x1e2c3c880010c3a 0xbb441d403f889e 0xf0c29d859d0137)))) (q (q (q (w 0x15c4302860b077e 0x1b2444c886b0ae6 0x131c12585090d9a 0x69411187650382) (w 0x18740d38739044a 0x59410c80010c46 0xce419d80ff8aaa 0x5a63c7844f0f16)) (q (w 0x68e3c080b302c1 0x1ce40598a41034d 0x76411287810502 0x1e0c44581c1063e) (w 0x430e82f50602 0x15c20f5c20b0432 0x1c7c44c821b8a66 0x7ac3b284c70c16))) (q (q (w 0x187419f82190aaa 0xb6422780010c46 0x18740b482d903f2 0x113c3c580010c46) (w 0x88c39c41698f1e 0x1d4414d880b0382 0x4191857b0f02 0x113c40d41eb83be)) (q (w 0x7e619e8219050a 0x1d4403180e102c1 0x5ac0bd87390eea 0x20bc2ba8509078e) (w 0x1774386870f1132 0x113c00086270c3a 0xa7c3c040e1850a 0xc143c181c1063e)))))) (q (q (q (q (q (w 0x21b211bc26105ea 0x189c30e85930dee 0x182c2b58506848b 0x1c1c387886b105e) (w 0x188c30e85dd01c2 0xa1422780010c4e 0x8dc3b28533098e 0x38600081f905b2)) (q (w 0x1ce40fcc3c70d89 0x1d440b28285034a 0x2342125c0e101ca 0x142412ac6cb0faa) (w 0x5941258765098e 0x4313861d01c2 0x182a070c285089e 0x1a1c34e82ef0986))) (q (q (w 0x7dc334864700ae 0x14ec29c859f0b3a 0xa7c2ee85db0382 0x1e0443587d50536) (w 0xc8419186c90d96 0x63c39c877512ae 0x188c30e8129034a 0xa1419280010c4e)) (q (w 0x3840b4424b82ca 0x1e2c3c8803f0f1e 0x167c2ce8056807f 0x188c30e86a881c3) (w 0x1d420b4c6c910d6 0xa3403181a38346 0xf1c02b87390532 0x15d42b885dd0786)))) (q (q (q (w 0x17740ea86270c3a 0x9b6313861d0a76 0x187429d82990bb9 0x27fc3c042878c4e) (w 0x1e32146c32302e2 0x17b43c78593029e 0xbc40e081e303b2 0xcec19f820b1116)) (q (w 0x15d2148c5910002 0xa5630e83c30a72 0x167414a826d01c1 0xa442f4878f0b3e) (w 0x1f54304860b0b22 0x1b24365889910d6 0x864311861d0d9a 0x419d82d9067e))) (q (q (w 0x18c0bd81a284db 0x1e0c4458765063e 0x8940e082f10602 0x142428383c70e72) (w 0xcfc105861d04da 0x12aa0d1c0010676 0x5040258095082e 0x1f405980190012)) (q (w 0x2604085878102ba 0xc043c1888b063e 0x131c3c4876505ea 0x1e3a0a0c4b30972) (w 0x18242e885910bd2 0x1b2444c886b0aea 0x1ce41e3850b0d9a 0x7043b2822502d6))))) (q (q (q (q (w 0x1dd444582f105ea 0x82c10c86230c3a 0x5040d182d9067e 0xcea0b5c0010676) (w 0x1cc1d7426d9102 0x2d4077816103c2 0x1e3c44d84610ea2 0x5040d1816b04da)) (q (w 0x1ce000833f0676 0x14c40b5c5550ae1 0x142436688990bd6 0x8640b280010c3a) (w 0x68c07f878e8347 0x1e2c01f80730672 0x40424c41a38f22 0x68c16c88ee84db))) (q (q (w 0x187428486c910d6 0x1cc0b280010c46 0x68e3c8878b007e 0x5aa148c4570f0d) (w 0xabe30e86cd1132 0x9fc13e80c90399 0x70422b82390f0e 0x1ce40d582230ea2)) (q (w 0x78c157850b078e 0xc8c3c085eb0a62 0x430e87751116 0x15d2157c21902ca) (w 0x1b342f588990a62 0x66439c83c70a16 0x594000861d055e 0xbac30442af8432)))) (q (q (q (w 0x15cc29d85d100ae 0x1b2444c886b0aea 0x1ce41e3850b0d9a 0x1d444ba81ab0eca) (w 0x1e3c22d845f08c2 0x187419c8219055e 0xabe0b280010c46 0xade311861d11dd)) (q (w 0x8b4160c5210b01 0x7740a7827d0f1a 0x1e040f385eb0b22 0x1dd44458323021a) (w 0x142c1e387390332 0x1c5c3908801105e 0x189c311861d056e 0xcd416c81650002))) (q (q (w 0x384305414f855e 0x73c364886b0c12 0x222c1e3810d0a16 0x1d440d581950e72) (w 0x53c3c7845f08c2 0x68c15782d9066a 0x59400086230c3a 0x1e443c5803f00e6)) (q (w 0x1e3c23080fe821b 0x80c11381e30bd6 0x222c19c811305aa 0x6840c780af0ea2) (w 0x131c3c48765034a 0x4039810d0972 0x1ce01f878b0f22 0xad411180a30ea1)))))))) (q (q (q (q (q (q (q (w 0x864000861d0566 0x1ce407081a68147 0x88c14382950bb6 0x7043a888990faa) (w 0xa6c15086cd0d96 0xc8c14687810a12 0xa1400086270c3a 0x952070c1df0432)) (q (w 0x3fe00086270c3a 0x5ec18f8a170ec9 0xaac14d87510f02 0x18c111815f0382) (w 0x142428383c70e72 0x1e3c070877501fe 0x187419e81df0146 0xaca051c2850002))) (q (q (w 0x1da070c7cd05e6 0xac403181c10422 0xef43ba87390ea2 0x141c146817f02f6) (w 0x3843c780ff0a12 0xcc413082370eca 0xa14000861d0146 0x286410681428147)) (q (w 0x1c4113410d8566 0x42c4c08143041a 0x1e3c07f81eb0eea 0x1d9419e81df021a) (w 0x12e426381410f12 0xa1400080a30966 0x28e2aa892480e3 0x1ce41e381850a16)))) (q (q (q (w 0xacc15a82230ea2 0x50600086230c3a 0x111c0758417012d 0x464004801d002a) (w 0x20a405581610212 0xc8c3c18775016a 0xaac1508781063e 0x226c23084550ea2)) (q (w 0x4343b2414f8f1e 0x12cc25c84c70f12 0x53c070833d0282 0x28a038c00100e2) (w 0x1ce41e3850b0c46 0x1e0419187750332 0x594000861d0546 0x187407f85088147))) (q (q (w 0x3860b282850002 0x3fe0ca82a1140d 0x1c405180e10f1d 0x1e443c5803f00e6) (w 0x1dd4398878e81c3 0x131c3b2818f0496 0x1cc038800101c2 0x3863c8878b007e)) (q (w 0x1e0426383231465 0x11843c782a30146 0x1c407f875101c2 0x1e2c3c8800100e6) (w 0x7c1f4403f807e 0x1ce1ad844a80e3 0xfdc22683b50961 0x38614b87988147))))) (q (q (q (q (w 0x23e2086c5f111dd 0x13841a541418c9a 0x12ec4be414f89ca 0x106c20885888343) (w 0x69617f82d48347 0x12a20d5c41911f9 0xb4a0f5c4af011a 0xc0419d42118486)) (q (w 0x1dc0f08016846f 0xbcc078401780ea 0xce2e2803280eb 0xe607381e50071) (w 0x1861ad80610775 0x43203bc4d50959 0x1792073c3c710f2 0x283449341e59386))) (q (q (w 0x22a42b742439236 0x956324857e8497 0xa3622280710895 0xa5604380190011) (w 0x18a430d828911b1 0x2162157c2db0c4a 0x9bc19642b78512 0xbe017844a84df)) (q (w 0xada162c0870011 0xade31286290c36 0x5061108141139d 0x9ba164c4610a1d) (w 0x1044225426f8512 0x1f6a16fc35b1222 0x13cc3c542e38306 0xbc412342ed8f12)))) (q (q (q (w 0x922177c2d505ae 0xc0614182810536 0xbb4258808911c9 0x1fc41db84f702ba) (w 0x572044c2ed09ee 0x58427b4309817e 0x46c0af430b8112 0xc2c42780c50012)) (q (w 0xc2e04482ed09ee 0x224185811702bd 0x9fa044c2ed09ee 0x6f40ed830b8492) (w 0x1e22186c8d3039a 0x13dc42a832189e6 0x14842bf43258f16 0x15fc34182c2864f))) (q (q (w 0x1e343c185210462 0x1784124827f0f02 0x1bbc16c82670b22 0xd2c1d186150c1e) (w 0xb0e31086250c52 0xd2c07383cb0e71 0x1e443c182e1098e 0x59430d82c30eca)) (q (w 0xf5c16f800501e6 0x42c08e844b089e 0xeec40b84a307ea 0xd6c4888321094e) (w 0x22427b8153064a 0x1df42b842c38f16 0x17ac2f485310b22 0xb2614782c88643)))))) (q (q (q (q (q (w 0x1e0a192c57906a5 0x182c0f482e105de 0x1ba444e886b0a9a 0x113c2f241e98dce) (w 0xb8445580e70b22 0x10fc0f240e78c36 0x39c3c186d1095e 0x14840f4856f0a62)) (q (w 0xe2c2aa88f70f1a 0x186c09481b70012 0x2fc04481650c42 0x1ac27b80c5016a) (w 0x157c2b940e7878e 0x1a4432188990372 0x8bc11981c7038a 0xa2413787db0f1a))) (q (q (w 0x1e143e288f7056e 0x240c7803b0716 0x1894314861b0eca 0x2241e380e702ca) (w 0x13dc06280bf0132 0x1a34435810c81cf 0x1d94444828912e2 0x1ce40cc818d0f0a)) (q (w 0x594314861b01ce 0x2d43a884f70112 0xe2c00440e789ee 0x39c25984af0253) (w 0x31405f878b1026 0xbb427b82c302c6 0xfac27883ba81cf 0x1e3a0e2c4b10886)))) (q (q (q (w 0x12ba0f4c79101ce 0x2240c78129038a 0xb0c0b180c5017e 0x23b20e2c2ed09ee) (w 0x1e3423086a9116a 0x23dc25784b30ea2 0x1e1446280090716 0x1e4407381e9038a)) (q (w 0x2fc05a80c505da 0x13dc310861b02c6 0x204c3c0878b0586 0x1e02073c4f70586) (w 0x71627b82c31026 0x16c43068285013d 0x1e3c2f285eb0b22 0xdd41e787390592))) (q (q (w 0x1d443c684d50a42 0x59431086250c52 0x12cc27b8089016a 0x10fc22183bb0f16) (w 0xe2c47b84af0962 0x71407382c31026 0x31400482ed09ee 0x13dc0b184f7017e)) (q (w 0x18344f4409f8586 0xc3400d88d2816b 0x7162c985d881cf 0x55417680a30011) (w 0x19c032808902ae 0x179a044c4f7013e 0x224427409f8b6e 0x28e2d385888113))))) (q (q (q (q (w 0x1b441ff8413095d 0xc00380ce83d3 0x8be1188430819f 0xb12119c20f0ac9) (w 0x9be140827d0186 0x231a161c8b50c0d 0x7340de81bb03b2 0xb2613f827d0186)) (q (w 0xf2170c5610c29 0xf6044883f00b2 0x1472176c6f70d51 0xbbe044851b00b2) (w 0xc9a157c231055d 0xd72193c6210c4a 0xdb41ae434386de 0xcb43eb88ec86a7))) (q (q (w 0x186c14b845906bb 0x24409843618c52 0x1f7c3c240fb81f6 0x12ec41b849a8263) (w 0xd8e31486230c3a 0x1e02088c1470221 0x25f21b2c2a11402 0x1d419e436787be)) (q (w 0x3fe1b282b101fe 0xa841b2c31f0f01 0x5424080ea86d7 0x27e44108271012e) (w 0x1c5444d40158162 0x1b2c3ea85db089e 0x184428585910d12 0xfc37683c702fe)))) (q (q (q (w 0xb4412380150f16 0x4243c480090eca 0x187416a811d0232 0x1e3c50386290c4e) (w 0x83c11187390156 0x1e0c50381c10406 0x3fc19b833106d6 0xad415582a1050a)) (q (w 0x104c20040158562 0x282c08640978946 0x3ae174817d097a 0x176207fc8c30bb1) (w 0x189c311861d0586 0x2052155c5550a66 0xc7215ac58b0b52 0x543c242c3802a))) (q (q (w 0x5600a813086d7 0x39638a80e502c1 0x7321b8c56d0bb5 0x984168437b8036) (w 0xe0e3ea88e88703 0x16d21c2c24705a1 0x14cc2ec438991ce 0xe4e40e81f2871f)) (q (w 0x107c30a82090ac9 0x20421ccc3930692 0xece141836b047a 0xecc00282a50399) (w 0x12ec2578788854b 0x239416143b38966 0x1f7c1618163054a 0x2cc3ef42a586d6))))))) (q (q (q (q (q (q (w 0xa961b582c3054a 0x16ca1c0c2590701 0x65c0b043898712 0xefe08c88a6876b) (w 0xa941618811022a 0x2cc07243c386d6 0x8fc1c1858c81cb 0xf7c284878d0d96)) (q (w 0xf5c07287871136 0xa1431486270c3a 0x1e2425d82a90f1e 0xed43c581811412) (w 0x4243b280150166 0xdac15282c31022 0x113c039889a81cb 0x12ec0c080e512fa))) (q (q (w 0x1d941e183b50f16 0x46408a81090012 0x187450488110f12 0xa94079836b0c46) (w 0xb0c00a80b30552 0x6dc23782bc802b 0x31c496800881cb 0x188c30e81a0854b)) (q (w 0x1e12154c4610343 0xaa43a842c39022 0xaa63c787890eca 0x1ce423084bb0a1d) (w 0x1e3c3c487650ea2 0xa8c0cc88210f16 0x41c00a82850586 0x11c0b081650236)))) (q (q (q (w 0x682152c0c7054a 0x1d443c584610202 0xdae3c787890eca 0x23fc04783b90899) (w 0xa9440980c711ca 0x1e740fc873c854b 0x18a4161819d0332 0x1e8400a8755050a)) (q (w 0xfd41b5438382ca 0x674488836b87ae 0x540b28383031e 0x1406382c30602) (w 0x6140fc4301854a 0x1e3c3a887390f16 0xa9418088ce83f3 0x6640fc4301818e))) (q (q (w 0xc0400d81611042 0x5414286290586 0xe2152c2a5018e 0xc06225802508e6) (w 0xa9615282a30585 0x28043c9438386ca 0xc22152c2a50706 0x8c0174309822a)) (q (w 0xde401c43839206 0xd2a01cc44b004a 0x263c4be437987de 0x188c30e87890f16) (w 0x112c0b2844f08de 0x240c011816107ae 0x47408a80090036 0xb4415e80f30232))))) (q (q (q (q (w 0x76c139838105ae 0x4c40638015054a 0xe0600e847484e7 0x24d420084110896) (w 0xa9416581630ce2 0xf0e09880c70506 0x1bbc48a839f121d 0x6ec18b84d1095e)) (q (w 0x24d433388af057a 0x5414182cb04b2 0x16c4fd43cb8262 0x12bc02588a6879f) (w 0xfac1e581b70276 0x58c1e7815d0786 0x31c33882830596 0xf0e09882a5002a))) (q (q (w 0xf0c1c0c3810899 0xa9433882cb02c6 0xf0e09880c70506 0x9cc1e1815505a9) (w 0xefc0ae43cb854a 0x31c13986710796 0xe21dfc2a50262 0x66c08c800906b6)) (q (w 0x19c41df81611026 0x9cc09880c7054a 0x244416f84008073 0x46408e8009077f) (w 0xa9433889351026 0xf2e09880c704e6 0x10c0ae8145036d 0x112c00e80090232)))) (q (q (q (w 0x31c20884170826 0x289c1c08401079e 0x19c41e180390796 0x541528273126a) (w 0x2201cc131018e 0xa0a021c049003a 0x46416780091206 0x31c22680431026)) (q (w 0x58c0ed837a84e7 0x31c13981150ce2 0x9cc11e871a84e7 0xdee15281310072) (w 0x11cc10384d70289 0x5415e81c101ca 0x3940dd81f281cb 0xf0c2008259012a))) (q (q (w 0x6c20889350506 0xf3c02180090896 0x31c0ae81630092 0xa94098803904e6) (w 0x7ca021c37b002a 0x277c00a82bd037e 0x8c22584110802 0xb3c004828303b6)) (q (w 0xdec0218119023a 0x4c4063803904e6 0x72c1804039854a 0xa8c08a81550012) (w 0xe421f843d0332 0x10e1528119054a 0xb544c88049114d 0xa9421f804302c6)))))) (q (q (q (q (q (w 0x58a021c0390666 0x31422580e5803a 0xb540f789910012 0x112c1ad8008840f) (w 0x81c0a98119022a 0xccc15982a50086 0x91c16940438072 0xee41628162840f)) (q (w 0x314072427386b6 0x17842c4824681cb 0x9cc2268445017e 0xa9416a82d303de) (w 0xccc15982ad0546 0x244a05fc0430072 0x2fc0a98119022a 0x233a021c2a50086))) (q (q (w 0xb5443b80bf818a 0xacc179833d0406 0x10e0218039054a 0x2408c81ef05a9) (w 0x9ce01c8333054a 0x702103c8b3040d 0xfa15ec29f0536 0xb3e01c819d0c52)) (q (w 0x24401480a10b45 0x35c342834104ae 0x19643ea809301aa 0x118428486d30d96) (w 0x1ce43b2878f0766 0x58c04c87510f02 0x81c02480510aee 0x1e2c167860305aa)))) (q (q (q (w 0xaf4004803b0232 0xa14314861d04e6 0x59402182a5002a 0x6741998199031e) (w 0x228c0f940298072 0xb54169823d0143 0xa408a8007002a 0xe41998043054a)) (q (w 0x35611f82b48053 0x9ce3a585930e8d 0x18a4313861d06e1 0x122c20c86128603) (w 0x113449a836d10ce 0x25ca1a0c9030042 0xb4427681c10412 0x1004245823f068a))) (q (q (w 0x184a1b8c0050822 0x24d414180970d12 0xdc422580e50046 0x1414f829b0682) (w 0x7cc16a4341818a 0xaa61eb82a901e6 0x841d2841909d9 0x164415486110c26)) (q (w 0x1e3c23084bb0602 0x1e2c3c487510eca 0x5414283411146 0xccc0c781650086) (w 0xa40018039033a 0xe4a154c2a5059e 0x394169844d0d12 0xb3c154811d144e))))) (q (q (q (q (w 0xccc0148003018a 0xa60218039054a 0x2fa01cc20303e5 0x12f412240438052) (w 0x1d943c8878f0f1a 0x146c49b84ee817f 0xaa6032815e81cb 0x10c18480090232)) (q (w 0x21fa014c2a50052 0x10e31486270c46 0x10a152c0cf03e5 0xb42167c4bd07be) (w 0x540df8259054a 0x113c02142598052 0x4243b280e5097a 0x27e43c8848d01e6))) (q (q (w 0xa5416942a58c3a 0xa943c5429582be 0x12f4079804308ae 0xc0608487650f22) (w 0x27e4138847f01c9 0xcf40ef82bb007e 0x4c400a86290c3a 0x169c01840e5891a)) (q (w 0xcf40ef82bb0382 0x396098801501ca 0x77c15dc2030381 0x91c168833d0613) (w 0xa54042810901ca 0x96401480cf0262 0x47414a4259802a 0x5406782590f12)))) (q (q (q (w 0x169c30842598052 0xacc104803f052b 0x28416a81310c52 0xb4c16a8087040e) (w 0xca050c015019e 0x1e3422b82078d5e 0xcce314861d0ea2 0x9640ce81530141)) (q (w 0x58a050c0290262 0x1e2408e84b1076e 0xf5c05280a10666 0x1424363885f07ba) (w 0x1e1c22b861d02ca 0x4c40ce878b0052 0x18a431380150ea2 0x58c10888e484b3))) (q (q (w 0x92108c2590142 0x4540aa80090396 0x9c05082110232 0xa14369865901ae) (w 0x1b1c42f8439069a 0x189c30e81650a12 0x6743c584570c52 0x543a880a50262)) (q (w 0x2382012c0290f0e 0x184c1698959011e 0x1e243c8811d095a 0x9425984bb098e) (w 0x6743c5818f0eca 0x963c080290262 0xe12013c5210b09 0x35e15982ad0406))))))))) (q (q (q (q (q (q (q (q (w 0x233c05082f7007d 0x24098862909fe 0x72e50381150232 0x394108c1bf044d) (w 0xcf40b081df00be 0xd144a4892f0142 0x464004810904e2 0x4c44e08789022a)) (q (w 0x281c3c0861d13f2 0xcf406b878e80bf 0xa9402182f708b2 0x29402f878d07be) (w 0xa43c380150ea2 0x27043c4811501e6 0x72c3c581310f02 0x98c4334043940e))) (q (q (w 0x184c28d805f0566 0x1e443c582f71092 0x10c25984bd0976 0x270408487890eca) (w 0x10e3c08a070262 0x33c00c82c512b5 0xa4098815d02be 0x10e0218015140e)) (q (w 0x18a4313861d12d1 0xb144ad813080bf 0x286503815d140e 0x57a067c15d140d) (w 0x33e50380cf0032 0x33c05082a9140d 0x33e4678a068143 0xc0413883df0f19)))) (q (q (q (w 0x4c4314803f0ea2 0x281c050811d0f12 0xd14277894881af 0x187401f80d713f2) (w 0x47408481310c52 0x2c43c38a070142 0x240678099018a 0xbdc5038119022a)) (q (w 0x10c19d80a10262 0xbc419d40438262 0x33e1d285648143 0x25241a2834709dd) (w 0x1844067861281af 0x113c25982ec819f 0x188c30e851f0a3a 0x13b2072c5930c4e))) (q (q (w 0x13a41d0884709aa 0xddc4f241cb883e 0x17aa12cc5e70bd2 0x16dc20d834713ca) (w 0xe5c4cf42a584b2 0x15bc0fe81d504a2 0x18bc2b886070c0a 0xa4c231805683ab)) (q (w 0xbdc19c41fd8532 0xace1d084ec855b 0x72e30881cb0c29 0x17aa136c60104d9) (w 0x95429442c5854e 0x19cc32242558b86 0x1a7401680d885db 0x87c19c8647050a))))) (q (q (q (q (w 0xac41d402d8432 0xc440df83128057 0xc061518a2e843f 0x3b2188c89b0f15) (w 0x11643aa40ed802a 0x11643a943138f42 0xa8c2f543338f32 0x115422c875c8683)) (q (w 0x1d8422b87ba86e3 0x11843ac437186e2 0xa7c19f437b8f5e 0x161c04782488703) (w 0xdec3d9408f84be 0x23c13f437186e2 0x20ac303408f8892 0xe1636b852a86f7))) (q (q (w 0xa0413e80870491 0x1e1c0638816810f 0xdd41a0878f08b2 0x27e44f9851f0696) (w 0x23a1c9c44f033a 0x1e1c3e68727018e 0x1e2c23084570f1e 0xb0c44587510726)) (q (w 0x187415f844f06ca 0x9940f081c0811f 0x3bc19d833f0416 0x1e040ca80b301da) (w 0xafc00a844f0586 0xafc445808f063e 0xcc03d8584811f 0x21dc409407b87be)))) (q (q (q (w 0x11141b785ea81db 0x5660ac808881df 0x25a05ac41f0169 0x18cc4e74097811a) (w 0xc7e31788f884cb 0x4321b7c62d08f9 0x13e4019410d8c5e 0xfe044803e8067)) (q (w 0x1aa2077c47301dd 0x18f40a043938bee 0xabe0bc82ae8283 0x25b21d9c6350ffd) (w 0x18bc32543b78c5a 0xf2e31988308787 0x7e20d3c63b034d 0x18f407541f98112))) (q (q (w 0x1e631b807881d7 0x10b2190c62f0641 0x18d41c943cf88e6 0xede2f783b68727) (w 0xe32075c22101d5 0x23c21ecc04f094a 0x6432943dd8b52 0xf9617483ca87c7)) (q (w 0xf7c0d043e78f46 0x1314100883a8343 0x244097812d0982 0x4041b340f981f2) (w 0x4be04786230c3a 0x1c9a100c29b0671 0x17743c74367922e 0x9221f4c2850546)))))) (q (q (q (q (q (w 0xc1415e43ef8116 0xc160c7833f067a 0x92612480050399 0xa021f8c1bd0399) (w 0x187410a43f98032 0x1f210ac6290c46 0x97c1f74105820a 0x1e321f7c16304fe)) (q (w 0x20042c885a70582 0x255c11686c704b2 0x1e2c39c828104fe 0x26bc0cc8157007e) (w 0x18a431386231116 0xd94151808f057e 0x12ec09742c182ca 0x1e2c3c687870f12))) (q (q (w 0x2384256812f8eca 0x2d40638153017a 0xd9415182bf07de 0x10160c7819d02ca) (w 0xb0420285a7007d 0x1fcc24342c1833a 0xa042b780c70aa6 0x1fc36681dd1132)) (q (w 0xfc3c5880b078e 0x14c41bb87510e72 0x67416087270bce 0x18a430e81950332) (w 0x222c1b282a3011e 0xafc15187f5067e 0x1fe15f82c306ca 0x160a160c2bf0585)))) (q (q (q (w 0x14cc3e044058966 0x1026313888c880f 0x3e404e806d01a5 0x7fc0dc86430122) (w 0x15d42b785dd04a6 0x197432c862700f2 0xa1c36688990da6 0x23c28686cb0faa)) (q (w 0x432036c6290c3a 0x24e400689490966 0xcf400a802905b2 0x222c160819d067e) (w 0x1774383886b057e 0x187403f878f0a66 0x57203cc627011e 0x1e401f40918166))) (q (q (w 0xaf203cc6030582 0x27619f833d060e 0x26bc0ca819903f1 0xd9403c8791013a) (w 0x1fc15f888b0582 0xd441a7806c80f3 0x26432080370076 0x59404786270c3a)) (q (w 0x6543a883050eca 0x222c0cc8739078e 0xb0404e89af0f16 0x1e3c29982bf06ca) (w 0x3f4163403780fe 0xd441a7854700da 0x70c11684090a56 0x188c01b828104fe))))) (q (q (q (q (w 0xc143b281650c4e 0x1e4142833905b2 0x1b1c36a86d30ca2 0x1fc3c785330ade) (w 0x1b3444c861d078e 0x23c0cc87391016 0x18a444581950ea2 0xb0404e89af0f16)) (q (w 0x1e3201bc2bf06ca 0xd34290844d06d6 0xa040e184090a56 0x189c01b8787018e) (w 0x5941828079050a 0x1ce440586c70daa 0x6543a8808f0332 0x26bc3c586291116))) (q (q (w 0xafc1b282c1013a 0xde03f878f0a66 0xdc01f819d067d 0xb044458079050a) (w 0x63c4c34037857e 0x1e60c7823680db 0x23c313861d07d1 0x1fe18c878506ca)) (q (w 0x2c19d825b0591 0xa6c03c82270332 0x25fa03cc1bd037e 0x27e413889490c1a) (w 0xcec14088650c3a 0x1e1403c81d9010e 0xd9401b888b0632 0xd3c1f0409d857e)))) (q (q (q (w 0xd8c27a839506a2 0xf1c25d897d034e 0x18a431386230c3a 0x40401b8219011e) (w 0x9c404e80d681a7 0x5dc069878b033a 0x2cc01d87870ea2 0xa04137809910ca)) (q (w 0x8940ec8739010e 0xc643c280790f12 0xafc1b280371116 0x8c4ee409d8eca) (w 0xa54043812f039a 0x22642ba85330f1e 0x12ec4be86cd07ae 0x1e2c01f83c712ae))) (q (q (w 0xcec39c8165135e 0x7041058223041e 0x18743b28101013a 0x86404786290c46) (w 0xc643c280790f12 0xafc1b280371116 0x9bc08382a8813b 0xcec10581c103b2)) (q (w 0x1e1403c809d031e 0xd9401b888b0632 0x904472409d857e 0xf5c1bf858f0776) (w 0x1d94080826d0936 0x1e4430884e70712 0xef428f836d0aaa 0x25242ba85710966))))))) (q (q (q (q (q (q (w 0x1c3400686b91132 0x7e403f89390e0a 0x1e3c111820f0a66 0xcc415182bd0052) (w 0x2741428015066e 0x18a4311861d00f2 0x222c01b821906ca 0x1e2418c8785057e)) (q (w 0x88c15e800a80ff 0x7e2005c199044a 0xd9414280150546 0xc2a04ec3190f0a) (w 0x7640e680050186 0x27442f385a7010e 0x15d429885330f1e 0x5fc4ab86cd1132))) (q (q (w 0xf1c04e806d0eca 0x1e2c01f800b0e72 0xd9404786290c3a 0xafc44580370432) (w 0x2e2005c3190f0a 0x1f24138886308de 0xc0c28e89490a36 0x1f4472409d89a2)) (q (w 0x67418a810b1302 0xcec04e80790416 0x134446a4079833a 0x24e43c7800d1292) (w 0xa1400a82a30052 0x2c0ce89f900f2 0xd94047861d00fe 0xafc44580370432)))) (q (q (q (w 0x15c2005c3190f0a 0x14cc3de403793a6 0x1ec42c987b480f3 0x23e014827e80ff) (w 0xb4a04ec4150891 0xbc40df88950a4e 0x3e611f827c81a7 0xf7207ec11105a1)) (q (w 0x1f541c74101847e 0x189c30e871d025f 0x17642318a1e82ff 0x69e313861d0bb6) (w 0x3642b883690055 0x214428c844f005a 0x1c4438686591132 0x132c175812b034e))) (q (q (w 0x181430384b30992 0x1e44311855502fe 0xbcc0fb861d13f2 0x1d944458a07057a) (w 0xae0d887390352 0xb63c681110569 0x44407283bd063d 0x80c10c877505a2)) (q (w 0xaf444582f3067a 0xe3c3868899140e 0x1e44313861d0056 0x113c428851e8057) (w 0x86a072c61d13f2 0x1baa095c61d0aaa 0x1874313812b025e 0xce416c82aa8257))))) (q (q (q (q (w 0xac3c8812b0432 0x1e241cd80b88057 0x25e412280bf0966 0x2043c6844f08e2) (w 0x7040ec81e101f2 0xb6410582f105ea 0x5445f833f0676 0x2fe2e7861d13f2)) (q (w 0xcec19e82230579 0x59c39c876505ea 0x1d44015816502da 0x1e44503888b017e) (w 0xd142a1402b8eea 0x8fc2db85e706ce 0x6fc30e89f910e2 0x27a05fc2a30376))) (q (q (w 0x6f40ec81e301f2 0xbc40d8833a813f 0x2fc04f81c1044e 0x4ae151861d13f2) (w 0x259c3c480f7059d 0xb2c04c83ff025f 0x9f41408787047a 0x1c9c0ee844f08de)) (q (w 0x16dc3c685e706ce 0xbc4151861d13f2 0x1992057c0af0eca 0x2bc07c827108fe) (w 0xc0419f82f10382 0x4ae151812b0fea 0x40650381011115 0x155429083850c0d)))) (q (q (q (w 0x59e31386230c3a 0x1174192417f8a66 0xe441e28459034f 0x152c2b787eb0026) (w 0x227444c87d50a52 0x1c5c38f871d0daa 0x155429081670c0e 0x189c311861d0a66)) (q (w 0x1e3416c878f0f22 0x6bc39c87510202 0xce419f82f10362 0x4ac3c7802b050a) (w 0x222c50387910eea 0x182420285748027 0x1c1c386886b1132 0x20422781678fd6))) (q (q (w 0x22fc19d82d905ea 0x14cc30e89f90c46 0xcd407281668103 0x864311861d05b2) (w 0x4ac3c780130a66 0x222c50387910eea 0x15d41e2805681cb 0x181a02bc61d0ae2)) (q (w 0x1fac0fe84630136 0x1ba4375886b0faa 0x187426484cb00ae 0x15e14985330c46) (w 0x18143f5845d03f9 0x1ba4375886b0faa 0x15c0b586230c3a 0xcec0d4876500af)))))) (q (q (q (q (q (w 0x784040875101ca 0x86430e81bd039e 0xac14280130a66 0x281c3ba812b0f1e) (w 0x15a040c7911116 0x6bc3b287510532 0x187404083af0352 0xa1400985330432)) (q (w 0x1dd4095878f0056 0x1ac4458a070f22 0x28c40ec80f880af 0x88c078833a80d7) (w 0x15c39c81b1044a 0x1e3c01582850026 0x1e44503888b0256 0xaf405040138eea))) (q (q (w 0xae11282230382 0xcfc19e82f30579 0xae0d8802b00af 0x1e3c101859301f9) (w 0x20615182bd0662 0x3e43c785930f19 0x2041d781d9013e 0x2fc113408180ae)) (q (w 0xcdc2c9878f013e 0x18744fc802b0102 0xb4c02680708137 0x3e42c6827f05a2) (w 0xcd404d878d0222 0xac0408591066e 0x402038c61d13f2 0x281c44580f904b2)))) (q (q (q (w 0x2bc2c9878e8137 0xbc40e0809b0f1a 0x2042c88339145e 0x1c430e89f90056) (w 0x281c3c887750026 0x164c016402b9116 0x4c01582a30f1e 0x4e50387910eea)) (q (w 0xae2b18053042d 0x16da016c2390381 0x20ac2c24053882a 0x7b2038c10d0a42) (w 0x245c28c408183f6 0xccc3ca409b870e 0x28620f8242813f 0x224a057c3f50041))) (q (q (w 0xc7a05fc6290c3a 0xbec01640e59132 0xb2078c2d705aa 0x142207ec223044a) (w 0x8fc168410182d2 0x704101833c8223 0x3e400f827e8257 0xddc51d4167847e)) (q (w 0x6e61c4861082d7 0x189c311861d01fd 0x18a430e898281ff 0x1a2404b861283f7) (w 0x11341b6890483fb 0x116401941ff8892 0x6e405385b4842f 0xf1c3f440a7819e))))) (q (q (q (q (w 0x18a4313861d08c2 0x6e00d83f8846f 0x9161ba83730bd5 0x332129c3570775) (w 0x16da136c46f0906 0xdba143c23f0472 0x18a431184bd1072 0x164c0bf429387be)) (q (w 0x29c10781b882ff 0xa66060827e852b 0x4f2154c14d0681 0x6bc19f851b03c2) (w 0x786118826a827b 0x8c62f7837b0b01 0xb9a135c2f905a5 0x25bc30942ab87b6))) (q (q (w 0x40058782856b 0xb062d385e6857b 0x1d12163c2f705a1 0xcea0b6c16d02e2) (w 0xa8c13e42c98606 0xbcc0f78110859f 0xbee0cb882485d7 0x24ca11ac2ed0469)) (q (w 0x5ec10a4107820e 0x85624185e882f7 0xff2176c3d10a3d 0x293a182c58f0b52) (w 0x146a183c349099e 0x169c309430b92f2 0xc9626789168633 0x6c60d882ed05de)))) (q (q (q (w 0x139442889170a3d 0x97c15242ed89c2 0x5ac160425f84b2 0xc9428f416b8cde) (w 0x39434842c18a3a 0x1dbc2c9877281cb 0xb5c1028316864b 0x5a405f433185a6)) (q (w 0x2d42f44169898e 0x23140708752816b 0x23143d4875681c3 0x17f42fb87b68667) (w 0xc0028122866b 0x704016826a866f 0xc0028126869f 0xb6e16d8734824f))) (q (q (w 0xaea1a8c2870bd1 0xbdc053435783c6 0x8460de821086c7 0x281c0ca80430579) (w 0x17ec2fa87be86cb 0x1e8c2f7879e86d3 0x5c43ab436986d2 0x61c3a7436b82ea)) (q (w 0x11843e0417582ea 0x3e415443738ec6 0xa7c0de81d903c6 0x5cc0c2874e81f3) (w 0x1cdc0b8873282e7 0x108404a417182e6 0x1efa09fc13f0286 0x3520b9c5f10bee)))))))) (q (q (q (q (q (w 0x170c3de40d58546 0x8e406943758b7a 0xd1c1bb89c481a7 0x26c411c82a90a86) (w 0x128c19b437b8546 0x1fbc4564137826e 0xc601880ce866f 0x1f741a2838d120d)) (q (w 0xc1ad828d0916 0x219c04e85b4851b 0xcf409b8008813b 0x7fc309413792e6) (w 0x7640164385813a 0xb6156827f0502 0x80c104808d026d 0xbac088896b05a6))) (q (q (w 0x89a046c2f7047e 0x99c3fa4137841e 0xa9404342eb8422 0x73601181cc854b) (w 0x9264d88249010d 0xcec1a080df0059 0x220a1c4c2a105ee 0x164c1d9438d8186)) (q (w 0xe460328162871f 0x23a1cdc39d07b1 0xd94098408f818e 0x41e0c6810686cb) (w 0x7820c6c5bf1241 0xac409e41e18b8e 0xaae11c82aa827b 0x212a10dc6350435)))) (q (q (q (w 0x61411b42b189be 0x960128a06846f 0x2a203dc5c500f5 0x6c404440a98c76) (w 0x81e27982068363 0xd92154c2a30551 0x2c0f043658c52 0xac62d682b083c3)) (q (w 0x1ea012c0250085 0x12c0f4407b89f2 0x28bc10189448097 0x640258008873b) (w 0x4740af815d00fa 0xcf410682268097 0x42417a8105027e 0x1f6150829b053e))) (q (q (w 0x55408e838301d9 0x8f44534105818e 0x204c16a82d30092 0xf8c00e802e827f) (w 0x83610481c0805f 0x80618182110401 0x89e08e81150609 0xc0e17b823f05a6)) (q (w 0xb22112c2250701 0x25c0ff42c98536 0x6e430983a5027e 0xbdc10080c7013a) (w 0x4541468008813b 0xb4c0268399023a 0x27411f89350222 0x6540cc80c705ee))))) (q (q (q (q (w 0x25441048362813b 0x146209fc2f70372 0xbac152419589a2 0x148403d41ff86ce) (w 0x147c509848880f7 0xa3644c821a8403 0x9ee12d83f104f5 0xa9619b83b7080d)) (q (w 0x6ac28e87c90171 0xbc407c81c085d7 0x78c15440f98416 0x4ac088420b837a) (w 0x8c2095c2c905ee 0x155429081c30292 0x1e3c3c8817f0b26 0x1faa0a4c78d0002))) (q (q (w 0xa4a0bfc21b0fb2 0x12e410340f781ee 0x1d9407b87888463 0x207bc78d0f22) (w 0xa9403c42938026 0x6741494079866e 0x7542ec4293807e 0x1d603a82bc854b)) (q (w 0x1d443b2859302f5 0x1e3400087910f16 0x35c025801282f7 0xfc49c8001001a) (w 0xbac07b404b8526 0x4f404184810eea 0x1e3c4fc8075044a 0xcec16c803f0002)))) (q (q (q (w 0x12c3c382930542 0x4c111807c8097 0x77c14d80010382 0xa4c02582f50676) (w 0xaf41498057007e 0x15e0ce80128097 0x15c06a806b067d 0x12c15e8001007e)) (q (w 0x10412880808097 0x153430385d903a6 0x21ac3ea852b0a96 0x1ba437586d5113a) (w 0x14842c985710dce 0x1e443c685330aaa 0x15e0b983750f1e 0x522035c2bf0432))) (w 0x4a03ac3751422 0x401f80750052 0x9c04b00d6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,770110),(5,516155),(6,123708749971584),(7,2535600816705830098665558319235104),(8,1139547609419415733),(9,623996742129741194778115047518),(10,12416393279),(11,62871485144761566481203340),(13,101167351849095),(16,118761685926023),(18,846779546699481151),(19,13651140118578511626290),(20,118209916428351),(21,5111672356482256937004587633737866),(22,76471679376112044857458838),(23,73148055835457595490033799),(24,139104597016753),(25,12618090910408166268950),(27,316950433490448338458398916656),(28,11879669898),(30,139104932331615),(31,16913268929),(33,102816552321087),(41,1135041812513841332),(43,9298276038906699268144),(44,136904298930385),(47,240188176162233725026115518486),(48,968388282651123847),(52,770202407363797126),(54,1139516820946149533),(56,309521886412792880850249678898),(57,118761685434503),(59,1139531116342476954),(60,343045836832835377173605064044166557188152),(61,36876480659259093466628118),(63,9298249001915302977622),(64,2250764014361141116938),(67,8929061902373466046630),(68,1835103),(70,76473524077542662844293278),(71,968374537145278527),(72,824246703410593945),(73,5679292589441038684265956960772106),(75,133055739748507),(77,9187491979584492667083),(78,5132063715691137033543478133661855),(79,9150548930945954291766),(80,76171514217785309808754888),(81,139104933011666),(83,9335169527058145902764),(84,31435650401717404901310481),(85,842261101920067731),(87,1094495120471548039),(90,9187568541327712297144),(92,8929215044004330766538),(95,12986944727637142249489),(103,139104597016748),(105,106115422937269),(112,1116992773347090489),(114,176480005521456),(115,8929061901821495361679),(116,120960977617035),(117,4612095881731364855825),(118,7932942225441410891910),(119,1121514518809747640),(120,6899906535768945041562),(124,76171513983568989845381297),(125,703177750965524787600633831443),(126,7121285486199533084817),(127,299616552599050415966396022834),(128,21270183533375360128731592733323943968),(129,66499000721098268334014607),(130,4908875494824631283617992176525458),(131,87421711687819),(134,208915598639164),(136,1094478076094898346),(147,981886983952621703),(148,120410147537030),(149,76473524077542662844252320),(151,285871252804780896510520753380572392562710),(152,12886392895),(155,130304007536784),(156,1134992872366907451),(159,76473708765663080484339866),(160,4612046342135665131537),(166,76171514204269013099806900),(167,123709890822301),(168,990912328840200339),(172,12953313375),(173,5866758253904959512715),(179,1094477526137757831),(180,37783396492990287110709265),(181,1139547611231355057),(182,1008885483583037465),(184,711652313672720417),(185,16913416315),(186,711652310518341665),(189,5111766450804837038071659786600508),(191,544999333834719280),(198,113643749955257344492765209),(202,1139534415481471184),(207,1094495120471548105),(208,2332717292293872877564855278870554),(209,16309231829),(210,1139513521471725722),(211,299608391279730745861631844358),(213,1013431426891849928),(216,1121516716691693663),(220,9335169527061367193780),(226,930969599781064653718936158264),(229,1139540462124204220),(230,13356040359),(234,63145794036039534116621233907349225529),(240,11437499272096421175318),(242,9298280542513307295960),(243,136905573990569),(244,599229175598864247485581377675),(245,120960977551507),(246,2140056523923073073162),(252,1117015863091920952),(253,106389936675052950703570969),(254,76473708765672976156090523),(255,41875732786447147881023740275164897424),(256,74961702814824861019668632),(259,2596433184796295188168745448374294),(261,76171514204247570341306537),(262,130304208887976),(264,12148154512),(266,1121530462734844057),(267,103367622207080622914215958),(269,202318260568112),(270,21269980570614019579738161400655380502),(271,1135012671898730652),(275,8966081492959383249051),(276,12886352016),(277,1013430327245988043),(279,309521584070567438007828676663),(280,2596457949037431551480811812552726),(281,15906472113),(282,17531416866987304787705874),(283,36574286124851435380350993),(285,136905506611381),(289,9298280542512233480392),(290,136903225057464),(292,8929061902373466046632),(293,1670905837747241040),(297,936859786657513607),(298,36876517660842428774105158),(300,136905573728423),(303,9298280542510085726375),(306,11806479192865622065184),(309,1139513522210095258),(310,75263934283211826116313222),(311,828762947891486858),(312,16309297352),(313,9298248963432396005392),(317,6973698022811108556934),(323,9298262511619103187123),(326,233654341959728),(328,117654254460953),(330,9335169527058145902769),(332,968375087236792467),(338,34714856927623182355645394764505295862665984024660),(341,1094477526070632602),(342,1139516821147680944),(343,284754923422195782868470538262),(344,1139544311488749772),(345,8265136760400524222620),(346,139104597278893),(347,235228254538158044434768535574),(348,7084382990303103352984),(349,98967926169768),(350,1523806),(352,1121520016971923616),(353,12886425663),(354,1121523865061089449),(355,1139516821147631786),(359,1121502422369714342),(365,5756032705081943482384),(367,118211795402887),(368,1139531665762648237),(369,11806344084876599435281),(370,828762948696793235),(371,134156727574711),(374,1121520017105748125),(375,136903962919007),(381,1013424278857834649),(384,9187347846252058771629),(385,76473524172121553822474399),(386,1094494570581213330),(387,1089994819580379341),(388,101716906614955),(389,1013430876128936089),(390,8929061901821495361670),(392,136354475982937),(393,9150422813659485626426),(396,1139547611231649980),(398,12886196287),(399,202318528774192),(400,616559428347343403031191846960),(402,9298248970029465772060),(403,1666395641519792210),(408,76169411027718040785748122),(409,1116998270905163831),(410,16242131067),(416,1121523865061171383),(417,128107467563142),(423,9334894775044209442970),(424,623997043402050974995499638963),(425,119311374540934),(427,128105185681579),(430,2596448039472156011864253931061280),(432,36573511316565442280292377),(434,12215066687),(435,9187577550725185020087),(436,138554706968699),(437,864774697848676383),(439,14020088512500852293692),(440,1117015867252736089),(441,9298275989428407902297),(442,16644980855),(444,968389932053233811),(445,76171514204247570609791144),(450,5132063721131303298379849269674134),(452,626472924070831977511016300697),(454,824246703410520199),(455,37783433413509929979543614),(456,87421510402187),(457,1711436585998639196),(461,14832722075),(462,869297544769151130),(469,972895731106586827),(474,1013397337601654926),(479,8929206034601757261959),(481,37782437154194469964480541),(485,2535603292888287698282355087573024),(487,1121529362753708233),(489,123708816728209),(494,1135043461848137906),(498,2535603292888287698282354818940957),(499,343035532881949172007436824871834881359901),(503,606663766124940578133015445646),(513,121510599155912),(515,138555109113961),(534,1089990971088363721),(544,14631485535),(562,9799082127),(563,111832242798235620190609506),(564,136903762043084),(570,87420973473926),(573,14161469587),(578,1139547609688015048),(659,11544125595),(676,614086269569752754112901161119),(685,16309264597),(714,1094477526070378630),(724,16309199026),(742,120960976576587),(751,8265136760399987286172),(761,316944085080139150590644453408),(800,100615985488010),(811,3449113),(812,3547417),(813,3416349),(814,3547421),(815,3383583),(818,9187573042176412975271),(819,123705863938111),(823,1139547611231617208),(824,842273746773524627),(827,3383607),(828,9298275992726473170974),(841,3547457),(847,120960977617105),(850,123709890978001),(853,2810177),(860,3383643),(864,3514715),(874,3383655),(878,3023211),(887,9335169527061367455956),(890,139104597278924),(892,3449203),(906,972895731106177177),(908,1094475876803010707),(918,123705863839807),(959,916113412504594915006008148018),(988,1135026967227105375),(995,12886081585),(997,36272091640008665385730100),(1002,3449209),(1003,3088705),(1005,11806344084876599492625),(1010,1121502422705299616),(1013,206716307144792),(1015,15237587132714521968702),(1018,1121502422705299632),(1020,544999333163630662),(1021,3481959),(1022,824256599552082054),(1024,3383667),(1027,9335169527061367455961),(1030,16644751479),(1033,968374535870169230),(1034,1135043461982617785),(1036,316949224417018740242431541296),(1039,21270122547481245141431125732409737242),(1040,1013416029701980302),(1047,3514721),(1053,3099395317540793450536),(1054,1013420980121624721),(1055,139103322177696),(1056,123709756735648),(1058,139103321718937),(1059,139103322218696),(1064,15101231313),(1065,1135024764445753439),(1066,120407194820742),(1067,199019994038346),(1071,3383639),(1075,1117027414004408500),(1076,2892119),(1077,3416445),(1082,986407080079573139),(1083,102815008776326),(1085,139104933011634),(1086,3416411),(1090,1121520015226888345),(1091,14362591327),(1092,138548934615101),(1093,12483543103),(1095,1117010365936238687),(1096,133051510972446),(1098,869297544702107818),(1099,842274297670213779),(1100,3481969),(1102,3383659),(1103,563016481593032778),(1106,554663333188281714081323483280),(1107,87420973473930),(1113,102816753819802),(1125,990912328639144095),(1127,87971601760391),(1129,8929061901822569136274),(1131,2332712332674627857776404397793306),(1136,1103514963975757970),(1137,67706930173310499902652559),(1138,10671505551),(1142,1693419986720849976),(1145,1013428127752880278),(1146,123709488177302),(1149,12416508038),(1151,100617260548230),(1152,118761685926097),(1155,114362766647431),(1156,123709890912465),(1157,11544125583),(1158,1013429227600117964),(1159,123709622509772),(1160,118211594076295),(1163,136904298930380),(1165,9298280542513307254996),(1166,87421510402194),(1167,123709890977992),(1169,8302025745498273112215),(1171,136905573990600),(1178,1094477526070509718),(1182,14630510679),(1183,120410617364623),(1184,14020102025499227619420),(1185,1094477526070542490),(1186,869297544030929050),(1188,123709823721632),(1193,1013397337668722827),(1194,601705055234623060131726942342),(1195,12986944728738331623441),(1199,133605361361050),(1200,1139544861244612796),(1209,1139540462862344379),(1212,123709622419609),(1215,1099011914372661460),(1218,11879637126),(1220,968390481809039495),(1223,851283140420542555),(1225,12214329375),(1230,102816283836554),(1234,136903761952921),(1236,118211594469465),(1237,1121530462735098056),(1238,1121520017039089872),(1240,101167352135848),(1241,133602676555839),(1247,130307229155533),(1254,196820702347334),(1258,8929070911221921120426),(1264,9664208945),(1265,828762948696940713),(1269,120960977158227),(1270,9664471121),(1272,1135043461848400082),(1276,15101239424),(1282,118207633956927),(1289,123709354016928),(1294,842273747645841542),(1299,986391685037899935),(1301,1094478076094898330),(1303,869297544769175725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1240926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c11f80d307b9 0x21c0ec82488027 0x4e00982bc8097 0x15340e8804103d9) (w 0x1b5444e852b0a96 0x177440c85970e0a 0x1d44116845901fe 0x83414282a1058e)) (q (w 0x6ec0fb8a2f0aa6 0x29c0dc82950a42 0x1e3417b82bf01a6 0x43c785330c46) (w 0x1ae1ba80130f0e 0xb1c13a81fd0709 0x6ec5178561041a 0x4fc05381b9052a))) (q (q (w 0x1ac03ac2f701a6 0x274181406b8026 0x6ec095808d033a 0x444169804d03e6) (w 0x4c17b806b047e 0x1ae4f189b0809b 0x5fa026c04d0579 0x8f414c407d8aa6)) (q (w 0x21e26381008107 0x10412681d10101 0x181c2c0852b0a9a 0x15c2aa8521113e) (w 0x200444e86d50a66 0x1fac383886b0e0a 0x1063c7878d0b26 0x1c143af85330389)))) (q (q (q (w 0x1e43f7846106e6 0x30443a405786ea 0xdac0ba87768103 0x1e1414b81f8811b) (w 0x1daa04ec75109fe 0x21e3d587a7010e 0x41c043888902f5 0x21e18e84ff013a)) (q (w 0x61c0af805b0e7d 0x4640438165030a 0x21e0048751063a 0x29e3d5838f0f4d) (w 0xdc402680870001 0xb9418e40d389fe 0xb9206ac23d009a 0x35400040d7847a))) (q (q (w 0x46c25740d381a6 0xe3c3af40d58716 0x29e05382970ec6 0x1e6161836900f2) (w 0xc7404380bd0ce1 0x34c00088fb009a 0xdc4406804d00f2 0xaac18b407989fe)) (q (w 0x41c4a182d303de 0x24d2069c23f0232 0x2438c80bd11f6 0x13404e831d01a6) (w 0x1e615e800100f2 0x1184047823d010d 0x1e40268751063a 0x29e0538056810f))))) (q (q (q (q (w 0x116c1b9855503a9 0x1b9c38b85d50ba6 0x5cc3f78057014e 0x15e026808706ea) (w 0x31c043c31d0001 0x13402b823f11fe 0x1e3202bc2bd00f2 0x1ce43b2879102d2)) (q (w 0x4640ae815b0316 0x35c0044079863a 0xc74059801500f2 0x19c203cc057009a) (w 0x29e056889711f6 0x2055c1930155 0x2cc043407980f2 0x15c02680790b2a))) (q (q (w 0x1ff43384057857a 0x21e026878480f3 0x29e053847501d9 0x10d408c89eb0f11) (w 0x2b604c8641042e 0x1e1c056887702c5 0x7ec03184b301da 0x1c14387885f105e)) (q (w 0x61c14b809d0bba 0x13418e86270ea2 0x27604385330f1a 0x2b63e380a90e71) (w 0x64c00481190121 0x2b2055c31d0156 0x27405587390312 0x21e0438533009a)))) (q (q (q (w 0x118418880a70ea1 0x13418e84ff010e 0xc1430684ae810f 0xb4c16b805105ce) (w 0x2f40048119013b 0x21c11f8595011e 0x15e02b804d063a 0x21e16a82fd069d)) (q (w 0xb0a053c4bb040d 0x27202bc04d00ae 0x7bc1a7409d847e 0x15c0004087810e) (w 0x276003809c80af 0x16c02481a5036d 0xb4a02dc16302ba 0x15c3c740ab943a))) (q (q (w 0x9041fd858e80af 0x2460c58090815b 0x9ea03cc23d00f1 0xfbc2f440d39166) (w 0xae10f802a81af 0x134424283cd0a31 0x35c14e81c10056 0x72400181f5122e)) (q (w 0x66c114800511a6 0x30c0338821119e 0x22408583070112 0x129c42889068057) (w 0x2242c782830b52 0x18a430d881e81af 0x134418c40f78c42 0x22407b82d90272)))))) (q (q (q (q (q (w 0x364037812c81ef 0x1f2c142844f04ae 0x14c429a85e70bca 0xc7c1cb840d0b22) (w 0x226408686070ae2 0x1a4432d886b0cae 0x1554195868d0d1e 0x1884314861b05d2)) (q (w 0xc3c309406f8b9e 0x3662d384d1056a 0x1d5439e806f0f45 0x35c11680f70ed2) (w 0x15dc11d89e101b2 0x5940cd87850056 0x19c4678821076a 0x22407980c30216))) (q (q (w 0x66c1c6402b910e 0x2104044406f8112 0xac08e888681af 0x90c4df81ca8057) (w 0x234a07bc0890696 0xb2c14140ff800a 0xd644d680f701fe 0x112c25183eb0046)) (q (w 0x3242378449015e 0x94a015c0890056 0xac22040af8736 0x49c0c8816081ef) (w 0x140018089024a 0x100420a89aa81ff 0x741ac80ff126a 0x11bc224844b0046)))) (q (q (q (w 0x1401580f70192 0x19c0b1401d8112 0x245a00ec01d0186 0x26c257402b870e) (w 0x6c40ff409b8112 0x221a07bc0890546 0x11bc039401d803a 0x76044801d0192)) (q (w 0x1e3c3a889e106c1 0x5941da806f003a 0x20843c38785119e 0x1be04480c300ce) (w 0x1ce3e083610ec5 0x184c30a859100f9 0x1be037888680fb 0x1884212842904a9))) (q (q (w 0x3241fa891081ff 0x39c1dd410180de 0xb7c428834b070e 0x32400288f506b6) (w 0x39e080808900de 0x2622083c90f0111 0x243c010844b07d6 0x1d40d9410b8112)) (q (w 0x1474257811300c2 0x26fc1d1839f08e2 0x134408583490dde 0x1bc064801d0112) (w 0x1e42030c0e70202 0x1884312861b0082 0xafc080801d0083 0x112c227806101ce))))) (q (q (q (q (w 0x7603780c906b6 0x204c28b84a70775 0x244403388cf0896 0x1bc064808906b6) (w 0x2224007401d803a 0x1772007c78d0f22 0x1b543ea8529034e 0xf041e2868b0d1e)) (q (w 0x14cc11085f30fb6 0xa5c31286290c36 0x112c1f6898880c3 0x86044890f0042) (w 0x224010834504e1 0x2444200806f0192 0x32400e82df000a 0x141df401d80de))) (q (q (w 0x16002802e80df 0xdb41c580650775 0xbe2f084890012 0x188431483e70ed1) (w 0x4e41e5879080eb 0x18a43c2862100ea 0x1d40f7894280eb 0x205415380090382)) (q (w 0x54c0c884b309a2 0xbc06b851902ca 0x2f400e828504c6 0x16a442881590166) (w 0x221c2c585910112 0x144c33285b8805f 0x6ec257815f09a2 0x26c442a8065037a)))) (q (q (q (w 0xbc13e80090252 0x221c05e801d0112 0x10da017c58b0b52 0xa5c22c832d0d56) (w 0x1e3c31286290c36 0x144c1dd85e9069a 0xf5c2c3875102ca 0x12bc0af89e110a2)) (q (w 0x1944a9895f0962 0x9d43c3811b0716 0x74044802f0012 0x1e1405980bd0132) (w 0xe42017c88702b2 0x7400440758236 0xbc443807501cf 0x3bc1a5402f815a))) (q (q (w 0x134426784cd13e2 0x22413a81290952 0xfd42c780ad003a 0x2426780e881df) (w 0x7404480ef11e6 0xbe01783f5015a 0x2b63c484fb0ee9 0x3a60178441018e)) (q (w 0x186c29982970be5 0x211c28c40ef8c52 0x23d413841018112 0xbc220808901d2) (w 0x1f6c16d873c805f 0x227c3bd40e98652 0x44644f87b08217 0xc9a085c10b09fa))))))) (q (q (q (q (q (q (w 0x1fe4382842f1002 0x224433c80ff0fd6 0x223c27e85330ef6 0x1b9c38b82a481ff) (w 0x1174370889d0faa 0x189430d889f10ae 0x14842aa85330c42 0x1c08f81e8824b)) (q (w 0x12bc26683fe824f 0x23ca094c0890962 0x12a2095c8f506f2 0x26a2096c0891246) (w 0xc9c2eb834d07ae 0x1b5440087d5139a 0x189430d87170e3a 0x12a209cc5330a42))) (q (q (w 0x4fe1f5813d8756 0x41a095c3870255 0x20409581eb099e 0x221c04480e70182) (w 0x47c18640c1815a 0xe2c073c12d095e 0x2242688007003a 0x4ae0608887005e)) (q (w 0x221c017801d01cd 0x39e060838b000e 0xd62a0803506f9 0x12e18a804b0671) (w 0x1c5c400877f0f19 0x18843128791021a 0x1f0403887bc825b 0x8b43108625025a)))) (q (q (q (w 0x12c16a82d705b2 0xd40de81bb053e 0x25c024805d0366 0xd5422283bb07ae) (w 0x21441a5890f0a3e 0x304017801d0112 0x12644380bb0966 0x3da025c1390725)) (q (w 0xeec02e81b306f6 0x246c06b83550a7a 0x12423788510696 0x3041c5812b005e) (w 0x39c26984cd099e 0x12644380bb0112 0x133402488f50695 0x221c04480e7099e))) (q (q (w 0x12e2c9804a8093 0xde310861b006d 0x10b2024c0490159 0x1b742b7405d88da) (w 0x1c6310861b0a96 0x186c2aa824b064d 0x84c4338960812f 0x2ee2688807037e)) (q (w 0xc1c26888070aca 0x45c0a840c18112 0x58c23d893e81cf 0x3de02480bd022e) (w 0x2408d838b0251 0xbc024801d01ee 0x204289810281ef 0x58c004815d08f6))))) (q (q (q (q (w 0x3dc063885500ea 0x1104024801d0112 0xee4045881280eb 0x7423d844d11fe) (w 0x1d400e8009018e 0x3b418640818092 0x31c040800700ca 0x124017801d00ea)) (q (w 0x18a430d80e8803b 0x18a430d821c805f 0xbdc0fe82c68093 0x206115808880eb) (w 0x994348828d0f1d 0xea44f085530f22 0xf4c0d481330f0a 0x14740b282bf0242))) (q (q (w 0x11c08380410112 0x12a4257843d0776 0x26b4227808103d6 0x278403e40418112) (w 0xf4c0d481350f0a 0x1f604482bf0242 0x119408980750365 0x7cc3c7807d0f06)) (q (w 0x12bc21e83bb008e 0x8ac48781eb0952 0x26b402080bb0a3a 0x14640448471089e) (w 0x13f43bd40418112 0x113c07f8110808f 0x214c1838917111e 0x12a41bf80890082)))) (q (q (q (w 0x2e41bf810a80eb 0x223c22780750822 0x214c0448307122e 0xc1c48b80c10082) (w 0x22428c80890082 0x155429080708083 0x1d634f804080e3 0x10403a83eb10a1)) (q (w 0x164c023407d8112 0x49a023c85300fe 0x173404b407f8716 0x3fc29987b100e2) (w 0x11c4298041077a 0x249a023c07d111e 0xf3403a83f311c2 0x1f4020805910a2))) (q (q (w 0x1a7a023c089008e 0x21441e486f5082a 0x2b404480470082 0x249c20a89008083) (w 0x1bd420a8444808f 0x8ac28c40598762 0x1041fa84a90112 0x1c4115813c80e3)) (q (w 0x10404483f50952 0xac44284041910e 0x10405640718792 0x1e6c02587968083) (w 0x32c0d787850516 0xfdc25083bb0032 0xd2c1aa88f5088a 0x12cc00e81070a3e)))))) (q (q (q (q (q (w 0x10426684cf09a2 0x743c040758112 0x1e442aa803680fb 0x14c43c785e90b22) (w 0x36c3c2837d13c2 0x6406581ad035e 0x11141fb84a10776 0x741a5835511ea)) (q (w 0x243428f84d10966 0x22402084cf099a 0x1d61428075006f 0x22402084cf121d) (w 0x3d42aa87a28103 0x17640a583250ae2 0x1f5444c82d70eea 0x1a3c34882470cbe))) (q (q (w 0x150419681bd0d16 0xdf44f085cf0a62 0x36c0348785006e 0x32c0d681af01ba) (w 0x128c1dd80550032 0x111404c83f70942 0x186c1a5835511ea 0x134400e86250c52)) (q (w 0x1d426984cd099e 0x104040851f02ca 0x67c1a540198112 0x13342678019121e) (w 0x22200cc0890082 0x6402080378d4a 0x10643589408033 0x186c29985d90e0e)))) (q (q (q (w 0x221a02ac6210c4a 0x12841dd40198032 0x6600c80ac80d3 0x249a03ac55b10a1) (w 0x1f5c01740818142 0x66c0c8816511da 0x22400c819d0f0a 0x1dc446b87a08117)) (q (w 0x65404440978f7a 0x2b62a4851c8143 0x22205dc22106c1 0x60c39a40cb84e2) (w 0x56400c40db82f2 0x3a60ac878481bb 0x164c13980eb0f6d 0x14aa02ac055064a))) (q (q (w 0x1a2c03086d5038e 0x1d2c3ed84070a42 0x1d4402a87bf0f36 0x59421186250966) (w 0x1e14070819b0322 0x22400c8197033a 0x113c0074061803a 0x1e1407080610a32)) (q (w 0x5940c88197033a 0x6400e80890c52 0x18c00b40618196 0x5e00c8089107a) (w 0x12cc27783a700aa 0x3a400e80e10f22 0x14742388403029e 0x224030851f1426))))) (q (q (q (q (w 0x3aa02ac0cb0032 0x1543c740618666 0x186c4f0835c80ab 0x1e14070878f0c52) (w 0x11c40b2819b033a 0x211c080851d089e 0x15400c801d0112 0x1d2c1f2873480ab)) (q (w 0x32e310862904e6 0x1462007c629001d 0x3ae02a8089123e 0x12bc21e81550775) (w 0x6ac28e80190952 0x3ac02a80890456 0x247c075c44100ab 0x2b2076c0890a32))) (q (q (w 0x6404481a3123e 0x2b607580ed00aa 0x12b408e808b0f1d 0x144c24480e10822) (w 0x6400e8089032e 0x25e4100408b889e 0x1e1405683070116 0x15400c808902b2)) (q (w 0x233a02ac0eb01da 0x314010408b8162 0x20ea010c3450032 0xf0422e8559049e) (w 0x23b410d82b70bb2 0x18943c0853301de 0x226434787d5003a 0x18a430d832d0d22)))) (q (q (q (w 0x27840e7878f0e72 0x1d440b2819b006a 0x23d428f80210132 0xd7c236835500ba) (w 0xbec0ac878501c2 0x7402a80890032 0x1d22010c93d0f0e 0x55c03440358196)) (q (w 0x6447a84450a32 0xd54044846d0042 0x224236851f00aa 0x2ec3b6405d80aa) (w 0x1e140c8816505d2 0x1cd40448019033a 0x1e140cd819105d2 0x1a60448019033a))) (q (q (w 0x5943a5822100e5 0x6743c2819b032e 0x432039c0890032 0x1cc3da406980d2) (w 0x12cc268875100d2 0x1a60448019032e 0x1a428c844f11d9 0x1f54346886b0042)) (q (w 0x74070832d0d1e 0x66c4f086290c36 0x640cb819d0f0a 0x1e3c02e81650112) (w 0x1ce06080a080d3 0x57c0ae806712a9 0x13444f884a30942 0x7404482fb1292)))))))) (q (q (q (q (q (q (q (w 0x1a402a83470032 0x12941dd40a18042 0x2524010801902be 0x224034851f06da) (w 0x3c3c740ad80aa 0x384056806301b6 0x1e1422784d30ea2 0x2240ac851f1292)) (q (w 0x8402a8019003a 0x82007c0a100d2 0x86050805d00e6 0x15401082fb001d) (w 0x1a32007c0190112 0x18a430d832d0082 0x6743c281650c42 0x162a010c0890032))) (q (q (w 0x1062f481e70572 0x1d9c17485550641 0x188401082850512 0x6743c28191003a) (w 0x16443c880890032 0x144c3a889e10082 0x66c0cb801d0966 0x22400c819d0f0a)) (q (w 0x11fc1384021801e 0x3c04480210a32 0x67428980408043 0x740448019032e) (w 0x106010800f0b4e 0x47406c825b10f5 0xc6423c897f0136 0x169c02089ad0a32)))) (q (q (q (w 0x6740c8800f0042 0x202010c0890032 0x144c01083cf0202 0x24f43c3800f0112) (w 0x15c42aa87908083 0x1a4444c81e50a62 0x134403e8289065a 0x8400785130082)) (q (w 0x27840b281970ea2 0x1e14314861b0336 0x1060448019033a 0x3c02089ad0881) (w 0xac05c40558112 0x10428c8479135a 0x1540108089001e 0x1f1c1e187848043))) (q (q (w 0x24f43d6801902b2 0xe9c00b874102ee 0x100c48b87b90eda 0x11bc49e803d05da) (w 0x120c28e875108fe 0x3c04480210a3e 0x22401082c0802f 0xb8a007c017001e)) (q (w 0x3c1de822101ca 0x3c03a8088802f 0x17cc00b84068043 0x36c01a802b8442) (w 0x74314861b01c2 0x3c04483d1077a 0x840a780e901a2 0x22425983cd0032))))) (q (q (q (q (w 0x242438a4021801e 0x144400c80210ea2 0x144441f800f0112 0x8600780890a2a) (w 0xef4314861b0055 0x7406880e1001e 0x243c1f689008057 0x22400783c910a2)) (q (w 0xf60ce851a806b 0xaa020c90f0a35 0x123c092402b8306 0x1d2c3a382730096) (w 0xf4401587490e86 0xd60078089006a 0x3c04483c9121d 0x6401e80888097))) (q (q (w 0x1d4c0308732807b 0x65c3a687630eb6 0xf4400c801d0322 0x146c3c2800f0112) (w 0x12c01e8785006a 0x3a01ac0210112 0x162025c08900e2 0x145c01080350792)) (q (w 0x3c4288089001e 0x3c1e480410112 0x24f43c380210112 0xa24174874c8043) (w 0x1bcc34987db0656 0xef4314861b063e 0x11a01ac221001e 0x2242378851079a)))) (q (q (q (w 0x86220800f0042 0x1063a381410f3d 0x11e3a380170ebd 0xc7c16e82210e79) (w 0x1c3443588990c0e 0x186c2c985db0e0e 0x3c1de86210c4a 0x5c3b040558aaa)) (q (w 0x7407080550e92 0xde01b800e80ab 0xf241a5890f027d 0xdc0078089079a) (w 0xb7402440378042 0x126399873d0512 0x3c04486a50041 0x2241e6827080b3))) (q (q (w 0x154023405d801e 0xa2c007808907a2 0x1d340be803480c3 0xccc00b40638e66) (w 0x5e3b080dd0f0a 0x384189822f008d 0x3c04483d100c2 0x18600e80370f0e)) (q (w 0x184023809f00a9 0x7406e878501c2 0x3c04483d1006e 0x65c185404780ba) (w 0x3c1e48019008e 0x1e62023c0590112 0x11c3a4801d002e 0x5e007808907a2)))))) (q (q (q (q (q (w 0x5c023c1970115 0x3c42880e70012 0x8400c80d50112 0xac3a5401780b2) (w 0x5c007808907a2 0xac06e87848057 0x2402380170ec6 0x224007885101ce)) (q (w 0x164010801901aa 0xae1d684ae802f 0x8400c8017023a 0x78200bc00f00b2) (w 0x1d4c3af87550856 0x189430d818d0bb6 0x25c3cc4047803a 0x1a3c33b87d5008e))) (q (q (w 0x38401787870d16 0x6440cb80f3023a 0x146c03b878502ca 0x164420d8415007a) (w 0x5c37a88510096 0x1641e483d1079a 0x3c00c801d0112 0x12200bc0370042)) (q (w 0x1e1c03180a5006a 0x640c88165006e 0x5043c9402f8112 0x74020802f0e76) (w 0xbe0b2800f077a 0x1efc3b980a5055d 0xbc3cd87630f46 0xdc3c380190322)))) (q (q (q (w 0x3c04483d1003a 0x164177401d80ba 0x640748017003a 0x47402c802a803b) (w 0x840078019003a 0xf241e68484803b 0x2242688017001e 0x35a007c01d0042)) (q (w 0x5c00781970906 0x3e00c80890042 0x5c43ae816d0ef1 0x661a285de802f) (w 0x143200ec0071339 0x3c24c4021801e 0xbe00784968057 0x127a01ac00f0875))) (q (q (w 0x3c4ab4037801e 0x60078000807b 0x132020c00f0151 0x3c0094047801e) (w 0x3e00780568027 0x3e2024c0b50a31 0x1c066404b85ee 0x46402d404d8006)) (q (w 0x15e1a0804680ab 0x107412e80e30129 0xb4c02281450286 0x1e087800705aa) (w 0x572009c8850025 0x412022c16311c6 0x1fec4e6405982ce 0xc5c09d84ae80b7))))) (q (q (q (q (w 0x28ac11f809d060a 0x8d2030c2ab00bb 0x2c2c2857f049e 0x232a031c6270c46) (w 0x1a6268896111c2 0xcc2038c2a704fd 0x1ce11e80ab01a6 0xeea03ac5930319)) (q (w 0x1f628a80778736 0x4c402cc0590501 0x20606281150052 0x166062811500b1) (w 0x9840f382050381 0x187400040898bd2 0x7cc02881268117 0x65c422409583e2))) (q (q (w 0x184c2d78850812f 0x164411b409b8a32 0x6fc2d880ce813b 0xb4c29382d0813f) (w 0xcf4184833a8143 0x8443480328153 0x5342f5402188ae 0x2c61b587a4815b)) (q (w 0xa8c3f280f9067d 0x7cc1808246816b 0xe616a82d30072 0x63c03688b30151) (w 0x1b608482ff05aa 0xb544ea804f04dd 0x11bc10a80cc809f 0xd1c1bb83508153)))) (q (q (q (w 0x8e411f80ad0a86 0x1f9407e88a48173 0x8fc17b82ad0072 0xcfa05dc239047a) (w 0x5bc05840c181fa 0x304046875d0ef2 0x8200bc165002e 0xab43c480fd13da)) (q (w 0x2ec01f4021807e 0x287405b82750186 0x2c618e8000811b 0x23650e80c3011a) (w 0x2ee50e80c30161 0x1d443c680210f0d 0x5c000861d0f16 0x26411f808d0176))) (q (q (w 0x32405b82750186 0x48c01c4017943a 0x12c3f281a9047e 0x8e450e80170186) (w 0x82c05c4021847a 0xe7c1194039847e 0xe426886150952 0x27e41ff804b0042)) (q (w 0x8fc13a80170c3a 0x8611e8a1d0192 0xd9c3b2844f025d 0xa1c16582f50bd2) (w 0x8415683390f22 0x27e43c6878707fe 0x26411f861d0eea 0x287400b80c90186))))))) (q (q (q (q (q (q (w 0x5e000823d04ea 0x2c2010c1e30171 0x5e50e80c3002e 0xe627182fd05c1) (w 0x12e23489a50199 0x1e22046c10f01e1 0x1ee3c6878700f6 0x2de3a882910f15)) (q (w 0x1ea027c051009d 0x31c19a8099045a 0x12402740b9847e 0x21441a180650776) (w 0x115c3c589f90bd6 0x43a887870c3a 0x8e411f80b9089e 0x2cc063800304ea))) (q (q (w 0x81a027c279002e 0x1e2c05b8187131e 0x22e3a887870116 0x8fc063807f009d) (w 0x13ac003404f802e 0x2a605485e8800f 0x12402989010199 0xfc054826d110a)) (q (w 0x8f400b804f0006 0x12611c8275047e 0x2b402480210671 0x8611c8275047e) (w 0x37c00c85430bd5 0x4dc08f81b50c2a 0xab404382bb011a 0x6d200cc2f70676)))) (q (q (q (w 0xd041c4804b000e 0xc00c81bb03c6 0x1e17b833b055a 0x33442384d1079d) (w 0x1c13688850136 0x8417b82ad01fa 0xc11c823d047e 0xe13a804f002e)) (q (w 0xa02003c04f0162 0x8fc0e082a704be 0xfa00bc0070472 0x1e0c0218019833a) (w 0xc6c3c282690016 0x17ac1ab89d48043 0xa419c866f0022 0x115c23087870f1e))) (q (q (w 0x1e2c1b28751089e 0x1e0c17b8043033a 0x119c05040118016 0x1b1c10185211002) (w 0x27c01e859113aa 0x59431386230062 0x2c3c182f70086 0xbdc14a403d8f1a)) (q (w 0x66439c803d0422 0x44021819d0f16 0x1e0c17b80290672 0x14cc3c7403d8016) (w 0x86401e816b0082 0x1ce40b280290672 0x10c0ce878b0332 0x44005878305ee))))) (q (q (q (q (w 0xbdc04e8030807b 0xab2020c00b0f06 0x1d441478041004a 0x1e2c0cc873906ca) (w 0x1e0c17b8043033a 0x9a418d87850016 0x17c1eb80a28083 0x1043c783190966)) (q (w 0x10c0ce878b02ca 0x44005878305ee 0x1e1401e8787014a 0x9a41b287510636) (w 0x941018a2e8083 0x29c3c48a27012a 0x1e1c05280410f1a 0x8417b8011007a))) (q (q (w 0x63c0ce87650f16 0xd94021875102ca 0x9a418d87850f06 0x463ba861d0016) (w 0x47430a82b300ed 0x58c10789850046 0x16bc472802d0502 0x1ac018823d0006)) (q (w 0xbdc03682a30fea 0x2c3c1861d008e 0x4240d087648007 0x86005878301e6) (w 0xb4c11e82751239 0x47401087888047 0x2dc3c381870046 0x1e0c00a80290ea2)))) (q (q (q (w 0x8e3c284ff0016 0x64c36380bf0e71 0x8401580b70d72 0x12ec02c878707be) (w 0x243b288cf0302 0x45408487890c82 0x188c079811d0232 0xc3c2800b0f06)) (q (w 0x13c007402589fe 0x8f447281630186 0x1874011802505a6 0xc3c6800b0f06) (w 0x264022402389fe 0x5444b40318116 0xf6059816311ca 0x20c00280550011))) (q (q (w 0xc450280291026 0x1e143c6848d007a 0x1e0c17f84ff0006 0x15445340058016) (w 0x281401488130106 0x190402240298f0a 0x2c3c1802900fe 0x1c400740298006)) (q (w 0x19c472823d001f 0x1e2401480b302c6 0xbfc27f861d000a 0x1e0c17c82fd0382) (w 0x2dc01040058016 0x1e2404780150f0e 0x1408e82cb004a 0x8c17f87650302)))))) (q (q (q (q (q (w 0x1e0c27f80030f0a 0xa0a001c78d0016 0xbf416581c10392 0x16005878305f2) (w 0xe430a80af0019 0x1e0c16880a10412 0x18744fc88510016 0x17844838280801b)) (q (w 0xdfc30985190b6a 0x1b0401580370966 0x8b411c85850df6 0xf7c0028521001a) (w 0x58441080810f0e 0x1e2432088e50012 0x3cc08e8119022a 0x21443c686270c46))) (q (q (w 0x2c3c1861d13f2 0x3622c807a800b 0x13c3c380690f1e 0x23940b188130132) (w 0x188c169822d047a 0x2c3c180970ea2 0x1fc0064021800a 0x13c32087870f1e)) (q (w 0x23940b188130132 0x1e0c311822d047a 0x16c3c7400d8016 0xf7c01a82c50d62) (w 0xd341a183530a42 0x14403f83bb0f12 0x58c04c80c30c82 0x1e3400587830c4e)))) (q (q (q (w 0x23c16b890b0f0e 0xbe417e81c1001a 0x1d4442880050042 0xc3c5809713f2) (w 0xe00587830c3a 0x2f4320805100b9 0x250c102816302be 0xbdc11f808f04d6)) (q (w 0x1600587831456 0x194472864100f1 0x2c3c1800500ce 0x8fc04782270006) (w 0xe00587830006 0x1611f808f0609 0x148429581d700c5 0x22240fb80fb065e))) (q (q (w 0xa8c14e87850382 0x70c3a880750f1e 0xa0c142801503b6 0x1e04313861d04fe) (w 0xf7c3b28791097a 0x341168026801b 0x19743fd87d50df2 0x1b0c35f86bd0d26)) (q (w 0x1bc3c383df0056 0x1e4425e86270c46 0x143c6816102ca 0x2447281090eca) (w 0x4543c481190c82 0x1e0c3c080f3023a 0x8c2002c7750016 0x3630e878b016e))))) (q (q (q (q (w 0x1c142825904f9 0xe542c8878f0126 0xbc304836f0c16 0x1ab432c887d10d6) (w 0x1e0c31180330d6a 0x18741ef80990016 0x99c0444015897a 0x1c16982d70662)) (q (w 0x5422784590f1e 0x64439c87651112 0x1fc3c4800d0e5a 0x1e4400587830aee) (w 0x1e1c04c87850ea2 0x594320803b018e 0x1e0405e88e502be 0x8140288060801b))) (q (q (w 0x343c689431456 0x31c32088e502be 0x1e040058783017a 0x704007878a801b) (w 0xb5c19882050cce 0x2394055823d01a6 0x5741c8816300ce 0x2c3c1861d001a)) (q (w 0x6405a400d8f02 0x2c3c1861d008e 0x19c03988e4801f 0x244059839102c6) (w 0xc002800f001a 0x1dd400587830f02 0xbdc05a40038022 0x225418e40058fca)))) (q (q (q (w 0x11c23780568017 0x704009804d03ba 0xc7430e803f0012 0x2600f8003028e) (w 0x21400582d105e6 0xc0a3831d058e 0x2e13c82d704f2 0xbdc13c801d0011)) (q (w 0xbc400582f3059a 0x260018147063a 0x9dc00489850671 0xc0a3831d003e) (w 0x187416780468013 0x2e0018147063a 0xc7430e8007008d 0x2a003c003028e))) (q (q (w 0x51c44580070012 0xc19187810006 0x264c98002800f 0xc74004861d008d) (w 0xf52005c003028e 0x6c03b83a1048a 0x83c4c281cd12e6 0xb41ce81d901fa)) (q (w 0x9fc140803f055a 0x6c03e400d8546 0xdec4c281cd12e6 0x28bc0dd8005128a) (w 0x28bc09b82bb0546 0x5a007c2a30376 0x34396800f005a 0xa0413f89b30472))))))))) (q (w 0x1c00582a3000a 0xc0a3831d0012 0x400181471116 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h103 h119
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u95 := (R u127 (R u119 Z3261 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u103 Z2840 103) 119) 127)
  have u117 := (R u127 (R u119 (R u103 Z2846 103) 119) 127)
  have u115 := (R u127 (R u119 (R u103 Z2849 103) 119) 127)
  have u87 := (R u127 (R u119 (R u103 Z2852 103) 119) 127)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u97 := (R (R Z4021 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u114 := (R (R Z4027 u23 23) u87 87)
  have u51 := (R (R (R Z4028 u23 23) u87 87) u115 115)
  have u53 := (R (R (R Z4029 u23 23) u87 87) u117 117)
  have u56 := (R (R (R Z4030 u23 23) u87 87) u120 120)
  have u113 := (R (R (R (R (R Z2537 u81 81) u97 97) u114 114) u115 115) u117 117)
  have good : Claims4 f s1240926 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1094 18),(R Z2115 u97 97),(R u63 Z3140 63)⟩,⟨(R u65 Z434 65),(R (R Z1392 u95 95) u123 123),Z2267,Z3591⟩,⟨Z628,Z1538,Z2446,Z3848⟩,⟨Z793,(R u53 Z1860 53),Z2934,(R (R Z4017 u23 23) u87 87)⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1202 56),(R u98 Z2161 98),(R u63 Z3239 63)⟩,⟨Z519,Z1426,Z2307,Z3644⟩,⟨Z665,(R u63 Z1569 63),(R u53 (R u51 Z2499 51) 53),Z3878⟩,⟨Z815,(R u98 Z1942 98),(R Z2989 u50 50),Z4063⟩⟩,⟨⟨(R u1 Z213 1),Z1277,Z2205,Z3318⟩,⟨Z554,Z1464,Z2342,Z3739⟩,⟨Z719,(R u34 Z1723 34),(R (R (R Z2695 u114 114) u115 115) u120 120),Z3907⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u56 Z2027 56),(R u63 Z3025 63),Z4167⟩⟩,⟨⟨(R u103 Z333 103),(R u82 Z1325 82),Z2242,Z3462⟩,⟨Z601,Z1510,Z2368,Z3805⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1800 34),Z2799,Z3938⟩,⟨(R u82 Z1008 82),Z2077,Z3113,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1109 82),(R u34 Z2128 34),Z3200⟩,⟨(R u65 Z447 65),Z1400,Z2273,Z3613⟩,⟨Z647,Z1542,Z2458,Z3860⟩,⟨Z797,Z1887,(R (R (R Z2959 u113 113) u123 123) u125 125),(R (R Z4024 u23 23) u87 87)⟩⟩,⟨⟨Z146,(R (R Z1232 u87 87) u120 120),Z2175,(R u63 Z3246 63)⟩,⟨Z531,Z1430,(R (R Z2323 u111 111) u125 125),Z3706⟩,⟨Z671,Z1629,(R (R u51 Z2615 51) u55 55),Z3882⟩,⟨Z819,Z1955,Z2994,Z4077⟩⟩,⟨⟨(R u65 Z232 65),(R Z1286 u81 81),(R (R Z2219 u111 111) u123 123),Z3331⟩,⟨Z558,Z1473,Z2348,Z3759⟩,⟨Z725,(R u98 Z1739 98),(R u53 Z2719 53),Z3916⟩,⟨Z951,(R u103 Z2039 103),(R u63 (R u51 Z3035 51) 63),Z951⟩⟩,⟨⟨(R Z347 u87 87),Z1341,Z2252,Z3488⟩,⟨Z612,Z1516,Z2374,Z3827⟩,⟨Z780,(R u34 Z1815 34),(R u56 Z2872 56),Z3945⟩,⟨Z1023,(R Z2089 u33 33),(R (R Z3120 u123 123) u128 128),Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1119 82),(R u98 Z2145 98),(R (R Z3225 u125 125) u128 128)⟩,⟨Z460,Z1407,Z2281,Z3617⟩,⟨Z653,Z1549,Z2472,Z3864⟩,⟨Z807,(R u34 Z1906 34),Z2965,(R (R Z4033 u23 23) u87 87)⟩⟩,⟨⟨Z176,Z1248,Z2183,(R u63 Z3267 63)⟩,⟨Z543,Z1437,(R (R Z2328 u111 111) u125 125),Z3721⟩,⟨Z694,Z1643,Z2647,Z3886⟩,⟨Z823,(R u119 (R u103 Z1990 103) 119),Z3004,Z4121⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),Z2224,Z3339⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),Z2358,Z3763⟩,⟨Z749,(R u51 Z1766 51),(R (R u53 Z2726 53) u55 55),(R (R Z3922 u23 23) u87 87)⟩,⟨(R u18 Z971 18),(R u103 Z2046 103),Z3085,(R u18 Z971 18)⟩⟩,⟨⟨Z382,Z1367,Z2256,Z3517⟩,⟨Z617,Z1527,Z2381,Z3831⟩,⟨Z784,(R u98 Z1829 98),(R u56 (R Z2881 u55 55) 56),Z3959⟩,⟨(R (R (R Z1071 u81 81) u87 87) u117 117),Z2096,(R u63 (R u53 Z3126 53) 63),(R (R (R Z1071 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1182,(R u98 Z2154 98),(R u63 Z3233 63)⟩,⟨Z512,Z1414,Z2299,Z3633⟩,⟨Z658,(R u63 Z1557 63),(R (R Z2482 u111 111) u128 128),Z3874⟩,⟨Z811,(R u34 Z1922 34),Z2971,Z4048⟩⟩,⟨⟨(R Z193 u66 66),Z1262,Z2195,(R u63 Z3271 63)⟩,⟨Z547,Z1441,Z2332,Z3733⟩,⟨Z703,(R (R Z1654 u95 95) u128 128),(R u56 Z2664 56),(R (R Z3900 u23 23) u87 87)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u119 (R u103 Z2003 103) 119),(R Z3017 u114 114),Z4132⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u82 Z1316 82),Z2233,Z3439⟩,⟨Z591,Z1500,Z2363,Z3787⟩,⟨Z761,Z1781,(R u56 (R u53 Z2757 53) 56),Z3929⟩,⟨(R u82 Z997 82),Z2065,Z3093,(R u82 Z997 82)⟩⟩,⟨⟨Z404,Z1381,Z2261,Z3574⟩,⟨Z624,Z1533,(R u63 Z2394 63),Z3837⟩,⟨Z789,(R u98 Z1840 98),Z2918,Z3972⟩,⟨(R u18 Z1077 18),Z2106,(R u63 Z3136 63),(R u18 Z1077 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1103 82),Z2117,Z3177⟩,⟨(R u65 Z437 65),(R (R Z1393 u95 95) u123 123),Z2268,Z3593⟩,⟨Z634,Z1539,Z2450,Z3849⟩,⟨Z794,(R u53 Z1872 53),Z2935,(R (R Z4018 u23 23) u87 87)⟩⟩,⟨⟨(R u65 Z130 65),Z1222,Z2170,(R u63 Z3240 63)⟩,⟨Z520,Z1427,Z2309,Z3651⟩,⟨Z666,(R u63 Z1572 63),(R u51 Z2597 51),Z3879⟩,⟨Z816,(R u98 Z1943 98),(R Z2990 u50 50),Z4064⟩⟩,⟨⟨(R u65 Z221 65),Z1280,Z2211,Z3325⟩,⟨Z555,Z1470,Z2343,Z3741⟩,⟨Z721,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2696 u114 114) u115 115) u120 120),Z3908⟩,⟨Z917,(R u56 Z2028 56),(R u63 (R u51 Z3029 51) 63),Z917⟩⟩,⟨⟨(R u103 Z335 103),(R u82 Z1329 82),Z2243,Z3463⟩,⟨Z604,Z1512,Z2369,Z3806⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1801 34),(R (R (R Z2800 u114 114) u117 117) u120 120),Z3939⟩,⟨(R u82 Z1009 82),Z2080,Z3117,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1113 82),(R u34 Z2131 34),Z3201⟩,⟨(R u65 Z449 65),Z1401,Z2275,Z3614⟩,⟨Z648,Z1545,Z2459,Z3861⟩,⟨Z804,(R u103 Z1893 103),(R (R (R Z2960 u113 113) u123 123) u125 125),(R (R Z4025 u23 23) u87 87)⟩⟩,⟨⟨Z158,(R (R Z1233 u87 87) u120 120),Z2177,(R u63 (R Z3247 u55 55) 63)⟩,⟨Z539,Z1432,(R Z2324 u111 111),Z3716⟩,⟨Z690,Z1630,(R (R u51 Z2616 51) u55 55),Z3883⟩,⟨Z820,(R u103 Z1985 103),Z2995,Z4078⟩⟩,⟨⟨(R u65 Z233 65),Z1288,(R (R Z2221 u111 111) u123 123),Z3333⟩,⟨Z559,Z1479,Z2349,Z3760⟩,⟨Z745,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u53 Z2721 53) u55 55),Z3917⟩,⟨(R (R (R Z965 u81 81) u87 87) u115 115),(R u103 Z2041 103),(R u63 (R u51 Z3036 51) 63),(R (R (R Z965 u81 81) u87 87) u115 115)⟩⟩,⟨⟨Z353,Z1364,Z2253,Z3493⟩,⟨Z613,Z1519,Z2375,Z3828⟩,⟨Z781,(R u98 Z1826 98),(R u56 Z2875 56),Z3946⟩,⟨(R u53 Z1043 53),Z2091,(R (R Z3122 u123 123) u128 128),(R u53 Z1043 53)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1120 82),(R u98 Z2148 98),(R (R Z3226 u125 125) u128 128)⟩,⟨Z472,Z1410,Z2283,Z3619⟩,⟨Z654,Z1550,Z2474,Z3866⟩,⟨Z808,(R u34 Z1910 34),Z2966,Z4034⟩⟩,⟨⟨Z184,Z1251,Z2191,(R u63 Z3268 63)⟩,⟨Z544,Z1438,Z2329,Z3722⟩,⟨Z699,Z1644,(R u56 (R u51 Z2652 51) 56),Z3895⟩,⟨Z824,(R u119 (R u103 Z1996 103) 119),(R Z3013 u114 114),Z4122⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1303 18),Z2228,Z3341⟩,⟨Z587,(R (R Z1496 u95 95) u125 125),Z2359,Z3764⟩,⟨Z751,(R (R Z1768 u33 33) u39 39),Z2753,Z3923⟩,⟨(R u18 Z972 18),Z2052,Z3087,(R u18 Z972 18)⟩⟩,⟨⟨Z385,Z1369,Z2257,Z3553⟩,⟨Z618,Z1528,(R u63 Z2385 63),Z3832⟩,⟨Z786,(R u98 Z1836 98),(R u56 (R Z2883 u55 55) 56),Z3960⟩,⟨(R (R (R Z1072 u81 81) u87 87) u117 117),Z2097,(R u63 Z3127 63),(R (R (R Z1072 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u56 Z1197 56),(R u98 Z2157 98),(R u63 Z3235 63)⟩,⟨Z515,Z1421,Z2300,Z3639⟩,⟨Z659,(R u63 Z1560 63),(R (R Z2484 u111 111) u128 128),Z3875⟩,⟨Z812,(R u98 Z1932 98),Z2972,Z4049⟩⟩,⟨⟨Z194,Z1265,Z2196,(R u63 (R u56 Z3272 56) 63)⟩,⟨Z548,Z1444,Z2333,Z3735⟩,⟨Z713,(R (R Z1655 u95 95) u128 128),(R u56 Z2665 56),Z3901⟩,⟨(R u82 Z906 82),(R (R u103 Z2006 103) u111 111),(R u63 Z3019 63),Z4139⟩⟩,⟨⟨Z328,(R u82 Z1319 82),Z2235,Z3452⟩,⟨Z596,Z1503,Z2364,Z3789⟩,⟨(R Z771 u95 95),(R u103 Z1790 103),(R u53 Z2762 53),Z3930⟩,⟨(R u82 Z998 82),Z2067,Z3094,(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1388 u95 95),Z2262,Z3578⟩,⟨Z625,Z1534,(R u63 Z2398 63),Z3840⟩,⟨Z790,(R u98 Z1841 98),Z2921,Z3978⟩,⟨(R u18 Z1081 18),Z2109,(R u63 Z3137 63),(R u18 Z1081 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1107 82),(R u34 Z2122 34),Z3198⟩,⟨(R u65 Z443 65),Z1394,Z2269,Z3596⟩,⟨Z645,Z1540,Z2453,Z3858⟩,⟨Z795,(R (R Z1874 u33 33) u39 39),Z2938,(R (R Z4019 u23 23) u87 87)⟩⟩,⟨⟨Z139,Z1225,Z2171,(R u63 Z3242 63)⟩,⟨Z522,Z1428,Z2311,Z3661⟩,⟨Z669,Z1606,(R u51 Z2604 51),Z3880⟩,⟨Z817,(R u98 Z1948 98),(R Z2991 u50 50),Z4070⟩⟩,⟨⟨(R u65 Z226 65),(R Z1282 u81 81),(R (R Z2217 u111 111) u123 123),Z3327⟩,⟨Z556,Z1471,Z2344,Z3756⟩,⟨Z722,(R u98 Z1735 98),(R u53 Z2706 53),Z3909⟩,⟨(R u51 Z926 51),(R u56 Z2030 56),(R u63 Z3030 63),(R u51 Z926 51)⟩⟩,⟨⟨(R u103 Z341 103),(R u82 Z1331 82),Z2247,Z3465⟩,⟨Z610,Z1514,Z2370,Z3823⟩,⟨Z777,(R u34 Z1810 34),(R (R (R Z2802 u114 114) u117 117) u120 120),(R (R Z3943 u23 23) u87 87)⟩,⟨(R u82 Z1010 82),Z2083,(R (R Z3118 u123 123) u128 128),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1114 82),(R u34 Z2134 34),Z3222⟩,⟨(R u65 Z450 65),Z1403,Z2276,Z3615⟩,⟨Z651,Z1546,Z2460,Z3862⟩,⟨Z805,(R (R Z1903 u97 97) u117 117),(R (R Z2961 u123 123) u125 125),(R (R Z4031 u23 23) u87 87)⟩⟩,⟨⟨Z159,Z1235,Z2179,(R u63 Z3265 63)⟩,⟨Z541,Z1433,(R (R Z2325 u111 111) u125 125),Z3718⟩,⟨Z692,Z1631,(R (R u51 Z2619 51) u55 55),Z3884⟩,⟨Z821,(R u119 (R u103 Z1987 103) 119),Z2997,Z4114⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3335⟩,⟨Z560,Z1481,Z2356,Z3761⟩,⟨Z747,Z1746,(R (R u53 Z2722 53) u55 55),Z3918⟩,⟨(R (R (R Z966 u81 81) u87 87) u115 115),(R u103 Z2042 103),(R u63 Z3037 63),(R (R (R Z966 u81 81) u87 87) u115 115)⟩⟩,⟨⟨Z365,Z1365,Z2254,Z3495⟩,⟨Z614,Z1520,Z2377,Z3829⟩,⟨Z782,(R u98 Z1827 98),(R u56 Z2878 56),Z3950⟩,⟨(R (R Z1044 u17 17) u23 23),Z2093,(R Z3123 u128 128),(R (R Z1044 u17 17) u23 23)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1121 82),(R u98 Z2151 98),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z509 u66 66),Z1412,Z2285,Z3620⟩,⟨Z656,Z1551,Z2476,Z3868⟩,⟨Z809,(R u34 Z1911 34),Z2968,Z4039⟩⟩,⟨⟨(R Z188 u66 66),(R Z1256 u17 17),Z2193,(R u63 (R u56 Z3269 56) 63)⟩,⟨Z545,Z1439,Z2330,Z3724⟩,⟨Z700,Z1646,(R u56 (R u51 Z2653 51) 56),Z3896⟩,⟨Z825,(R u103 Z1997 103),(R Z3015 u114 114),Z4123⟩⟩,⟨⟨Z300,(R u18 Z1306 18),Z2229,Z3390⟩,⟨Z588,(R (R Z1497 u95 95) u125 125),Z2361,Z3784⟩,⟨Z752,(R u103 Z1777 103),(R u56 (R u53 Z2755 53) 56),Z3924⟩,⟨(R u18 Z981 18),(R Z2063 u120 120),Z3091,(R u18 Z981 18)⟩⟩,⟨⟨Z401,Z1370,Z2258,Z3561⟩,⟨Z621,Z1529,(R u63 Z2388 63),Z3833⟩,⟨Z787,(R u98 Z1837 98),(R u56 (R Z2884 u55 55) 56),(R (R Z3963 u23 23) u87 87)⟩,⟨(R (R (R Z1075 u81 81) u87 87) u117 117),Z2102,(R u63 Z3128 63),(R (R (R Z1075 u81 81) u87 87) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u56 Z1200 56),(R u98 Z2158 98),(R u63 Z3236 63)⟩,⟨Z516,Z1424,Z2301,Z3641⟩,⟨Z660,(R u63 Z1563 63),(R (R Z2485 u111 111) u128 128),Z3876⟩,⟨Z813,(R u98 Z1936 98),Z2977,Z4056⟩⟩,⟨⟨(R u1 Z206 1),Z1273,Z2198,(R u63 (R u56 Z3273 56) 63)⟩,⟨Z550,Z1446,Z2339,Z3737⟩,⟨Z716,(R (R Z1656 u95 95) u128 128),Z2693,Z3902⟩,⟨(R u82 Z907 82),Z2011,(R u63 (R u51 Z3023 51) 63),Z4165⟩⟩,⟨⟨(R u103 Z330 103),(R u82 Z1322 82),Z2239,Z3458⟩,⟨Z597,Z1504,Z2365,Z3801⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1796 u97 97) u115 115),(R u56 Z2767 56),Z3931⟩,⟨(R u82 Z1000 82),Z2070,Z3096,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),Z2265,Z3579⟩,⟨Z626,Z1535,(R u63 Z2401 63),Z3841⟩,⟨Z791,Z1850,Z2922,Z3979⟩,⟨(R u18 Z1087 18),(R Z2112 u97 97),(R u63 (R u53 Z3138 53) 63),(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1108 82),(R u34 Z2125 34),Z3199⟩,⟨(R u65 Z446 65),Z1397,Z2271,Z3602⟩,⟨Z646,Z1541,Z2456,Z3859⟩,⟨Z796,(R u103 Z1880 103),Z2948,(R (R Z4023 u23 23) u87 87)⟩⟩,⟨⟨Z141,(R (R Z1231 u87 87) u120 120),Z2172,(R u63 Z3243 63)⟩,⟨Z525,Z1429,Z2320,Z3697⟩,⟨Z670,Z1620,(R u51 Z2610 51),Z3881⟩,⟨Z818,(R u98 Z1949 98),Z2992,Z4076⟩⟩,⟨⟨(R u65 Z231 65),(R Z1285 u81 81),(R Z2218 u111 111),Z3328⟩,⟨Z557,Z1472,Z2345,Z3758⟩,⟨Z724,(R u98 Z1736 98),(R u53 Z2707 53),Z3915⟩,⟨(R u51 Z937 51),(R u56 Z2031 56),(R u63 Z3031 63),(R u51 Z937 51)⟩⟩,⟨⟨(R u103 Z344 103),(R u82 Z1332 82),Z2250,Z3467⟩,⟨Z611,Z1515,Z2371,Z3826⟩,⟨Z778,(R u34 Z1813 34),(R u56 Z2871 56),Z3944⟩,⟨(R u82 Z1011 82),(R Z2086 u33 33),(R (R Z3119 u123 123) u128 128),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1115 82),(R u34 Z2137 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1404,Z2278,Z3616⟩,⟨Z652,Z1547,Z2461,Z3863⟩,⟨Z806,Z1905,(R (R (R Z2964 u113 113) u123 123) u125 125),(R (R Z4032 u23 23) u87 87)⟩⟩,⟨⟨Z174,Z1239,Z2181,(R u63 (R u56 Z3266 56) 63)⟩,⟨Z542,Z1436,(R (R Z2326 u111 111) u125 125),Z3719⟩,⟨Z693,Z1632,(R (R u51 Z2620 51) u55 55),Z3885⟩,⟨Z822,(R u103 Z1988 103),Z3003,Z4115⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1297 18),Z2223,Z3337⟩,⟨Z562,Z1490,Z2357,Z3762⟩,⟨Z748,(R u51 Z1754 51),(R (R u53 Z2724 53) u55 55),Z3919⟩,⟨Z970,(R u103 Z2044 103),Z3071,Z970⟩⟩,⟨⟨Z366,Z1366,Z2255,Z3496⟩,⟨Z616,Z1521,Z2380,Z3830⟩,⟨Z783,(R u98 Z1828 98),(R u56 (R Z2880 u55 55) 56),Z3958⟩,⟨Z1057,Z2094,(R u63 Z3125 63),Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1126,(R u98 Z2152 98),(R u63 Z3232 63)⟩,⟨(R Z510 u66 66),Z1413,Z2297,Z3632⟩,⟨Z657,Z1552,Z2479,Z3873⟩,⟨Z810,(R u34 Z1916 34),Z2969,Z4047⟩⟩,⟨⟨(R Z191 u66 66),(R Z1259 u17 17),Z2194,(R u63 Z3270 63)⟩,⟨Z546,Z1440,Z2331,Z3726⟩,⟨Z701,Z1649,(R u56 (R u51 Z2654 51) 56),Z3897⟩,⟨Z829,(R u119 (R u103 Z2000 103) 119),(R Z3016 u114 114),Z4130⟩⟩,⟨⟨Z302,(R u18 Z1308 18),Z2230,Z3434⟩,⟨Z590,(R (R Z1499 u95 95) u125 125),Z2362,Z3786⟩,⟨Z755,(R u103 Z1779 103),(R u56 (R u53 Z2756 53) 56),Z3925⟩,⟨(R u18 Z983 18),Z2064,Z3092,(R u18 Z983 18)⟩⟩,⟨⟨Z403,Z1375,Z2259,Z3572⟩,⟨Z622,Z1530,(R u63 Z2392 63),Z3835⟩,⟨Z788,(R u98 Z1839 98),Z2912,Z3966⟩,⟨Z1076,Z2103,(R u63 (R u53 Z3135 53) 63),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u56 Z1201 56),(R u98 Z2160 98),(R u63 Z3237 63)⟩,⟨Z518,Z1425,Z2302,Z3642⟩,⟨Z664,(R u63 Z1566 63),(R (R Z2486 u111 111) u128 128),Z3877⟩,⟨Z814,(R u98 Z1937 98),Z2978,Z4062⟩⟩,⟨⟨(R u1 Z212 1),Z1274,Z2200,Z3317⟩,⟨Z551,Z1447,Z2341,Z3738⟩,⟨Z718,(R (R Z1657 u95 95) u128 128),(R (R (R Z2694 u114 114) u115 115) u120 120),Z3903⟩,⟨(R u82 Z910 82),(R u56 Z2025 56),(R u63 Z3024 63),Z4166⟩⟩,⟨⟨Z331,(R u82 Z1323 82),Z2240,Z3460⟩,⟨Z598,Z1507,Z2367,Z3803⟩,⟨(R (R Z774 u95 95) u111 111),Z1799,(R u56 Z2768 56),Z3937⟩,⟨(R u82 Z1007 82),Z2076,Z3112,(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),Z2266,Z3589⟩,⟨Z627,Z1536,Z2435,Z3847⟩,⟨Z792,Z1852,Z2933,Z3980⟩,⟨(R u18 Z1089 18),(R Z2114 u97 97),(R u63 (R u53 Z3139 53) 63),(R u18 Z1089 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
