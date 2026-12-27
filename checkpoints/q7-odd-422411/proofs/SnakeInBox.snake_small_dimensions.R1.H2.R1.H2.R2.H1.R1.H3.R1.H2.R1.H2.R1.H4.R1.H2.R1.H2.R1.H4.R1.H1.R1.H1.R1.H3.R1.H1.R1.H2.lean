import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s559139 : Store4 := (node (node (node (node (node (lf 1204359) (lf 2056439) (lf 1204359) (lf 1204359)) (node (lf 11342766217) (lf 12482723870) (lf 11342766217) (lf 11342766217)) (lf 106115557187757) (lf 133056209641634)) (node (node (lf 9597698182) (lf 3293509) (lf 9597698182) (lf 9597698182)) (node (lf 97318524510351) (lf 1335350) (lf 97318524510351) (lf 97318524510351)) (lf 869298094524989600) (lf 1630362445917274154)) (node (node (lf 118207768879251) (lf 3506539) (lf 118207768879251) (lf 118207768879251)) (node (lf 133603213598867) (lf 1015862) (lf 133603213598867) (lf 133603213598867)) (lf 183623811194950) (lf 9445818464107210014896)) (node (node (lf 1368227) (lf 3473789) (lf 1368227) (lf 1368227)) (lf 106115288604825) (lf 66526426882073) (lf 1693419988130267192))) (node (node (node (lf 1335443) (lf 1958111) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 14362001438) (lf 15637881001) (lf 15637881001)) (lf 483383) (lf 1941733)) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (node (lf 1071953480082833550) (lf 548918) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1153027619828400288) (lf 1941613)) (node (node (lf 7969822190145161576596) (lf 3506545) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685058227) (lf 62127843434513) (lf 9224480056519836844242)) (node (node (lf 10773348927599370633250) (lf 442384) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 103916399648939) (lf 68725987057755) (lf 9445854497302812229816))) (node (node (node (lf 10134610055) (lf 3482023) (lf 10134610055) (lf 10134610055)) (node (lf 129205167055019) (lf 1875998) (lf 129205167055019) (lf 129205167055019)) (lf 385055) (lf 1908841)) (node (node (lf 12013756563) (lf 3408225) (lf 12013756563) (lf 12013756563)) (node (lf 62125695639569) (lf 786486) (lf 62125695639569) (lf 62125695639569)) (lf 56630151028807) (lf 68727060930605)) (node (node (lf 102814874558611) (lf 3375481) (lf 102814874558611) (lf 102814874558611)) (lf 12416622741) (lf 63228026216531) (lf 9224480055968940048562)) (node (node (lf 1482925) (lf 10469425180) (lf 1482925) (lf 1482925)) (lf 1126003273486450858) (lf 193520556802136) (lf 68727329366077))) (node (node (node (lf 10403045515) (lf 3309861) (lf 10403045515) (lf 10403045515)) (node (lf 4094009357) (lf 16241279006) (lf 4094009357) (lf 4094009357)) (lf 106115557105825) (lf 136905372803241)) (node (node (lf 99516339658901) (lf 3514795) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607919) (lf 15704342582) (lf 132504104607919) (lf 132504104607919)) (lf 58829979639883) (lf 1657386792527921232)) (node (node (lf 8117414157133615939732) (lf 3506553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279136281) (lf 9076798002144061571222) (lf 68727597867061)) (node (node (lf 92370185240710) (lf 286750) (lf 92370185240710) (lf 92370185240710)) (lf 1548349) (lf 1859683) (lf 1711436585126035516)))) (node (node (node (node (lf 1335431) (lf 2056431) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 12885426206) (lf 15637749927) (lf 15637749927)) (lf 106115557187741) (lf 827491)) (node (node (lf 1225023082331250700) (lf 3342661) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 131403519221931) (lf 11677384750) (lf 131403519221931) (lf 131403519221931)) (lf 1153027620096901296) (lf 9224444023324234498218)) (node (node (lf 101715631349911) (lf 3375473) (lf 101715631349911) (lf 101715631349911)) (node (lf 1089970077883973778) (lf 786522) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1712209) (lf 9445818464107209818288)) (node (node (lf 1400995) (lf 3506557) (lf 1400995) (lf 1400995)) (lf 136902151184553) (lf 66526963769369) (lf 1693419988130136120))) (node (node (node (lf 89070240874630) (lf 17249018049) (lf 89070240874630) (lf 89070240874630)) (node (lf 1400875) (lf 737310) (lf 1400875) (lf 1400875)) (lf 483359) (lf 2007269)) (node (node (lf 10403111059) (lf 3359067) (lf 10403111059) (lf 10403111059)) (node (lf 1071952929991475342) (lf 639030) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 811075) (lf 68727060930667)) (node (node (lf 7969822190145161576584) (lf 3539313) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12148170901) (lf 62128917192777) (lf 9224480056519836844210)) (node (node (lf 1384611) (lf 10200793112) (lf 1384611) (lf 1384611)) (lf 138001394393259) (lf 53332555816989) (lf 9445854497302006923448))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 835614) (lf 129204361715851) (lf 129204361715851)) (lf 1581121) (lf 66528037642343)) (node (node (lf 14161240211) (lf 3440993) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 827446) (lf 106114751783085) (lf 106114751783085)) (lf 15638077641) (lf 1067481769849749676)) (node (node (lf 102814874558603) (lf 3408249) (lf 102814874558603) (lf 102814874558603)) (lf 16443187381) (lf 16443416787) (lf 2007157)) (node (node (lf 1026919682631073954) (lf 10469720092) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 1126003273486450842) (lf 193520556802128) (lf 1711436585663037532))) (node (node (node (lf 11476787339) (lf 3326245) (lf 11476787339) (lf 11476787339)) (node (lf 12685025453) (lf 16643981342) (lf 12685025453) (lf 12685025453)) (lf 106115288670369) (lf 1117020815994978472)) (node (node (lf 954862087519248530) (lf 3342691) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466419) (lf 16107044918) (lf 1466419) (lf 1466419)) (lf 15906513101) (lf 1657386792527921200)) (node (node (lf 106113677893785) (lf 3375485) (lf 106113677893785) (lf 106113677893785)) (lf 66524279021593) (lf 9076798002144061472918) (lf 1117027413064843444)) (node (node (lf 1384489) (lf 1335326) (lf 1384489) (lf 1384489)) (lf 68723570810909) (lf 63229100089443) (lf 2105595)))) (node (node (node (node (lf 1204363) (lf 2056415) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 548894) (lf 12416589993) (lf 12416589993)) (lf 532535) (lf 1876195)) (node (node (lf 10403094675) (lf 3359055) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082866342) (lf 12482723894) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 1153027620096901280) (lf 9224444023324234301610)) (node (node (lf 119309428072601) (lf 3408241) (lf 119309428072601) (lf 119309428072601)) (node (lf 7852236853) (lf 1015898) (lf 7852236853) (lf 7852236853)) (lf 62128917192783) (lf 9445818464106941382832)) (node (node (lf 1466531) (lf 3383707) (lf 1466531) (lf 1466531)) (lf 136902151184537) (lf 1558296054712647706) (lf 1693419987324829752))) (node (node (node (lf 9597689991) (lf 17248952513) (lf 9597689991) (lf 9597689991)) (node (lf 102816082665643) (lf 786462) (lf 102816082665643) (lf 102816082665643)) (lf 450607) (lf 57731273482311)) (node (node (lf 12013723795) (lf 3318163) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 14362001462) (lf 1450033) (lf 1450033)) (lf 11953940565911115726914) (lf 68726792478765)) (node (node (lf 1269787) (lf 3359091) (lf 1269787) (lf 1269787)) (lf 16443154611) (lf 62128917192721) (lf 9224480056519836713138)) (node (node (lf 1417385) (lf 10200989720) (lf 1417385) (lf 1417385)) (lf 102816351084699) (lf 68725718605853) (lf 16846315707))) (node (node (node (lf 11208417415) (lf 3522833) (lf 11208417415) (lf 11208417415)) (node (lf 129205167022219) (lf 15704342558) (lf 129205167022219) (lf 129205167022219)) (lf 106115557171361) (lf 66528037642313)) (node (node (lf 14161436819) (lf 3473761) (lf 14161436819) (lf 14161436819)) (node (lf 132503030849709) (lf 1876022) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 16175194287)) (node (node (lf 1286173) (lf 3424633) (lf 1286173) (lf 1286173)) (lf 9002857885867424759956) (lf 14564368533) (lf 68727597867123)) (node (node (lf 1368103) (lf 10469769244) (lf 1368103) (lf 1368103)) (lf 1126003273486385306) (lf 193520556769360) (lf 1711436585663037500))) (node (node (node (lf 13624270987) (lf 3244349) (lf 13624270987) (lf 13624270987)) (node (lf 1433647) (lf 1015838) (lf 1433647) (lf 1433647)) (lf 141300197695665) (lf 1630362445917470794)) (node (node (lf 1237015) (lf 3359079) (lf 1237015) (lf 1237015)) (node (lf 102816485367955) (lf 16241279030) (lf 102816485367955) (lf 102816485367955)) (lf 14832738445) (lf 1657386792527724592)) (node (node (lf 10805805208) (lf 3391869) (lf 10805805208) (lf 10805805208)) (lf 106115288703129) (lf 1777753) (lf 16712130803)) (node (node (lf 7046832169) (lf 11677319198) (lf 7046832169) (lf 7046832169)) (lf 95507501207548606221221916) (lf 106994141352965631956762658) (lf 2105591)))) (node (node (node (node (lf 1335435) (lf 2023663) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 639006) (lf 15637815465) (lf 15637815465)) (lf 532511) (lf 1908965)) (node (node (lf 12013707411) (lf 3490127) (lf 12013707411) (lf 12013707411)) (node (lf 1071953480082866318) (lf 12885426230) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 1153027620096835744) (lf 9224444022773874507946)) (node (node (lf 6789122479188201341064) (lf 3457393) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416622771) (lf 1015904) (lf 12416622771) (lf 12416622771)) (lf 53331750412305) (lf 1666395641519816754)) (node (node (lf 1859747) (lf 245776) (lf 1859747) (lf 1859747)) (lf 1531963) (lf 1558296054712582170) (lf 9445854497302812360888))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 102816082649227) (lf 827422) (lf 102816082649227) (lf 102816082649227)) (lf 450591) (lf 1612345848116297766)) (node (node (lf 14161207443) (lf 3375457) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688721) (lf 737334) (lf 62125695688721) (lf 62125695688721)) (lf 1630279) (lf 68727060930637)) (node (node (lf 50029859676187) (lf 3252619) (lf 50029859676187) (lf 50029859676187)) (lf 12685090997) (lf 1728595) (lf 9224471048769685307570)) (node (node (lf 1876137) (lf 10469228572) (lf 1876137) (lf 1876137)) (lf 846779546229620890) (lf 68725987057693) (lf 16846250171))) (node (node (node (lf 92919001325703) (lf 3227941) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094042157) (lf 16107044894) (lf 4094042157) (lf 4094042157)) (lf 141300197728441) (lf 66528037642281)) (node (node (lf 117108257235091) (lf 3490145) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751783081) (lf 835638) (lf 106114751783081) (lf 106114751783081)) (lf 58829174317131) (lf 16040943791)) (node (node (lf 6936696433977169445004) (lf 3449251) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1515577) (lf 1540279456911474710) (lf 68727597867093)) (node (node (lf 96218610196615) (lf 10469998620) (lf 96218610196615) (lf 96218610196615)) (lf 1126002723126591642) (lf 1585320401323098192) (lf 1711436585662906428))) (node (node (node (lf 112161729912970) (lf 3547567) (lf 112161729912970) (lf 112161729912970)) (node (lf 97318524510375) (lf 442403) (lf 97318524510375) (lf 97318524510375)) (lf 141300197630113) (lf 1630362445917470762)) (node (node (lf 47832447000599) (lf 3359083) (lf 47832447000599) (lf 47832447000599)) (node (lf 133603213615283) (lf 16643981366) (lf 133603213615283) (lf 133603213615283)) (lf 183623811194954) (lf 1657386792259289136)) (node (node (lf 811043) (lf 3416479) (lf 811043) (lf 811043)) (lf 136902151184565) (lf 66526963769431) (lf 16577880279)) (node (node (lf 12416524455) (lf 442398) (lf 12416524455) (lf 12416524455)) (lf 106115557187765) (lf 128658163130530) (lf 2105583)))))
set_option maxRecDepth 65536 in
private def p559139 : Prog := (q (q (q (q (q (q (q (q (w 0x95211ec2650479 0x95c11942c984ae 0x95e0ba825584aa 0xa02165c2650485) (w 0x5d2166c27d0122 0x43c14142cf829a 0x3040054283854e 0x34c0ed42a780ca)) (q (w 0x29c00e81a485a3 0x97412f823085a7 0xb5e11c823685ab 0xa02113c239044d) (w 0x99411541098212 0x88a16cc22f0457 0x88e10d812d041e 0x944114c2650451))) (q (q (w 0xb76150800a85b7 0xac4156815f057d 0x97612f825c85bf 0xa8c07f80b700e5) (w 0x26c15282b50542 0xa8c087827c8137 0x444086827e84bf 0x83c10d410d84be)) (q (w 0x41413f411180d2 0x7bc04881a4820b 0x86e05c8122841f 0x8bc112c2650449) (w 0xa5213ec14104bf 0xea0bdc29902f6 0x4cc0cd42a18196 0x91a099c1c30382)))) (q (q (q (w 0x5b4161419b8422 0x8fa0e1c275058e 0xb2c11f421184ca 0x936132824c848f) (w 0x7140e0813b0365 0x96a037c06f0112 0x91c0d042658422 0x6240d94247837a)) (q (w 0x31c06780f28367 0xb0e12e825284eb 0xa6a163c16303c5 0x55401d42cb83aa) (w 0xb2e165829c85c3 0x84e109823f033d 0xb1a11fc25d0489 0x6140c0424581b2))) (q (q (w 0x740d342c780ce 0x9540f242e38036 0x7740c0417782ee 0x5340c981768303) (w 0x7760d581f882ef 0x5fa172c1ab0379 0x1ac00542e7836e 0x88e111806880d7)) (q (w 0x9220bfc18502fd 0x6ac0ce42398472 0xba602d8124833b 0xbae09c804f02cd) (w 0x95e0b1825703c9 0x5a40b342ed8326 0x59416c817085df 0x8de11c823685b3))))) (q (q (q (q (w 0x5c211cc1450371 0x5140b942f182ba 0xbd611f81f285e7 0x76a096c2210259) (w 0x3360e481d1019a 0x72609f825f02e5 0x502110c27d02e9 0x9c150412f825e)) (q (w 0x5fe033817e804f 0x1e2061c0650185 0x62c168407980c2 0x62e0c581da84bf) (w 0xb9a0c0c0670301 0x17c0be406780ce 0x5f610b806880bf 0x852034c21900d1))) (q (q (w 0x93c0be41db843e 0x4b6116812c82fb 0x2a030c0610015 0x194005406380c6) (w 0x2e13d800a80cb 0x1ca001c00300e5 0x240394007800e 0x60c095805e8013)) (q (w 0x19e0c2806680bf 0x196003800300c9 0x742039c2db02ad 0xbaa095c1cb02a6) (w 0x8fc0fa415382da 0x18210ac1bd0307 0x6bc11142178026 0x6b411141af8362)))) (q (q (q (w 0x6e60d581b8835b 0x596027816d02c9 0x8660ea81ab03e5 0x3dc07a80c90185) (w 0x25402980f4843f 0x88e16a81f8812b 0x5740ba422d82e6 0x8b60b7822c82bb)) (q (w 0x6e211fc2d70481 0x40409141b9828a 0x8de11b81bc849f 0x5c213dc1d503ed) (w 0x30407b425584aa 0x55e0a8815684fb 0xb3a113c2270481 0x63a11bc14d046e))) (q (q (w 0x75c0d7418f82f2 0x36c0f2424183b2 0x6540df40db832e 0x2440bf414b8296) (w 0x6ac0d282b88543 0x6960ff81fb0352 0xb460fd809101ed 0x4be112812f02b5)) (q (w 0x56e0ca8197035d 0xad4004800705b9 0x1cc0f241978006 0x65e15a819680e7) (w 0x65a0d7c0c101e5 0x3c215ac10101fe 0xaba018c0f50062 0x8ac09a804d05de)))))) (q (q (q (q (q (w 0xb6e0b482ae85ab 0xb5411782e782e6 0x29c00980a485ab 0x2be05680af0546) (w 0xa8e15d814904d1 0xbae06e80e1032d 0x9960ee8265033d 0x87a177c1a90379)) (q (w 0x60c0dd421f811e 0x7ac0f4819103a6 0x6ee16181f48307 0xa0f4c145027d) (w 0x1920f5c0b70166 0xac2032c0b70166 0x42413f41f5821e 0x18c03080a48213))) (q (q (w 0x1a030c0070006 0xa4400142c38522 0xbdc161800a85ef 0x22161c197021e) (w 0x43c161c2c30522 0x4c03c42f7832e 0xa7217cc0a7014a 0x5cc11a819b0372)) (q (w 0xa6c0c9828d028a 0x6e40b5828a8373 0xa541438293052e 0x9bc17c81b7036a) (w 0xaba0dcc08d051a 0x6410b42f982d6 0x8ba17dc0a7014a 0x5dc0b982df025e)))) (q (q (q (w 0xaec17c8145057e 0x81c0da82ab056e 0x43c04682fb0412 0xb7c0a882d8825f) (w 0xaf40b48151855a 0x7b415781590582 0xc401982050402 0x43c046804d025e)) (q (w 0x13c0ac8150825f 0x30c157816f006a 0x8040f682c1057a 0x4bc07a80ef040a) (w 0x43c0fa827104d2 0x10c02d80450372 0xbdc080808d024e 0x38407280dd01ae))) (q (q (w 0x42c1524035821a 0x1160848043821e 0x240054035806a 0x43c14881eb000e) (w 0x38406e80b3032e 0x7b40614007806a 0x43201ac0f501de 0xc417d4007800e)) (q (w 0x1860048060809f 0x234061c04f01e9 0x426148806101cb 0x42408780e505d5) (w 0x47408b810d008a 0x38400381fb03fe 0x41c082400781ba 0x6ec0f040dd8506))))) (q (q (q (q (w 0x6d405a82fa81c3 0x6ac0c980e0816b 0x72c095825e81c3 0x1e00380dc81cb) (w 0x6ca082c1b50149 0x41e0e081c50276 0x722085c25503c5 0x3c208ec1470272)) (q (w 0x1fc05240cf819e 0x31c0674085810a 0x5a40b58276819f 0x4be0a382208257) (w 0x8ba09dc14d05d9 0x38c00141518426 0x7b40d7400381be 0x9cc0b782c482b3))) (q (q (w 0xb84023412b8256 0x28c067416b8096 0x26c09440a38406 0x32c078409b824a) (w 0x3e007809f008e 0x1dc054801102d5 0x3fc15a8017802e 0x26c0ff80010242)) (q (w 0x27e073810d013a 0x6fc0b5c193056d 0x5340b982350336 0x27c0bbc0ad04d2) (w 0xafc16082b102de 0x26c106820b0576 0x39c138826d000e 0x27e06e810d013a)))) (q (q (q (w 0x66c0df81930525 0x5bc0a68173046a 0x82c14d829d051a 0x99c0d7c0ff024a) (w 0x2b405c81eb052e 0x5c16141b38522 0x4840ff810101fe 0x9ac00381b30252)) (q (w 0x37404f810f04de 0xa4a00bc10d0002 0xdc01480cd02f6 0x5e40fe81fb0522) (w 0xdc1788048806f 0xde14e816f000e 0xa2c14c815f02ad 0xbc02081d10512))) (q (q (w 0x67c0bc8037007a 0x98c114821105ae 0xa540d581dd04b6 0xb34047806301d2) (w 0x27407380a50116 0x3e40ff81fd03f6 0xde14e816f0536 0x74412d817b0425)) (q (w 0xa540bf81ab03ba 0xb407b82d10116 0x7f40fd802b005e 0x63c171402d8526) (w 0x4741178295047a 0x514133828b02e6 0x1ac04780a7050e 0x5bc0ff81fb005a))))))) (q (q (q (q (q (q (w 0xa4c0c9829d051a 0x82c14d820d052e 0x6ac132402d81ba 0x734045829502f6) (w 0x9401480f705a2 0x55401d80270316 0xa4c016804b008e 0x5bc01b80750102)) (q (w 0xa5c14e828d0586 0x82c07c810101fe 0x4840fd81fd041a 0x9bc06e810d0252) (w 0x6bc1614027800e 0x2dc059829704ce 0x1c01380ad0172 0x5c086826f04d6))) (q (q (w 0x94023402781ba 0xb1c035827d0056 0x6a40d281a3003a 0xaaa012c1ff03f6) (w 0x7e4130819b0472 0x20415b8193004a 0x7fc04880a7014a 0x82c15f820d0576)) (q (w 0x27404d82b10582 0xad407c80e7021a 0x51415540258242 0x77413182d702e6) (w 0x48407c80250572 0xb04158816f02ee 0x83410582bb057e 0x9c413680070136)))) (q (q (q (w 0x39c06e8027021e 0x5e00b810d013a 0x9609381fb01e5 0x9e10180eb0109) (w 0xa6136810f04d5 0xae16e810f0015 0x3402380cb05ed 0x3c4029802b0022)) (q (w 0x2cc05b80f50062 0xba409081fb0142 0x5c08680dd0206 0x3a006c029000e) (w 0x74c17a400f802a 0xa5406a81ab05ca 0x3c05582cd01da 0xa2c0a681690072))) (q (q (w 0xa7414682670586 0x2b404e80e7052e 0x66c17282b88023 0x5cc05582350122) (w 0x65c0a68169001e 0xac415782bb0582 0xac008810f04d2 0x7fc0fd800d00a6)) (q (w 0x2cc05682e9041a 0x5c0818121016e 0x3740868029000e 0x16409e801e801b) (w 0x3410f800f80ae 0xba40fd80bd017e 0x2cc05b82f70072 0x43400381030242))))) (q (q (q (q (w 0x4600b802901ba 0x4407980510019 0x37408182e903f6 0x360148007002e) (w 0x4609c8149048d 0x70a00ac1a9041d 0x7d414640178256 0x7a411381a0803f)) (q (w 0xa409c828a8053 0x22c14e82950356 0xb609381fb0062 0x6ac0148139055d) (w 0xb408782b90582 0x7ec01880910116 0x374093801f021a 0xaec08782968053))) (q (q (w 0xbe08782aa805b 0xb40148037850e 0xa606e8127041a 0xa640b182cb0215) (w 0x59415740398536 0x21201dc10f029e 0x7f4094817f0122 0xec0e781cd00ce)) (q (w 0xaf40e981ed054e 0x8ac12e827b03ee 0x58c0b8822f0462 0x3e40028001021a) (w 0x3408080ff05ee 0x43c13882c102de 0xee06e80290206 0xf610580e30251)))) (q (q (q (w 0x1400082a701c9 0xafc01d82b08083 0x3fc17b803d021e 0xee06e80290202) (w 0xb414980e10529 0xa4a023c1b5036e 0x41c016804981c2 0x11c0428091052a)) (q (w 0x36414e82990596 0x11e044827f0536 0xa2401f816100e5 0x73c0c981df029e) (w 0x74c0bf82930082 0xa54083802d0092 0x36414e80850122 0x224013827f0536))) (q (q (w 0xec08b8047054e 0x40407f82f7007a 0x3401480f901ba 0xfe0028001021a) (w 0xfc10380670081 0x43408b8027008e 0xbdc01e80f9001a 0x374014810101fe)) (q (w 0x56c0f240278076 0x76412e82c903f2 0x42c118823303ae 0x7c0b7816302e2) (w 0x9c094820d005a 0xa6c14e826f01b2 0x9fc13c8285051e 0x3fc17b803d0076)))))) (q (q (q (q (q (w 0xa407c81010206 0x73a013c0dd001a 0x7b401980310542 0x144007402982b2) (w 0x5414a400f800a 0x8640f98135002b 0x134145816d02ce 0x94c12e82510456)) (q (w 0xa2c0b682188067 0xcc13a81ef052a 0xa32019c25304ba 0x3c1378033048a) (w 0xa6c01482990596 0x37c05180d301a2 0xa7405e80ff0166 0x8dc0d582948067))) (q (q (w 0xa6c00f809102c6 0x4940fd820b0062 0x2b4006829d0066 0xbdc07f80b9005a) (w 0x99c13f80b3016e 0xce08680dd004e 0xabc0d580110555 0xc404580910572)) (q (w 0xaaa008c10f0582 0x7cc12d822b02a6 0xae415781ab02da 0x9c40ea801103de) (w 0xafc014800f057a 0x2b406f80d301a2 0xb0405e80ff005a 0xbdc019810f04d2)))) (q (q (q (w 0x9c05980b9016e 0x5da007c10d01ba 0xafc00f80510256 0x26c0fd820b01e6) (w 0x2f4019810f001e 0x2dc01682f701fe 0x39c01380b30172 0x3e06e810d013a)) (q (w 0x24410782d501e9 0x8dc0d481ab0572 0x7c1348163029a 0x2b401682bf0582) (w 0x7ec0ff820d0416 0x274073809b0242 0x43c06e800d021a 0x9e0b182368023))) (q (q (w 0xce15c81ab0562 0xafc00680cf0122 0xb413480ad01be 0xee08680dd0172) (w 0x3401d81ef0065 0x9a405680df057e 0x43406e80b9005a 0x3fc008810f0582)) (q (w 0xb6c085403381ba 0xa840e582bd03aa 0x13c160801f02c6 0x940fd81fd03fe) (w 0x34c15f8033024e 0x4406b80df018e 0x374006810d01fe 0xbb415b4011821e))))) (q (q (q (q (w 0xafc00f802f028a 0x374106820b005a 0x702012c0d7021e 0x6a40ad82bb036a) (w 0x97416481f903ca 0x75c0ec82310466 0x58c0b7810b02e2 0xbe159829f0552)) (q (w 0x4140da8091020d 0xafc01782b08067 0xad4138803d0112 0x9409380f90206) (w 0x374006810d01ae 0x7410b4025821e 0x24410780a7014a 0x7e40ee81a90572))) (q (q (w 0x5bc0b8823104ba 0xafc00f827102c6 0x82c07c8103005a 0x26c09081ff041a) (w 0x43404e80e7004a 0x43c00780dd001a 0xbda007c10f0582 0x4400780b3016e)) (q (w 0xa32007c0dd021a 0x3414a81ab004e 0xa740168267015a 0x49406f829b0172) (w 0x2cc05b82f701fe 0x4600780dd021a 0x4416681ef01e1 0x2740738125018e)))) (q (q (q (w 0x2dc17b80ff001e 0x4606e810d0166 0x52c0f180db0481 0x8d4119819b0592) (w 0x3640b18027059e 0x44105829b003e 0x2e4133802d053a 0x374006810d015a)) (q (w 0xa3c142827904fe 0x4ec1494011801e 0x7c06c8267003b 0x834105802d0536) (w 0x3c13f80dd001a 0x35c00e828c804b 0xcc01682670536 0xb0c01e807f0112))) (q (q (w 0x49c094810101fe 0x3740078011004a 0x6f2006c10d001a 0xbca008c2e5002a) (w 0xbca00ac19d047e 0x43200ec26305ae 0xa2a012c0c70436 0xbe0b8802782d2)) (q (w 0xb4a00dc01b0149 0x6c054403b8126 0x38c06f82c28037 0x21c04180a8807b) (w 0x1060a382aa807f 0x10a023c1850301 0x6dc107400f801e 0x1260f780948087)))))))) (q (q (q (q (q (q (w 0xea025c20d0435 0x834012403b836e 0xa60608028804b 0xa8a012c0c90049) (w 0x39c022404f8172 0x15e0c8810680a7 0x1660c381890381 0x79a031c1450519)) (q (w 0x6440c9829b0416 0x75c0ec81ac80cf 0x7dc0fc8131026e 0x89412e8141027e) (w 0x51c0b9822f0462 0xa1c00f806b82de 0xa5414d829304ce 0x41401980910332))) (q (q (w 0x3e41478279050a 0x1ec081826f053a 0x12c07f824f00c2 0x2e402c80530502) (w 0x7a039c20d036a 0x7140d48143045a 0x9bc03980830382 0x3fc0818061053a)) (q (w 0x164025824f01f2 0xa0410681b50172 0x244061406180a6 0x5c01c407383de) (w 0x34c13a802900a2 0xf408380890212 0x35c1068031011a 0xa04039800704d6)))) (q (q (q (w 0x5e05c81b500a6 0x5c005808f0185 0x14c14081b50172 0x5a40f680388017) (w 0xa7402982810516 0x4140718078802f 0x2c00b803d011a 0x454003826b01ae)) (q (w 0x7c05c80530502 0x23405a80348017 0xba000c00100e2 0x58c0f2825905ae) (w 0xf4083829b0322 0x83414e800b0002 0x1cc003826b01ae 0x6d40298281022a))) (q (q (w 0x34030801f0172 0x88a005c0530502 0x51c0e081730352 0x6d400d82ab0106) (w 0x704010803e802f 0x5c0da81f90352 0xb0402d827102de 0x1c02580f9056a)) (q (w 0x3c02282690562 0x83405c800b021e 0xb5c0208172802f 0x9c40b7801704c6) (w 0x9a415882c100b6 0x5e005810f001e 0xaac15f806b056d 0xcc04881990572))))) (q (q (q (q (w 0x1ec00b8077020a 0x9c407c82b50582 0x12c12782690562 0x2e4106800700b6) (w 0xa7c1548045001e 0x5e005810f0566 0x5c007810300b9 0xca00dc00b008a)) (q (w 0x1dc00d804b0112 0x11410680b900da 0xa60a382568037 0x9a40198191003e) (w 0xc15f80d704da 0x6d405c80590002 0xad40258017041a 0x2c08780450036))) (q (q (w 0x5d40c68150805f 0xa40b18147025e 0x24415c82b104d2 0x4cc05381a90116) (w 0x9b40178013056e 0x400182bf01ae 0x8340da80b900b2 0x6c15a804b002e)) (q (w 0xaac005810f008a 0x12a000c00b021e 0x2e4106810300de 0xe022808d036a) (w 0x2c00b805d001d 0xafc02b80288027 0xac400480d701be 0x40c001804b04d2)))) (q (q (q (w 0x23401582ab0026 0x6d405c8059011e 0x5c1368045041a 0xe000800b021e) (w 0x6401a802501dd 0x1e2002c045000a 0x114081804b010a 0x2e40da81050002)) (q (w 0x40404181068013 0x43c1068005056a 0x29c08280450016 0x8405c81b50006) (w 0x6d405c8003014e 0x2402e40018002 0x3c02280010122 0x608680170016))) (q (q (w 0xe0be821d01f9 0x16137810f04e1 0x92416b802702e5 0xb4133814d037a) (w 0x2606e801f0002 0x6f412581db0045 0x240878269029a 0x25c0d88099003e)) (q (w 0x2606e8001005a 0xa005c14d05cd 0xb940f980b1018a 0x10a001c0530356) (w 0xac16a80af05de 0x6dc024803101ea 0x5a400182b90122 0xa7c07c810d055e)))))) (q (q (q (q (q (w 0x8d40cd814d0566 0x9a4005823104ba 0xb40048005003e 0x11406e81130002) (w 0xabc0b48002801f 0xacc14f81ef0572 0x66c12e800f029a 0x9a400582350462)) (q (w 0x24000802d0226 0x2e02280dd003e 0x44145813502cd 0x1cc07a80ad009a) (w 0xa540f78091036e 0x8ac0cd825d0006 0x5cc11782350462 0x2407c8113021a))) (q (q (w 0x99c0a6828f04f2 0x11400f800b021e 0x9c06e8001005a 0xe00f800b021e) (w 0x2e145810f055d 0x3e001816f003d 0x4615e81d5057d 0x4408782cb0531)) (q (w 0x4e02782aa8023 0x4c0878063050d 0x374000802d021a 0x6ac02182b88027) (w 0x5ac15f40178352 0x7a409a80170472 0x89411a819b021a 0x3c02282f3045e)))) (q (q (q (w 0x7c06e8001005a 0x6f405681230416 0x1c0f48135002e 0x15407c810d00ba) (w 0x8bc11281450006 0x3417982350336 0x4016800f008a 0x5e087801f01ba)) (q (w 0x1940e380bf0531 0x68c03980bb02f2 0x2440db80f10062 0x6ac0f8829503de) (w 0x93407c810d0352 0x3c02282f3045e 0x7c06e8001005a 0x4b200cc0170522))) (q (q (w 0x75c0ca8015026e 0xa6c165805f052a 0x82c11d806700e6 0x1a408881fd03fe) (w 0x2b403e81d30246 0x6411c81bd03e6 0x9e4147805d000e 0x66c12e8017050a)) (q (w 0x51417982350462 0xb4022800d021a 0x2407c80dd0002 0x3c00180fb00aa) (w 0x43c15c4003803e 0xc01b4007852a 0xec03b80208007 0x46417b80a7014a))))) (q (q (q (q (w 0x374006810101fe 0x1140db81ef0122 0x2fc1634009821a 0x3c401880c300ca) (w 0x6dc0d181850012 0x6ac00381ef0122 0xb4022810d0352 0x60a004c0dd0002)) (q (w 0x69c023801f02ba 0x6dc02281ef0006 0x6f412482d7021a 0x374000802d0012) (w 0x3c09a813e801f 0x2fc0088243044a 0x4c17b8215037a 0x46c05980b7023e))) (q (q (w 0x4016800d015a 0x434004800301ba 0x1140f780f1006e 0x5bc00e81f8801f) (w 0x30c0818005003e 0x7bc0048003005a 0x374000810d036e 0x3a002c037008a)) (q (w 0x3406e80050232 0x740ee4005808a 0xb4005801f02d2 0x1c00180dd0002) (w 0xda002c037000a 0x77413182d705e6 0xc06e8001005a 0x1140028091000e)))) (w 0x5a40054001821a 0xa74000c01f0002 0xc08782c08007 0x2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok559139 : (runProg 5 (evenMask 217) (s559139,get4 s559139 0) p559139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  intro h7 h16 h31 h55 h59 h61 h72 h79 h91 h97 h103 h109 h112 h115 h126
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s559139 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3253 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z999 82),(R Z3965 u79 79),(R u82 Z999 82),(R u82 Z999 82)⟩,Z1528,(R (R Z2538 u97 97) u115 115)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3639,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1158,(R Z3984 u91 91),Z1158,Z1158⟩,(R Z1653 u95 95),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z542,Z3808,Z542,Z542⟩,⟨Z1280,(R (R Z4049 u91 91) u126 126),Z1280,Z1280⟩,(R (R (R Z1983 u7 7) u47 47) u55 55),Z2907⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z3877,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,Z1437,Z2233,(R (R Z3093 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3260 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1011 82),(R Z3970 u79 79),(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u63 (R u31 Z1566 31) 63),(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u65 Z441 65),Z3716,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1180 u95 95),(R Z4036 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R Z1657 u95 95),Z2753⟩,⟨⟨Z614,Z3831,Z614,Z614⟩,(R u82 Z1319 82),Z2021,Z2959⟩,⟨⟨(R u18 (R Z900 u2 2) 18),(R (R Z3901 u72 72) u91 91),(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,Z1478,Z2332,Z3120⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3335,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1064,(R Z3974 u79 79),Z1064,Z1064⟩,(R u63 (R u31 Z1573 31) 63),Z2647⟩,⟨⟨(R u65 Z449 65),Z3759,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1201,(R (R Z4041 u91 91) u112 112),Z1201,Z1201⟩,Z1752,Z2768⟩,⟨⟨Z650,Z3858,Z650,Z650⟩,(R u82 Z1328 82),Z2076,Z2964⟩,⟨⟨(R u82 Z910 82),(R Z3944 u91 91),(R u82 Z910 82),(R u82 Z910 82)⟩,(R Z1495 u95 95),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3195⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3495,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u18 Z1093 18),(R Z3978 u79 79),(R u18 Z1093 18),(R u18 Z1093 18)⟩,Z1646,Z2691⟩,⟨⟨Z497,Z3763,Z497,Z497⟩,⟨Z1217,(R Z4045 u91 91),Z1217,Z1217⟩,Z1866,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z720,Z3863,Z720,Z720⟩,Z1404,Z2219,Z2978⟩,⟨⟨(R (R Z967 u91 91) u115 115),(R Z3961 u79 79),(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z1500,Z2488,(R (R Z3201 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3254 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1000 82),(R Z3966 u79 79),(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1529,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨(R (R Z377 u7 7) u16 16),Z3641,(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,⟨Z1159,(R Z4017 u91 91),Z1159,Z1159⟩,(R Z1654 u95 95),Z2748⟩,⟨⟨Z597,Z3826,Z597,Z597⟩,⟨(R Z1285 u91 91),(R (R Z4124 u109 109) u112 112),(R Z1285 u91 91),(R Z1285 u91 91)⟩,Z2011,Z2909⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z3878,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,Z1438,Z2242,(R (R Z3094 u59 59) u64 64)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u127 Z3297 127),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1023,(R (R Z3971 u79 79) u109 109),Z1023,Z1023⟩,(R u63 (R u31 Z1569 31) 63),(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R u65 Z443 65),Z3733,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1181 u95 95),(R (R Z4038 u91 91) u103 103),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u34 (R u1 Z1669 1) 34),Z2755⟩,⟨⟨Z616,Z3832,Z616,Z616⟩,(R u82 Z1322 82),Z2028,Z2960⟩,⟨⟨(R u82 Z901 82),(R Z3919 u79 79),(R u82 Z901 82),(R u82 Z901 82)⟩,Z1482,Z2333,Z3122⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3341,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R (R Z3975 u79 79) u115 115),Z1065,Z1065⟩,Z1606,Z2652⟩,⟨⟨(R u65 Z450 65),Z3760,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1210,(R Z4042 u91 91),Z1210,Z1210⟩,(R u98 Z1837 98),(R Z2804 u126 126)⟩,⟨⟨Z652,Z3859,Z652,Z652⟩,(R u82 Z1329 82),(R u98 Z2151 98),Z2965⟩,⟨⟨(R u82 (R Z916 u66 66) 82),(R Z3951 u109 109),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,(R Z1496 u95 95),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z3198 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3496,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u82 Z1113 82),(R Z3979 u79 79),(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1649,(R Z2697 u115 115)⟩,⟨⟨(R Z510 u66 66),Z3774,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1235,(R Z4046 u91 91),Z1235,Z1235⟩,(R u98 Z1943 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z815,Z3873,Z815,Z815⟩,Z1414,Z2221,(R Z3017 u126 126)⟩,⟨⟨Z970,(R Z3962 u79 79),Z970,Z970⟩,Z1519,Z2499,(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3255 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1007 82),(R Z3967 u79 79),(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u63 (R u31 Z1560 31) 63),(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨(R u65 Z437 65),Z3680,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1177 u95 95),(R Z4034 u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R Z1655 u95 95),Z2750⟩,⟨⟨Z610,Z3827,Z610,Z610⟩,⟨(R u18 Z1306 18),(R (R Z4132 u109 109) u126 126),(R u18 Z1306 18),(R u18 Z1306 18)⟩,Z2019,Z2910⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z3881,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,Z1439,(R (R Z2299 u47 47) u61 61),(R (R Z3096 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3299 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1051,(R (R Z3972 u79 79) u112 112),Z1051,Z1051⟩,(R u63 (R u31 Z1571 31) 63),Z2597⟩,⟨⟨(R u65 Z446 65),Z3756,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1182,(R Z4039 u91 91),Z1182,Z1182⟩,(R u34 (R Z1729 u2 2) 34),Z2762⟩,⟨⟨Z618,Z3833,Z618,Z618⟩,(R u82 Z1323 82),Z2031,Z2961⟩,⟨⟨(R u82 Z906 82),(R Z3923 u91 91),(R u82 Z906 82),(R u82 Z906 82)⟩,Z1490,Z2339,(R u127 Z3163 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1069,(R Z3976 u79 79),Z1069,Z1069⟩,Z1644,Z2664⟩,⟨⟨(R u65 Z452 65),Z3761,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1212,(R Z4043 u91 91),Z1212,Z1212⟩,Z1852,(R u127 Z2841 127)⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,Z1337,(R u98 Z2158 98),Z2966⟩,⟨⟨Z917,(R Z3952 u112 112),Z917,Z917⟩,(R Z1497 u95 95),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R Z3199 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3601,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1129,(R (R Z3980 u79 79) u126 126),Z1129,Z1129⟩,Z1650,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z512,Z3784,Z512,Z512⟩,⟨Z1267,(R Z4047 u91 91),Z1267,Z1267⟩,(R u98 Z1949 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z3874,(R (R (R Z825 u72 72) u79 79) u112 112),(R (R (R Z825 u72 72) u79 79) u112 112)⟩,Z1432,Z2223,(R u127 Z3045 127)⟩,⟨⟨(R u18 Z983 18),(R Z3963 u79 79),(R u18 Z983 18),(R u18 Z983 18)⟩,Z1521,Z2512,(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u127 Z3257 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1009 82),(R (R Z3969 u79 79) u103 103),(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R u63 (R u31 Z1563 31) 63),(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R u65 Z440 65),Z3686,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1179 u95 95),(R Z4035 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R Z1656 u95 95),Z2752⟩,⟨⟨Z612,Z3829,Z612,Z612⟩,⟨(R u82 Z1316 82),(R (R Z4140 u112 112) u126 126),(R u82 Z1316 82),(R u82 Z1316 82)⟩,Z2020,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R Z3897 u72 72) u79 79),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z1447,(R (R Z2300 u47 47) u61 61),Z3119⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R Z3973 u79 79),Z1063,Z1063⟩,(R u63 (R u31 Z1572 31) 63),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u65 Z447 65),Z3758,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1192,(R (R Z4040 u91 91) u109 109),Z1192,Z1192⟩,Z1746,Z2767⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,(R u82 Z1325 82),Z2064,Z2963⟩,⟨⟨(R u82 Z909 82),(R Z3940 u79 79),(R u82 Z909 82),(R u82 Z909 82)⟩,(R Z1494 u95 95),Z2345,(R u127 Z3165 127)⟩⟩,⟨⟨⟨Z175,Z3491,Z175,Z175⟩,⟨(R u18 Z1087 18),(R Z3977 u79 79),(R u18 Z1087 18),(R u18 Z1087 18)⟩,Z1645,Z2665⟩,⟨⟨Z489,Z3762,Z489,Z489⟩,⟨Z1213,(R (R Z4044 u91 91) u115 115),Z1213,Z1213⟩,Z1855,(R u127 Z2847 127)⟩,⟨⟨Z718,Z3861,Z718,Z718⟩,Z1394,(R (R Z2193 u47 47) u59 59),Z2977⟩,⟨⟨Z949,(R Z3960 u126 126),Z949,Z949⟩,(R Z1499 u95 95),(R (R Z2461 u16 16) u64 64),(R (R Z3200 u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z3620,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1156,(R Z3983 u91 91),Z1156,Z1156⟩,Z1652,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z522,Z3801,Z522,Z522⟩,⟨Z1268,(R Z4048 u91 91),Z1268,Z1268⟩,(R (R (R Z1982 u7 7) u47 47) u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z3875,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1433,Z2229,(R u127 Z3056 127)⟩,⟨⟨(R u82 Z998 82),(R (R Z3964 u79 79) u91 91),(R u82 Z998 82),(R u82 Z998 82)⟩,Z1527,(R (R Z2537 u97 97) u115 115),(R u127 Z3250 127)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p559139 ok559139)
