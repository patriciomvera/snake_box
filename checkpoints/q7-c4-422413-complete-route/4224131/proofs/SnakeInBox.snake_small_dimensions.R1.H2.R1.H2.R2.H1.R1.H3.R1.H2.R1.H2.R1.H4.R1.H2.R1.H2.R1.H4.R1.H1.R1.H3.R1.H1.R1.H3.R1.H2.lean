import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s1238581 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 106115288703129) (lf 2039929) (lf 16643981398)) (node (lf 84628054252200188107210760) (lf 1646787) (lf 3342663) (lf 84628054252200188107210760)) (node (lf 1368103) (lf 136354006106264) (lf 100065222246416) (lf 1368103)) (node (lf 132503030849709) (lf 1925227) (lf 102266258800686) (lf 132503030849709))) (node (node (lf 22541666230281) (lf 68723570810909) (lf 1711436585663037500) (lf 22541666230281)) (node (lf 85837127663781805736280076) (lf 15638012041) (lf 3440993) (lf 85837127663781805736280076)) (node (lf 7046832169) (lf 1585320401323098192) (lf 15369175064) (lf 7046832169)) (node (lf 102816485367955) (lf 132507057873069) (lf 105565330604086) (lf 102816485367955))) (node (node (lf 1187979) (lf 139101174472861) (lf 3383707) (lf 1187979)) (node (lf 53328528793617) (lf 1728595) (lf 3375473) (lf 53328528793617)) (node (lf 129205167038635) (lf 893029) (lf 12885426206) (lf 129205167038635)) (node (lf 12685090997) (lf 1657386792259289136) (lf 12482953274) (lf 12685090997))) (node (node (lf 12013756563) (lf 106115557171377) (lf 3211569) (lf 12013756563)) (node (lf 352291) (lf 1540279456911474758) (lf 3539321) (lf 352291)) (node (lf 15906250925) (lf 62129454243913) (lf 12214255651) (lf 15906250925)) (node (lf 100617260679318) (lf 68727597867123) (lf 128655746220096) (lf 100617260679318)))) (node (node (node (lf 1597575) (lf 9150418326558640242840) (lf 1693419988130136120) (lf 1876064)) (node (lf 7969822190145161576596) (lf 1745097) (lf 3359063) (lf 7969822190145161576596)) (node (lf 127005338443943) (lf 1558296054712582170) (lf 9664462864) (lf 127005338443943)) (node (lf 132504104607919) (lf 130307900334251) (lf 11677646894) (lf 132504104607919))) (node (node (lf 1138699) (lf 106115557187757) (lf 139104664527037) (lf 1138699)) (node (lf 8117414157133615939732) (lf 12175328511995280900106) (lf 3539297) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 12986944727638820388896) (lf 100066027552796) (lf 15637749927)) (node (lf 133602945163411) (lf 139104396091565) (lf 12214550582) (lf 133602945163411))) (node (node (lf 1433739) (lf 532527) (lf 3522841) (lf 1433739)) (node (lf 53328528777241) (lf 50033618214931) (lf 3482023) (lf 53328528777241)) (node (lf 129204361715851) (lf 2007269) (lf 737310) (lf 129204361715851)) (node (lf 16443220149) (lf 16175169712) (lf 15369453626) (lf 16443220149))) (node (node (lf 10182981059645553156114) (lf 869298094524989600) (lf 3277117) (lf 10182981059645553156114)) (node (lf 1400995) (lf 66526963769431) (lf 3391869) (lf 1400995)) (node (lf 3288719399) (lf 132506789404873) (lf 12886237248) (lf 3288719399)) (node (lf 66524279119897) (lf 139104933028083) (lf 138551351017536) (lf 66524279119897)))) (node (node (node (lf 1335443) (lf 846779546229620890) (lf 136904835801273) (lf 15705350250)) (node (lf 50029859676187) (lf 1876181) (lf 3490135) (lf 50029859676187)) (node (lf 127005875364007) (lf 68725718605901) (lf 10939990040) (lf 127005875364007)) (node (lf 132504104607913) (lf 15772434602) (lf 15369355310) (lf 132504104607913))) (node (node (lf 1269899) (lf 139100906021045) (lf 139104060407996) (lf 1269899)) (node (lf 1318945) (lf 100344827939109294114947084) (lf 3408231) (lf 1318945)) (node (lf 15637749897) (lf 106994141352965631956762658) (lf 10469769244) (lf 15637749897)) (node (lf 3825639475) (lf 9298226494919463764140) (lf 126456051843126) (lf 3825639475))) (node (node (lf 11879456909) (lf 483359) (lf 3195173) (lf 11879456909)) (node (lf 53328528744465) (lf 6241853525) (lf 3473779) (lf 53328528744465)) (node (lf 8633913990596238000266) (lf 1612345848116068390) (lf 15435874334) (lf 8633913990596238000266)) (node (lf 101717107957927) (lf 1666395641519685682) (lf 136351925076026) (lf 101717107957927))) (node (node (lf 47832447049751) (lf 106115221553312) (lf 3440961) (lf 47832447049751)) (node (lf 1417379) (lf 53332287332377) (lf 3506557) (lf 1417379)) (node (lf 11745452199) (lf 136905372803273) (lf 1335392) (lf 11745452199)) (node (lf 101717107974297) (lf 139104664576181) (lf 15436636262) (lf 101717107974297)))) (node (node (node (lf 4765048839) (lf 102816283967642) (lf 136904768684216) (lf 16913309820)) (node (lf 102814874558603) (lf 5436416071) (lf 3473755) (lf 102814874558603)) (node (lf 8486285992611741450374) (lf 68725987057693) (lf 105563317338136) (lf 8486285992611741450374)) (node (lf 92484965266054652776169490) (lf 68727060930637) (lf 133052584837166) (lf 92484965266054652776169490))) (node (node (lf 9887797121270329483274) (lf 106115557138589) (lf 3350935) (lf 9887797121270329483274)) (node (lf 18144022437905) (lf 62128917192781) (lf 3391851) (lf 18144022437905)) (node (lf 90067113590792198824411146) (lf 8929260084949279064226) (lf 1335326) (lf 90067113590792198824411146)) (node (lf 7852236853) (lf 62129454063665) (lf 136351656640566) (lf 7852236853))) (node (node (lf 14161191059) (lf 11732417493144888000542) (lf 3326245) (lf 14161191059)) (node (lf 106113677893777) (lf 14832836821) (lf 3408249) (lf 106113677893777)) (node (lf 11879686315) (lf 15571148966) (lf 16643981342) (lf 11879686315)) (node (lf 828762948696850582) (lf 134156727763122) (lf 12885639232) (lf 828762948696850582))) (node (node (lf 83573018345606) (lf 1728707) (lf 3178821) (lf 83573018345606)) (node (lf 1482925) (lf 136903761928345) (lf 85771570872336) (lf 1482925)) (node (lf 62125695639569) (lf 9150666052579048063144) (lf 16241680498) (lf 62125695639569)) (node (lf 136902151184567) (lf 9298276040563618513076) (lf 16644595832) (lf 136902151184567))))) (node (node (node (node (lf 1138823) (lf 136902151184565) (lf 66528306077785) (lf 786522)) (node (lf 88520954929301) (lf 1679555) (lf 3162443) (lf 88520954929301)) (node (lf 56628540203047) (lf 50033349713947) (lf 102264245534736) (lf 56628540203047)) (node (lf 106114751783081) (lf 1630362445917470794) (lf 105564793733166) (lf 106114751783081))) (node (node (lf 92918464454791) (lf 68723570745373) (lf 1711436585662906428) (lf 92918464454791)) (node (lf 85837127663781805736230924) (lf 127557845983368) (lf 3473761) (lf 85837127663781805736230924)) (node (lf 11879653543) (lf 1585320401323098144) (lf 136349643374616) (lf 11879653543)) (node (lf 133603213615283) (lf 139104127639757) (lf 12214362166) (lf 133603213615283))) (node (node (lf 11745239175) (lf 9298010295745849426076) (lf 3326221) (lf 11745239175)) (node (lf 53330676293663) (lf 63227757764691) (lf 3408241) (lf 53330676293663)) (node (lf 129204227498123) (lf 1876195) (lf 548894) (lf 129204227498123)) (node (lf 12416622741) (lf 132507057856689) (lf 12482986042) (lf 12416622741))) (node (node (lf 14161240211) (lf 106115557171361) (lf 3162419) (lf 14161240211)) (node (lf 417827) (lf 1540279456911474710) (lf 3187075) (lf 417827)) (node (lf 15906349229) (lf 66528037642313) (lf 12215148598) (lf 15906349229)) (node (lf 1515577) (lf 68727329415221) (lf 131954281152576) (lf 1515577)))) (node (node (node (lf 1204363) (lf 1531963) (lf 1693419987324829752) (lf 16643981408)) (node (lf 7969822186296669536392) (lf 1876169) (lf 3408215) (lf 7969822186296669536392)) (node (lf 100616656707719) (lf 1810525) (lf 15369109520) (lf 100616656707719)) (node (lf 106114751766673) (lf 15839617250) (lf 11677679662) (lf 106114751766673))) (node (node (lf 5033271307) (lf 106115557187741) (lf 139104597410012) (lf 5033271307)) (node (lf 8117414157133615890572) (lf 7315497035) (lf 3162467) (lf 8117414157133615890572)) (node (lf 12416589993) (lf 1859683) (lf 102265050841116) (lf 12416589993)) (node (lf 133603213598867) (lf 139104127393965) (lf 12214599734) (lf 133603213598867))) (node (node (lf 1433735) (lf 532511) (lf 3522845) (lf 1433735)) (node (lf 35736342732817) (lf 116562394103954) (lf 3506545) (lf 35736342732817)) (node (lf 129205167022219) (lf 1892455) (lf 786462) (lf 129205167022219)) (node (lf 9002857885867424759956) (lf 16175136944) (lf 126456320278586) (lf 9002857885867424759956))) (node (node (lf 1237015) (lf 106115490054320) (lf 3244351) (lf 1237015)) (node (lf 1466531) (lf 53332287348761) (lf 3416479) (lf 1466531)) (node (lf 97318524510375) (lf 132506789404841) (lf 1597603) (lf 97318524510375)) (node (lf 66524816023593) (lf 136905641320661) (lf 1597530) (lf 66524816023593)))) (node (node (node (lf 1597587) (lf 103366643826858) (lf 136905574121688) (lf 16108003440)) (node (lf 50029725442067) (lf 1026937276964864194) (lf 3359067) (lf 50029725442067)) (node (lf 127005338427527) (lf 68725718605853) (lf 95667712540696) (lf 127005338427527)) (node (lf 132504104607889) (lf 1941613) (lf 126455514972206) (lf 132504104607889))) (node (node (lf 1400971) (lf 103916399599773) (lf 3195139) (lf 1400971)) (node (lf 18144022470681) (lf 15906611405) (lf 3457383) (lf 18144022470681)) (node (lf 8560118009301034123400) (lf 106994141370980030466244642) (lf 15369207836) (lf 8560118009301034123400)) (node (lf 7852171315) (lf 9298240007367613317292) (lf 128655075131446) (lf 7852171315))) (node (node (lf 11879587985) (lf 450607) (lf 3227941) (lf 11879587985)) (node (lf 53330676293657) (lf 14564368595) (lf 3506547) (lf 53330676293657)) (node (lf 1417261) (lf 128108608643239) (lf 15704342558) (lf 1417261)) (node (lf 101717107957911) (lf 1666395090623021106) (lf 138550948364346) (lf 101717107957911))) (node (node (lf 84022336846697872777953286) (lf 581699) (lf 3473729) (lf 84022336846697872777953286)) (node (lf 1417385) (lf 66526963769417) (lf 3539325) (lf 1417385)) (node (lf 96768768688294) (lf 136905372803241) (lf 15436374118) (lf 96768768688294)) (node (lf 136901614297269) (lf 134706483601589) (lf 15705071722) (lf 136901614297269)))) (node (node (node (lf 1237127) (lf 1548349) (lf 1121530463204868280) (lf 1237127)) (node (lf 85772310036618) (lf 4899528713) (lf 3318163) (lf 85772310036618)) (node (lf 1384489) (lf 139103053717661) (lf 13087473688) (lf 1384489)) (node (lf 102816619602099) (lf 68727060930605) (lf 136351119769646) (lf 102816619602099))) (node (node (lf 95118293082253) (lf 139101174472885) (lf 3449251) (lf 95118293082253)) (node (lf 35736342749209) (lf 62127843418129) (lf 3441003) (lf 35736342749209)) (node (lf 102816082665643) (lf 8929278099347788546210) (lf 11677319198) (lf 102816082665643)) (node (lf 12416622771) (lf 1657386792527921232) (lf 138550679928886) (lf 12416622771))) (node (node (lf 10403111059) (lf 1581121) (lf 3211559) (lf 10403111059)) (node (lf 106113677861009) (lf 16443449557) (lf 3424633) (lf 106113677861009)) (node (lf 12684992683) (lf 15503999142) (lf 16912449566) (lf 12684992683)) (node (lf 101167352135846) (lf 1099011914909499570) (lf 12885688384) (lf 101167352135846))) (node (node (lf 100065692762246) (lf 1859779) (lf 3195205) (lf 100065692762246)) (node (lf 1876141) (lf 136354006204616) (lf 9663922192) (lf 1876141)) (node (lf 62126769446929) (lf 8855486620552901755048) (lf 16644333688) (lf 62126769446929)) (node (lf 101717107875993) (lf 9150688575524852891828) (lf 16913031292) (lf 101717107875993))))) (node (node (node (node (lf 1204359) (lf 106115288604825) (lf 1693419988130267224) (lf 1876058)) (node (lf 119307817394327) (lf 1745091) (lf 3342667) (lf 119307817394327)) (node (lf 88858040197222780681601030) (lf 1558296054712647754) (lf 105562780467216) (lf 88858040197222780681601030)) (node (lf 132503030849705) (lf 1630362445917470762) (lf 11677491246) (lf 132503030849705))) (node (node (lf 756688309946753158) (lf 95507501207548606221221916) (lf 1711436585126035516) (lf 756688309946753158)) (node (lf 121506840682651) (lf 58829979623499) (lf 3490145) (lf 121506840682651)) (node (lf 12416524455) (lf 1585320401323032608) (lf 10469228572) (lf 12416524455)) (node (lf 102816619585683) (lf 139104127639725) (lf 13087719478) (lf 102816619585683))) (node (node (lf 1187975) (lf 532539) (lf 3293461) (lf 1187975)) (node (lf 18143888220177) (lf 63227623530515) (lf 3441009) (lf 18143888220177)) (node (lf 102816082649227) (lf 1908965) (lf 1597470) (lf 102816082649227)) (node (lf 16443187381) (lf 16175169768) (lf 12483035194) (lf 16443187381))) (node (node (lf 14161436819) (lf 106115557105825) (lf 3309875) (lf 14161436819)) (node (lf 811043) (lf 1540279456911376406) (lf 3219847) (lf 811043)) (node (lf 8707709976289488486540) (lf 66528037642281) (lf 12482723875) (lf 8707709976289488486540)) (node (lf 66524279136281) (lf 68727597867093) (lf 133053792796736) (lf 66524279136281)))) (node (node (node (lf 1335435) (lf 103916399648939) (lf 136905641238745) (lf 16912449632)) (node (lf 7969822190145161560200) (lf 1745101) (lf 3424599) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 68725987057755) (lf 85772107743256) (lf 127005875314855)) (node (lf 132504104607917) (lf 129758144512170) (lf 11677728814) (lf 132504104607917))) (node (node (lf 5033385995) (lf 139101174472891) (lf 139104597409980) (lf 5033385995)) (node (lf 2080595991) (lf 5167996941) (lf 3342691) (lf 2080595991)) (node (lf 15637815465) (lf 63229100089443) (lf 105563585773596) (lf 15637815465)) (node (lf 8929061900174174208146) (lf 9298240007368016167084) (lf 12214640694) (lf 8929061900174174208146))) (node (node (lf 95667176423558) (lf 483383) (lf 3522847) (lf 95667176423558)) (node (lf 53328528777233) (lf 5973385299) (lf 3359091) (lf 53328528777233)) (node (lf 6862972516324592599178) (lf 1612345848116297798) (lf 827422) (lf 6862972516324592599178)) (node (lf 1499191) (lf 1666395641519816786) (lf 131953878499386) (lf 1499191))) (node (node (lf 47830836387863) (lf 106115490054304) (lf 3350935) (lf 47830836387863)) (node (lf 1859747) (lf 66526426882073) (lf 3441021) (lf 1859747)) (node (lf 11879702699) (lf 136904835915977) (lf 1335382) (lf 11879702699)) (node (lf 66524279021593) (lf 136905641320629) (lf 1597536) (lf 66524279021593)))) (node (node (node (lf 873787397950750854) (lf 103366643826842) (lf 136905574121656) (lf 16242221170)) (node (lf 50031738740763) (lf 56630687899719) (lf 3391835) (lf 50031738740763)) (node (lf 127005875298439) (lf 68725987057749) (lf 100065759117336) (lf 127005875298439)) (node (lf 8855234388183685070992) (lf 68727060930667) (lf 128654538260526) (lf 8855234388183685070992))) (node (node (lf 11476885643) (lf 139100906021037) (lf 3293443) (lf 11476885643)) (node (lf 35736342749213) (lf 14832738445) (lf 3506535) (lf 35736342749213)) (node (lf 1400875) (lf 133606435250403) (lf 138548935098396) (lf 1400875)) (node (lf 4094107701) (lf 1974385) (lf 131953610063926) (lf 4094107701))) (node (node (lf 792721505079361672) (lf 450591) (lf 3260709) (lf 792721505079361672)) (node (lf 53330676293649) (lf 14832804051) (lf 3252619) (lf 53330676293649)) (node (lf 3020251149) (lf 15571149026) (lf 16107044894) (lf 3020251149)) (node (lf 101717107859607) (lf 134156727894226) (lf 13087801408) (lf 101717107859607))) (node (node (lf 100615582834835) (lf 614467) (lf 3522881) (lf 100615582834835)) (node (lf 1482921) (lf 53332287234073) (lf 3383707) (lf 1482921)) (node (lf 1450033) (lf 132506789159081) (lf 15704809578) (lf 1450033)) (node (lf 106115288719529) (lf 139104933028053) (lf 16107724912) (lf 106115288719529)))) (node (node (node (lf 1368199) (lf 68723570860061) (lf 2072701) (lf 1368199)) (node (lf 1286173) (lf 5973352521) (lf 3375457) (lf 1286173)) (node (lf 2751782921) (lf 139103053652125) (lf 10201251864) (lf 2751782921)) (node (lf 100617462112403) (lf 139104396091627) (lf 138550143057966) (lf 100617462112403))) (node (node (lf 918828891648401546) (lf 106115557073053) (lf 3482023) (lf 918828891648401546)) (node (lf 53328528793625) (lf 62128917192777) (lf 3457387) (lf 53328528793625)) (node (lf 129204361732267) (lf 827491) (lf 12214255646) (lf 129204361732267)) (node (lf 12685058227) (lf 1657386792527921200) (lf 105565599039546) (lf 12685058227))) (node (node (lf 12013723795) (lf 4362543153) (lf 3162411) (lf 12013723795)) (node (lf 88521156264080) (lf 16443482325) (lf 3449251) (lf 88521156264080)) (node (lf 15906218155) (lf 1908841) (lf 11677319203) (lf 15906218155)) (node (lf 101167352135830) (lf 133605831098546) (lf 15369502784) (lf 101167352135830))) (node (node (lf 1253401) (lf 630857) (lf 3342661) (lf 1253401)) (node (lf 1876149) (lf 119311240331416) (lf 10939924496) (lf 1876149)) (node (lf 91880723694654925561987088) (lf 9150634525732254580904) (lf 16912769148) (lf 91880723694654925561987088)) (node (lf 136901614297257) (lf 9298262528114529304756) (lf 786518) (lf 136901614297257))))) (node (node (node (node (lf 1335431) (lf 136902151184553) (lf 1693419988130267192) (lf 16912449626)) (node (lf 119309428072601) (lf 1679561) (lf 3457357) (lf 119309428072601)) (node (lf 100617059377319) (lf 1558296054712647706) (lf 13087408144) (lf 100617059377319)) (node (lf 106114751783057) (lf 1630361895557480490) (lf 13087653934) (lf 106114751783057))) (node (node (lf 900812294115631238) (lf 106115557187765) (lf 139104664527069) (lf 900812294115631238)) (node (lf 6936696433977169445004) (lf 58829040082955) (lf 3514795) (lf 6936696433977169445004)) (node (lf 11342766217) (lf 1585320401054597152) (lf 95667980976156) (lf 11342766217)) (node (lf 133603213631667) (lf 130307900154029) (lf 12214517814) (lf 133603213631667))) (node (node (lf 1433745) (lf 532535) (lf 3211543) (lf 1433745)) (node (lf 35736342732825) (lf 63228026216531) (lf 3457393) (lf 35736342732825)) (node (lf 129205167055019) (lf 1941733) (lf 704542) (lf 129205167055019)) (node (lf 12685058197) (lf 132506990739632) (lf 12483076154) (lf 12685058197))) (node (node (lf 29139004497941) (lf 106115288670369) (lf 3244349) (lf 29139004497941)) (node (lf 1368227) (lf 1777753) (lf 3375485) (lf 1368227)) (node (lf 1433647) (lf 136905372803303) (lf 12483584058) (lf 1433647)) (node (lf 66524816023605) (lf 68727597867061) (lf 136352327729216) (lf 66524816023605)))) (node (node (node (lf 1597579) (lf 102816351084699) (lf 136905641107641) (lf 15436914790)) (node (lf 1269787) (lf 1876173) (lf 3473751) (lf 1269787)) (node (lf 100617059360903) (lf 53332555816989) (lf 10200793112) (lf 100617059360903)) (node (lf 106114751733905) (lf 15839617194) (lf 11677769774) (lf 106114751733905))) (node (node (lf 5033517067) (lf 103916399665309) (lf 139104597278908) (lf 5033517067)) (node (lf 1288047087694594070) (lf 6241787981) (lf 3359079) (lf 1288047087694594070)) (node (lf 15637881001) (lf 106993846205060452603936802) (lf 10469720092) (lf 15637881001)) (node (lf 1482805) (lf 8855504637150434525356) (lf 15369420854) (lf 1482805))) (node (node (lf 1187857) (lf 483375) (lf 3178789) (lf 1187857)) (node (lf 53330676293661) (lf 5704933397) (lf 3424627) (lf 53330676293661)) (node (lf 8633859947400709554314) (lf 1612345848116297766) (lf 1875998) (lf 8633859947400709554314)) (node (lf 3825655859) (lf 1666395641519816754) (lf 133053390143546) (lf 3825655859))) (node (node (lf 47830433718279) (lf 106115489988768) (lf 3375425) (lf 47830433718279)) (node (lf 10773348927599370633250) (lf 66526963769429) (lf 3473789) (lf 10773348927599370633250)) (node (lf 11879702695) (lf 136904835915945) (lf 1335386) (lf 11879702695)) (node (lf 106115288719541) (lf 139104664576213) (lf 1876163) (lf 106115288719541)))) (node (node (node (lf 4764917767) (lf 103366643761306) (lf 136905573990584) (lf 16644874360)) (node (lf 102814874558611) (lf 12027736542807803314182) (lf 3440987) (lf 102814874558611)) (node (lf 6715398561535624495238) (lf 68725987057741) (lf 102264782405656) (lf 6715398561535624495238)) (node (lf 1466419) (lf 62129722712109) (lf 131953073193006) (lf 1466419))) (node (node (lf 42333143965709) (lf 139100906021021) (lf 3326211) (lf 42333143965709)) (node (lf 53328528793629) (lf 15906480269) (lf 3359083) (lf 53328528793629)) (node (lf 58827831894059) (lf 8634112179769926238370) (lf 286750) (lf 58827831894059)) (node (lf 7852204085) (lf 62129722695729) (lf 133053121708086) (lf 7852204085))) (node (node (lf 1812127763) (lf 385055) (lf 3309861) (lf 1812127763)) (node (lf 106113677893785) (lf 16443416787) (lf 3375481) (lf 106113677893785)) (node (lf 4094042157) (lf 127558852821158) (lf 16241279006) (lf 4094042157)) (node (lf 100617327796375) (lf 134156727894194) (lf 12885606464) (lf 100617327796375))) (node (node (lf 100615582834823) (lf 811075) (lf 3547567) (lf 100615582834823)) (node (lf 1876137) (lf 66526963769369) (lf 83572547584016) (lf 1876137)) (node (lf 62125695688721) (lf 136904835670185) (lf 16107462768) (lf 62125695688721)) (node (lf 106115288719513) (lf 139104933028021) (lf 16241942642) (lf 106115288719513)))) (node (node (node (lf 11208417415) (lf 68723839311901) (lf 1711436585663037532) (lf 11208417415)) (node (lf 85837127663781805736280084) (lf 15638143177) (lf 3408225) (lf 85837127663781805736280084)) (node (lf 3825606697) (lf 121510263619740) (lf 10201333784) (lf 3825606697)) (node (lf 133602945179827) (lf 132507057873101) (lf 102266795671606) (lf 133602945179827))) (node (node (lf 11745239179) (lf 139101174472877) (lf 3547567) (lf 11745239179)) (node (lf 35736342749201) (lf 62128917192721) (lf 3285391) (lf 35736342749201)) (node (lf 102815948431499) (lf 860261) (lf 12482723870) (lf 102815948431499)) (node (lf 16443154611) (lf 1657386792527724592) (lf 13087752250) (lf 16443154611))) (node (node (lf 14161207443) (lf 11806208974138999439392) (lf 3326251) (lf 14161207443)) (node (lf 319523) (lf 16443416725) (lf 3506553) (lf 319523)) (node (lf 12685025453) (lf 66528037642343) (lf 11678277678) (lf 12685025453)) (node (lf 101167352037526) (lf 2007157) (lf 126456722931776) (lf 101167352037526))) (node (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 3162439) (lf 84628054252200188107210772)) (node (lf 1026919682631073954) (lf 136354006204568) (lf 95667175669776) (lf 1026919682631073954)) (node (lf 106114751783085) (lf 9150666052578913616040) (lf 100067235512366) (lf 106114751783085)) (node (lf 136901614297241) (lf 9298276040562678857908) (lf 1876054) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132257c4f5095d 0x10fc23a461b8066 0x187626e84da88eb 0x131626d84dd0989) (w 0x128230fc33506a9 0x188e26d862189ba 0x189e2048625864e 0x1022314c35f0809)) (q (w 0x135a21dc43b09b6 0xafc27d462b895e 0x12ce21e84b28c5b 0x1132317c12906fd) (w 0x43c0ef443f887e 0x23c10b444d80ee 0x14ec0a3853e8c63 0x18d613d838a8c67))) (q (q (w 0x18de15f80d1064d 0x16862d082550a81 0x2fe06180bf0a11 0x18e612482450b01) (w 0x18ee07581ab0029 0xffa231c4e308c5 0x574216463d838a 0x4441ab463f82b6)) (q (w 0x190e10080fe8c83 0x191627484eb093d 0x11042734647864a 0x192e25384a48c93) (w 0x14fa326c19104e1 0x26400a464f849a 0x13d42494651812e 0x52329c49d0927)))) (q (q (q (w 0x522b7c5eb0ade 0x522f5c57d0bf6 0x522b4c5d50ad2 0x522b8c5710bda) (w 0x11f22b3c5bf0ace 0x17b622c827f0872 0x10aa2fdc2050c85 0x1232321c3470692)) (q (w 0x13d4244465589ba 0x91412885408caf 0x16942b180148cb3 0x19760bf826e8cb7) (w 0xba42dc465f847e 0x1272330c5ab0b4e 0x13ac27446638cae 0x199e09480fe8ccb))) (q (q (w 0x15fc113818301fd 0x57c2cf85af0ac6 0x19a60bf80fe8ac7 0x15b62ff856d01fd) (w 0x10b22ffc47904fd 0x3fa335c3470692 0x11622bec6190afa 0x5221cc0ef0872)) (q (w 0x85c10980610062 0x91c29e44598276 0x19a60c18668848f 0x8a413581590425) (w 0xd241f686668cdb 0x199e07384170832 0x19be10a80350425 0x9aa338c147071d))))) (q (q (q (q (w 0x191419446738312 0x19de1f483d68ceb 0x122c24ac4eb0929 0x19e616385488917) (w 0x19ee07380eb03b5 0x160233ec1bd03b5 0x14fa33fc53b04a2 0x1a0633f8257049e)) (q (w 0x19ec088867d0cd1 0x19ee08883588cd3 0x19f62a280490029 0x1a0e2a082490a75) (w 0x1a0c12582570b05 0x1a1613d835a8d07 0x85a343c35f06a1 0x161c00a46898062))) (q (q (w 0xcb42a9468b8abe 0xd241ea468d8aae 0x39c08c468f8686 0x1a4e09483ca8d23) (w 0x89c34ac19b0425 0xd141a484148d2f 0x1d40d281dc8d33 0x10f621e84c68d37)) (q (w 0x131e007838f0675 0x1a762c482e90b35 0x14c430683130c05 0x56c0b1838e8c07) (w 0x1a7e1f084088c1b 0x133a25bc4f5096d 0x13d426644cf89ba 0x1a8e09783ca8d43)))) (q (q (q (w 0x1332352c6a10981 0xd1c1d846498c92 0x6ec0e082148763 0x1aa633284d88d4f) (w 0x1562355c2f70811 0x1a8426b46ad87c2 0x13341e746af879e 0x1ab42ad44418882)) (q (w 0x10ee21d84ec899b 0xf2a261c6650985 0x79435546ad8312 0x3b41a183388d57) (w 0x1ac626484bc8673 0x10b225cc4eb0971 0x7d413546b387be 0x1ade16e84308d6b))) (q (q (w 0x10ba241c4e30905 0xe5421246b9845a 0x1af61ca83be8d77 0xf141e4812d06f9) (w 0x1b06315834e8d7f 0x104c20c81c507f9 0x1b1617684088d87 0xdea363c4170bcd)) (q (w 0x1b262098417025e 0x144628d85110029 0x146e13881c104dd 0x862365c1a703c1) (w 0x17b407746cd834e 0xcde1a183368bdb 0x132a367c2bf064d 0x49407f44cb894e)))))) (q (q (q (q (q (w 0x7740f081c10282 0x1b460d382150432 0x1b4e209812f082d 0xf7236ac42f0b39) (w 0x7b404046d7834e 0x58c07f40218042 0x105c369842b0382 0x1b660c883c68857)) (q (w 0x9b21c1c3950705 0x132424c46db81ae 0x12661c38305097a 0x12f60df81c90425) (w 0xd7c17b86250815 0xc1c32983228c4b 0x10dc23684848ca7 0x1292242c0010552))) (q (q (w 0x69c1eb44a58996 0x1b761d080fe8997 0x105c36986c90376 0x123431083228dbf) (w 0x15fc12a853a891b 0x1b360a586cc8c43 0x48c34846e18d02 0x1b9605b85268dc7)) (q (w 0x1b8601886e10c41 0x18ec373c24d0b01 0x161c37083eb07b2 0xf741c482188dd3) (w 0x1b9e2c386e70c76 0x2dc275849f0645 0x194420f852709d2 0x16342c0869d061a)))) (q (q (q (w 0x157c126858b0a76 0xfbc2ce83930b0e 0x1b9c03083d907be 0x157c2c386e1002a) (w 0x5740a646518dd2 0x1b9e1ee83910c76 0xd740ed86e30795 0x18a420281e30b2e)) (q (w 0x13a427584d90812 0x162c2c9830d083e 0x16742c6859b0d3a 0xf641ef83eb07de) (w 0xcd4328857f0352 0x1b8400a83930dce 0x149a328c55f0b0e 0xc34187859d046e))) (q (q (w 0x1b5618686d50dc3 0x69c371c2550afd 0xf64373c53b0d02 0x1a0a1f5c3eb0dd3) (w 0x84c10c809b0456 0xc36b81a70712 0x7ec0ef46eb800a 0x1bac34046ed8216)) (q (w 0x1b5618586d48dd7 0x1b8a377c22b0db5 0x9fa375c53b0dd6 0x1b94191447d88fa) (w 0x1bc612086da8dcb 0x1b22328c6eb0ca1 0x102a369c6d30dba 0x18ae1af834d0c56))))) (q (q (q (q (w 0x9c2248c4a70921 0x78c13844a78bf6 0x199c17383228bf7 0x7d429381db016e) (w 0x84c07f83ff0456 0x1a04341857f0d2e 0x16442af853b04aa 0x107c27484eb093e)) (q (w 0xf641ee83df0712 0xe9c1c9830d0dce 0x194414983a30b3a 0x1a42328c5910b0e) (w 0x1b760ed81dd003e 0x19462c586510b19 0x9fc25584e308f1 0x1b46368857e88f3))) (q (q (w 0x16442af868104aa 0xb2c02f80630a76 0x1bae14686510b0e 0x2c4061826f0b05) (w 0x194c31886808de7 0x5840ae81630de6 0x164420e830d0766 0x8b434046318a76)) (q (w 0x167421786f38d06 0x162c364869d0c62 0xa4c16982d705aa 0xb042c385910dd6) (w 0x129a318c58d0ca2 0x160c27f85130326 0x2c406180c1017a 0xb8a0c9c5910abe)))) (q (q (q (w 0x2b4253c4a10caa 0x2b60c986530646 0xf5c1c482130d01 0x105c36986df0382) (w 0xa4c16b82d30abe 0x16442c38631073e 0x1c436846558ca2 0x13d424482e300d6)) (q (w 0x23c04a849d0b02 0x195434e86530646 0x14ec2c68193061a 0x162c1d082c10abe) (w 0x18c42c4839d0b3a 0x1062038c6510b22 0x2561b78357024a 0xfb414983a701fd))) (q (q (w 0x25420b819385ae 0x10ac21743a7866a 0xfa414982d305aa 0x15427f42d58746) (w 0xc8419182bf0162 0x107c27484eb093e 0x2540c94055861a 0x19441738071066a)) (q (w 0xe8e2af85910b0e 0xd5c093812300a9 0x64c149836f056e 0xcd41c983df05ae) (w 0x194416a859d00e2 0x1562af85910b0e 0xecc093c15d0721 0xf5c03282cb051a))))))) (q (q (q (q (q (q (w 0x165c038833500aa 0x16442c3865105aa 0x49c07f40558abe 0x2541d383d70376) (w 0xcd402a82e70746 0x16442c3865100e2 0x1562c5858d0abe 0x1541aa862f06b5)) (q (w 0x15603883350b22 0x2b204ac3670825 0x14ec2c6830d0d3a 0xb5c2c58589012a) (w 0xe7c2ce829305a6 0x164402a839d0742 0x1c432882c10b0e 0x1c6094837a80ab))) (q (q (w 0x2561f6819f07b1 0x199c00a869b05f9 0x7e40ee81db003e 0x1a0c0d381410296) (w 0xe3c12a857f0d02 0x1542c3855f0a76 0xf740df83fe815b 0x188c202412787aa)) (q (w 0x3d400f81188327 0x18f41ff81db03ba 0x9542bf81a707b2 0x157c20e853b0d02) (w 0x83421641198b22 0xc7437242b787b2 0x1b8437242d58616 0x128416a8431046e)))) (q (q (q (w 0xf7c20284db09ba 0x14ec1c78681056e 0x1a7408c859d06be 0x16342cd85970b26) (w 0x16442c38293015a 0x1b8a056c58b00aa 0xdcc0ac80ff012a 0x14ec1c783c50792)) (q (w 0x157c2c88055015a 0x2b42c880550d7e 0x2aa08cc3eb015b 0x13fc293826f00a2) (w 0xafc05880b70436 0x13b419083230846 0x1a0c26d84dd0942 0x14ec2c985970c52))) (q (q (w 0x1a742c586bf061a 0xb7c16e859d0b1a 0x164437483df07de 0x15405681190b36) (w 0x2ae115821480a3 0x144056c3350715 0x7c0ed405180aa 0x7e420b411983ba)) (q (w 0xade13d8338846f 0x6b216ac0ed066d 0x39c08b41ad81d6 0xb2e13c82ca822f) (w 0xff216fc34907f5 0x3b419d43378692 0x536074814c8673 0x53a0a8c0e902a1))))) (q (q (q (q (w 0xd241fc414f81d2 0xe8e1a4863c8677 0xeba1d3c34907fd 0xd141bc43af868e) (w 0xdee1a2837a86f3 0xeca1bfc34506fd 0xd1c1d643b3868e 0xdf61a2837c875b)) (q (w 0x662154c2750551 0x37c08240e381c6 0x386070813881bf 0xcc2082c273052d) (w 0x394197413981ca 0x39607283328333 0x19a2139c0770dd9 0x9d4242429784c2))) (q (q (w 0xcc629c867c865f 0x1162199c0ed098d 0x10d400040f181e2 0xfbe21b800087d7) (w 0x3ba000c4330001 0x114407743f9889e 0xff622980ee87f7 0x3ba1ffc45501dd)) (q (w 0x11ac12c40ef88ae 0x9fe23d827e84b3 0xac626484870561 0x112a215c4770891) (w 0x138c255443388ee 0x10de271847e886b 0x2224c4e308b9 0x13941fd400189ca)))) (q (q (q (w 0x9fe272827e87f7 0xffa1fec4d507f9 0x126c22243ff897e 0xfae24d83ea888b) (w 0x117a221c46d0885 0x11b41f7444b88da 0x39e073801487df 0x52076c0ed0029)) (q (w 0x3ac00a40e981d2 0x113e29c801481d7 0x52228c5730029 0x15dc00a44538af2) (w 0x115e2bd801488ab 0x5222cc5750029 0x1c07f401589fa 0x3600680fe800f))) (q (q (w 0x3fa008c01101fd 0x9dc09c40ff8ad6 0x66613b81988273 0x4e2072c27701c9) (w 0xcf40cc4139867a 0x39619e80e48333 0xce213bc27b05a9 0x9ec07643398686)) (q (w 0x3fe2f780fe81db 0x114219ec545089d 0x17dc229444f8be2 0x114e2fa845488a3) (w 0x116222ac5f908ad 0x141c00a44578be6 0xcce01a8332802b 0x584079837d0795)))))) (q (q (q (q (q (w 0x15fa22cc6bf0762 0x9342c1845d83f2 0x3400380ea88bf 0xa7614e85ec88d7) (w 0x1192236c035029d 0xb5c1ee43eb87d6 0x8f413742d787ae 0xb2e02f82ca88cb)) (q (w 0x108223bc033029d 0x1c345447b8986 0xf6223fc00d0022 0x8b421844858582) (w 0x12260fb8512890f 0x107a24dc6650961 0x122c17144ab8726 0xb1c176806d060e))) (q (q (w 0x117612a845c8917 0x1644101820708fd 0x10941c983c8897f 0x160431c845e8987) (w 0x13cc23a825e88bf 0xe440ae83b288eb 0x132600e80e6898f 0x167226ac05b0d15)) (q (w 0xe642f644db87c2 0x57c0ca44dd8736 0x9ba271c27104da 0x105a272c18d0452) (w 0xc4c18344e987be 0x7dc36d44eb8122 0x1a0c340857f0456 0x164423f44ed84aa)))) (q (q (q (w 0xc6c18e829288ff 0xf0408f84068637 0xe5420f431d86ca 0x13f60cc83ce89eb) (w 0xc8a283c12308fd 0x157e21185398c8a 0xeca27ac3e109e9 0xe4402a815d050e)) (q (w 0xb8a02ac335015a 0x8b410b456b8cae 0x129e25383228ae7 0x52c2bac099042d) (w 0x15e610d84228aef 0xe441c581410765 0x8a40a082168767 0x160e0d381da8af7))) (q (q (w 0x10522f8c3190649 0x120c2ff45f387be 0x17de0fc826a8907 0x10522fcc6450849) (w 0x10c2317c3f703e6 0x10ba318c3a5046a 0x78231cc3f70462 0x7cc20b463d834a)) (q (w 0x8bc0cd82148c8b 0x19560e483368ca3 0xdbc334c1fd0831 0x1afe1fb847e8cfb) (w 0x1b461bd80f5066d 0xc92322c3ed0c89 0x11e407246d3894a 0x1b7e1d4842c88f3))))) (q (q (q (q (w 0x1b72370c22904d5 0x10d41fc46dd834e 0x9f408240e581ca 0x15c1f7832f0902) (w 0xc141838017005a 0xe2a13ec2e305c2 0xd9c348432f856e 0x33419243ef86e6)) (q (w 0x12941df4481857e 0x412371c3250d23 0x41617182e1002e 0xcba13ec2c704f9) (w 0x374138432f8696 0x1ba61f084228dcb 0x11fa311c6230645 0x9f2375c23f0476))) (q (q (w 0x124c32b8381065e 0x15e61ef8578865f 0x11fa028c2d300a1 0x4ac1e546ed8322) (w 0x14602882fa8deb 0x86217dc3df07b1 0x15e41ec46f78356 0xcbc24e4579842a)) (q (w 0x4541ad432f8646 0x1bee08a83588df3 0xc9a37ec30d0b15 0xaf41b181938326) (w 0x17fc21b81048dff 0xf461ef83d0820b 0xf0221bc28d075d 0x1c0615f86cf094a)))) (q (q (q (w 0x105a381c2c705c5 0xfdc20d470587ee 0xea40c884bf08fe 0x1afa383c3c50796) (w 0x1bac1e4842d031a 0xf0c25f826a8d7f 0xdcc37586bf0752 0xfdc20a46bf8e0e)) (q (w 0x6340c884bf08fe 0x1bb60c686ec8dd7 0xc8a383c22b0d01 0x1a022fcc3190bf2) (w 0x1c2e23f8709844e 0x9c4136812d02be 0x1b84113847e8e1b 0x9f405685988e1f))) (q (q (w 0xe4c1ca834b0b2a 0x5d409683bd06f6 0xd742cb855d0b0a 0xdee373859884fb) (w 0x4a427581db058e 0x9ac383870f0a4e 0x195c249843d04fa 0x15fc191849d0946)) (q (w 0x1a042c582550daa 0x1c3405885890a76 0x16342ce8411081a 0x166213ec29f05ce) (w 0xe541f0859500a2 0x127c33284250846 0x1c1c29383190646 0x9c413580b10436)))))))) (q (q (q (q (q (q (q (w 0x166c1bf812d025e 0xb9c2c6859d0b2e 0xcda028c27d053e 0x103620a827d85b6) (w 0x1c3634086e70cd9 0x1b9c12a81db0afd 0x3e420647118a76 0x9b413580d9032a)) (q (w 0xafc34886ce8e27 0x1c5e0e484148e2b 0x149c38cc3190abd 0x1c6e10d80b10e0e) (w 0x157e18c80cd0abd 0xb6c19b80f50e25 0x1c4438685068e27 0x105438983ed0a0f))) (q (q (w 0x16c03c471384d6 0x15fc0ed81dd003e 0x85406d853b04aa 0x3d407c81bf032a) (w 0x1c7428383368e3b 0x1994211821d0b02 0x149c18c8323093e 0x9ac13680b10e26)) (q (w 0xb6c1ef82e70b3a 0x48c3884507882a 0x9c40af871388fe 0x141c38b871b066e) (w 0xb6c1ef82e70b3a 0x7e43104507882a 0x1442c685070e2f 0xf9411185ec8a0f)))) (q (q (q (w 0x109415c82bd06ca 0x19941df83bd083e 0xc8c251849f087a 0x149c23f8319035e) (w 0x13fc0c780d90316 0x15742c2858f0e2a 0x108a0d7c0b102ea 0x13742348315044a)) (q (w 0x102418e81e907fe 0x128421e86650c3a 0x1b3c12884a3093e 0x13fc289853b057e) (w 0x163c04e80d901ae 0xe6c12d855d0b0a 0x7a605883e10dfe 0xf3c16281cf01c5))) (q (q (w 0x12b42318199079a 0x66626e843907f2 0x1024110821d06ca 0x187421184050c52) (w 0x127c25086a10cca 0x149c18c8323093a 0x163c1f086ff03d2 0xe54058855d0b0a)) (q (w 0x48c0ca41e98736 0xb1606c870d0e22 0x13fc0f680db0a25 0xf9415e82bf09ba) (w 0x18a420583c107ce 0x187430f859306be 0xc8c25184a1087a 0x166416285270632))))) (q (q (q (q (w 0x6bc1ca859503d2 0x9ac13681750162 0x165c2ae85850b1e 0x63c38542c585ce) (w 0x149c2af831d89fe 0x86c2cc870707c2 0x1c24389446382be 0xb9c2cd846302be)) (q (w 0x2dc29d44638b1a 0xcac1a745ed8646 0x1b9c38883d70202 0x187c2c9835f0dff) (w 0x199421283950b2a 0xc8c24e849f095e 0xf7c1f083190b32 0x2c4383871b0a4e))) (q (q (w 0xb1410d846304e2 0x166c173858d0b2e 0x11fc0c584fe858b 0x15fc28981ef0c6e) (w 0x14ec095825509da 0x9340fa857e88c7 0x8ac11e858108fe 0x10ec21144ed8382)) (q (w 0xa9c070443b87c2 0x192c23142a7870a 0x16641f0840909be 0x9bc2cb81e305ce) (w 0x1b9c24281048b03 0x13741df82b90b12 0xd8c1ef83e707ca 0x102c204835f06ca)))) (q (q (q (w 0x128432b843d0c3a 0x16142c7849d0946 0x160423181058aba 0x5d42cb81e305ce) (w 0x1a7c2cc42b984de 0x118e25081050c3a 0xae429383190bda 0x78c173826f02ea)) (q (w 0xedc20542b98b2e 0x199430e8105084a 0x10ec24f84a10b32 0x149c18c85ed0877) (w 0x13b60f1821b09da 0x11f411283170849 0xffc21c84dd08d2 0xd8c1f383e502a6))) (q (q (w 0x102c204847f06ca 0x199430e81ef03ea 0x95424f84a10afe 0x13fc29d86cf04a2) (w 0x16142c7809d01b2 0x2c40f1825b0aba 0x5f402780dc87ff 0x10940ab83fb08c2)) (q (w 0xf942cc84dd020a 0xd941b183e107ce 0x199430e840b0812 0xc642f6849f0942) (w 0xae404383ff0a4e 0x166c16281e309da 0x16142c780510a0e 0x96c2ce85970aba)))))) (q (q (q (q (q (w 0x1372028c2e70b1a 0x662043c3e707ca 0x88410e836506c6 0x102420286290446) (w 0xf8421184f5083e 0x127c332849d0d42 0x13f2082c4a10c3a 0x17fc26e84350362)) (q (w 0xc5418b8363072a 0x102420286290842 0x127435083e10846 0x128430e849f0cca) (w 0xf840f4841e8333 0xd940f6840a8363 0x154153859483d3 0xde0be80370562))) (q (q (w 0x95405e84890afd 0xf84388859880ab 0x4b4091841b0b36 0x57c340822708fe) (w 0x5f61ef826d04e2 0xa9e15e83630781 0x127c332817d0845 0xc720bec26d0436)) (q (w 0x57c0be8321057e 0x166a0bec26d04e2 0x108c20183df082e 0x127c21e86650782) (w 0x13fc15f83250946 0x11fc293818f016e 0x14ec34082270456 0x86c138815f02ea)))) (q (q (q (w 0x165c13686fd02fa 0x162c197859882fb 0x62c23f83ed0b12 0xe5415f859509fe) (w 0x4b41de83c10726 0x161420c841706ba 0xc8c251843d0aba 0x1352158c1750162)) (q (w 0x8540ee801f0296 0x1b9c38885950426 0x6c40d78599072a 0x9542bf82b10b36) (w 0x127c332853b0d02 0x165c13580b10646 0x16742c6805102fa 0x43437f8592835f))) (q (q (w 0x46c043871106c6 0x1a0412a870f0afe 0x15742c2858f0a76 0x166c0d8859907be) (w 0x1c6c21283df082e 0x19940d7821b04ca 0xc8c24e849f095e 0x1440be80b10b2e)) (q (w 0x16220d7c59d0b1a 0x13fc06d851305d6 0x10f41e081b1857e 0x6c419242b18946) (w 0x10641ae82b10363 0x108a158c1750162 0xd9420184dd0442 0x10f433283c1077e))))) (q (q (q (q (w 0xafc19284a3093e 0x1b6c06d852709fe 0xbbc17982f70a26 0x9ac0ba82b10b36) (w 0x2c42ae85850b1e 0xae627484228563 0xae4278864b0361 0x6c6158821b0162)) (q (w 0x199421180870849 0x1c3c192811b093e 0x36c27f8681057e 0x166c17982f70a26) (w 0xac410d82650362 0x15742c2858f035e 0x1440be80b10b2e 0x167437e859d0b1a))) (q (q (w 0x21c38a40518b1a 0x7a4153840909fe 0x144c21e861d0316 0x7dc25184a108fe) (w 0x1542bf832303de 0x15742c2858f04aa 0x14ec095817503c6 0x5f613787170b36)) (q (w 0x6be22f8229097d 0x10ec19180550a75 0x5f410d81af0b36 0x1562cb86fd03c6) (w 0x15602a87170d39 0x11842248139006d 0xfe42c984ad08fa 0xee41f2843907f6)))) (q (q (q (w 0x4841db835f06c6 0x88420584090b32 0x18740ab821d020a 0x12842318527096e) (w 0x10ec1ff849d0946 0x15742c2858f0646 0x78c12d859d0b2e 0x7dc31040378162)) (q (w 0x1c5c01b859a8273 0x16742c6805100aa 0x14ec22e859a806f 0xc6429383ff02fb) (w 0x14402a8597006e 0x5f201bc59d0b1a 0x4e4289803705ee 0x39a01bc58d00a2))) (q (q (w 0x85a028c01f00be 0xbdc2dc4055828a 0x6be32586ce82fb 0x6c61b1836509b9) (w 0x16bc008800d0cb5 0xae618685a88563 0xac215ec30f0ca5 0xadc1c842b1800e)) (q (w 0xbbe0de842e858b 0xc02165c2d30595 0xac2169c2ff0512 0x81413842b18b5e) (w 0x62c23242f3831e 0xc060d5821485ff 0x131a18ac23904d9 0xf5a18bc0ad066a))))))) (q (q (q (q (q (q (w 0x5ca18ec1a307da 0x89c15843218212 0x184109432f8452 0x740b94061842e) (w 0xd960ba81770afe 0x1aea1dbc0cd0a49 0x1b221dcc2bf0cea 0xefa1fcc6c30da2)) (q (w 0x6c07543ff8726 0xf2221ac05d0837 0x174075443b8302 0x117608881de8893) (w 0xd541ad8129022d 0x1af42528328822f 0x10b4159831e8653 0x11ec1de4355885e))) (q (q (w 0x106420b835d07be 0x118634c861688bf 0x12c2231c18d0dc1 0x1aa421044658972) (w 0x95c129853c88d3 0x1504060850488f7 0x5041c844898bb6 0xdee12b837a894b)) (q (w 0x1854006800708a1 0x60c0bf8006895b 0x60c0bf846a8963 0x12fe12a85aa8973) (w 0x172400680070acd 0x1356327853c898f 0x1c07480e702e5 0x32274c0ff001a)))) (q (q (q (w 0x153c00344ed8a9e 0x13f4276833c89fb 0x13f6158825509db 0x95427e854f0021) (w 0xba432944fd8562 0xc4030833c89ff 0x141e10b8173003a 0xc426445818276)) (q (w 0x169409d84c982e6 0x85c09d806104aa 0x13f4114813b0b02 0x163e102820103ee) (w 0x163c0fb847b0271 0x954128859e8273 0x17b600884c68b1f 0x4e42ffc58f09a9))) (q (q (w 0x4419e413983ee 0x9542a784b1001a 0x8040fb817f0562 0x188209cc139040a) (w 0x10c42dd420588f6 0x812258c30b0626 0x132209cc1f70272 0x44274462180c2)) (q (w 0x1886310821689d3 0x15142a784e90276 0x168412582468c9f 0x153c00884ec848f) (w 0xc4c23a86ba89db 0xb7a23ac21f0196 0x10c416ec42d05ba 0x19d602580f08b43))))) (q (q (q (q (w 0x13b429f815f0a8a 0xaec1ca84788d3f 0xef414c84cd07ca 0xd441a784070782) (w 0x11cc257861d087a 0x32c12f846f08e2 0x193c10d82330a4a 0x4042a68543083a)) (q (w 0x5cc088855106be 0x5ec2ac84ed0276 0x97e11a80f08197 0x32c14cc04709f5) (w 0x58c32740cb8ab6 0x97c06585550792 0x78c34f8173021e 0x14fc276813b0a8a))) (q (q (w 0xaee35784068197 0x69c2ab868d099a 0x101a1a8c559032e 0xf5c2ab446988d2) (w 0x86c23483df099a 0x156c1ca83510426 0xd462ac835f0aa6 0x1a0c32c80cb0a81)) (q (w 0x91c0fd81ff03e2 0x442b440cb8272 0x4ec0a2800708df 0x12c12f44718bba) (w 0x17542ee806108d6 0x7c40fd84710426 0x91c32c85bd0d06 0x97e09c80cb0496)))) (q (q (q (w 0x1774003800d08dd 0x11ce0c084c888df 0x19642de823504bd 0x7ec065824b08de) (w 0x97e09c824703e2 0x19642de85d50ce9 0x7c40fd846f0d06 0x32c1258139048e)) (q (w 0x5cc0e8821088f3 0xe541af84688d3f 0x11a421d85e288d3 0x92c2ef85e707c2) (w 0xf5c16b83a28d53 0x9dc35485e50747 0x92c2f481e30702 0x17a433885e08bd3))) (q (q (w 0x5cc125811103a2 0x11e410d815f02c6 0x16f4238846f04be 0x7fc0fd80cb0496) (w 0x1964341824703e2 0x188c20440cb8272 0x97e0e082128273 0x11c6095812502e5)) (q (w 0x8d41d282dd0c61 0xe96257834e85bb 0xb7a23cc2c709fd 0xea421d44ff8d6e) (w 0x97e0dd825e8bc3 0x14d227fc4ff0675 0xf0229ac30d061e 0x5dc38a45e98da6)))))) (q (q (q (q (q (w 0x149c06485128c63 0x189615f86248d53 0x93415846af81a2 0x9342e444c7898e) (w 0x181a35bc0110562 0x14be29a852f0632 0x9b2246c48d0e05 0xacc1d74535844e)) (q (w 0x10bc21681470c0f 0x9c2361c1c504be 0x32c2b1c26d0ac6 0x9c412346c98a2a) (w 0x14d427646d18196 0x32c368818302fe 0x14d612382050a1e 0x91c29a82550d91))) (q (q (w 0x14d610281670416 0x196e32d82550679 0x29c05482b50079 0x29e1ef8484807b) (w 0x180a054c3930ce1 0x12fc2a542b58a5e 0x16d412a8554890b 0x3242668138897f)) (q (w 0x1564292855705ee 0x180e13782468a5f 0x95416084eb0b51 0x16dc1ef863b07b2) (w 0x124c33286e90846 0xbdc191849d093e 0x86c0058013000a 0x16ec18c85350166)))) (q (q (q (w 0x8ac12a8529045a 0x9c2364c2470c06 0x18ec1d146d1840e 0x1b4e0058013000a) (w 0x9542dc86c90b55 0x8a411384fd0da2 0x1542364c2470c06 0xf2c25f846906ae)) (q (w 0x11c40a385530672 0x7942ad8557099a 0x4bc092853d0ab2 0xd6416a86d283cb) (w 0x4bc0928471028e 0x13f436886c903ca 0x91c114822d044e 0x81429a86030436))) (q (q (w 0x79612382710026 0xb56180806307b1 0xf600580970079 0x107c054c0a90aa5) (w 0x19942a4831309ea 0x1aac2a5430189b2 0x133401e85250602 0x70c2ac82d50aae)) (q (w 0x5fc0c38203038a 0x9b42ad81a1044e 0x89c0c484bf0a6a 0x14f40bf818309fa) (w 0xc06102824703ca 0x11a62168607085d 0x9b40a38603838a 0x169a303c22700c2))))) (q (q (q (q (w 0xeb42d484b10916 0x18410a8147011e 0xf42db852904aa 0x7140e185b905aa) (w 0x68411385350406 0x13f4303830104aa 0x61c0bf81890306 0x158c102824703ca)) (q (w 0x13f4303830104aa 0x7940bf81890306 0x91c10281670416 0x59c1058562807b) (w 0x68612a8247040a 0x684102816d04bd 0x686123822704de 0xe4c0d883c70b69))) (q (q (w 0x199430e84250816 0xf941f3849f0942 0xbdc18c81390646 0x16ac2d685610b46) (w 0x1b4409780b30b72 0x86c115832f0a52 0x91c29a81e304de 0x59c105856304aa)) (q (w 0x2ce12a8247040a 0x2cc2dd822d04dd 0x13f2059c255048e 0x684059817f0306) (w 0x9b2059c247040a 0x1c520d0c2270d86 0x152c0d8c2f701a2 0x5d429a8553072a)))) (q (q (q (w 0x156c25f818709f6 0x80c2ac81890342 0x60c27e822704da 0x2cc123820502fe) (w 0x68431982128343 0x59c105826d0376 0x60c27e82270166 0x686123820502fe)) (q (w 0x15140a2804301d1 0x10c01f80e68387 0x10e2a281c302e6 0x15442a986330641) (w 0xbdc18c86250772 0x82c2a580c502ce 0x15642ad81e30436 0x31402184fa818b))) (q (q (w 0x1b4409783cb097e 0x8b411384ed0a4a 0x9bc13882290456 0x91c01e80b30342) (w 0xefa01ec2050a6a 0x76a021c6bd0152 0x6860ef80c5886a 0x6060c2818109d9)) (q (w 0x70e0b181610b01 0x105420b829f00e1 0xa24038841883cb 0x1c60f2833705b6) (w 0x47c0da82af0539 0x108420f83bb02ae 0xd3c2a841b5877a 0x151c1748626853b))))))))) (q (q (q (q (q (q (q (q (w 0x12f401a8214855f 0x5ca180c1bf0392 0xcf219bc15d02c2 0xef2020c041008a) (w 0x8b4135404586be 0xfdc118842c875b 0x80c0f982468773 0x27418f82d9082e)) (q (w 0xf2c1b8831b0a4a 0xacc1fb854f0a8a 0x91a159c3b90c72 0xfdc20a862f0406) (w 0xee415983c306e3 0x10d61b986f48567 0x10d420a84270789 0x81c1d643c586e6))) (q (q (w 0xdcc37a8414886b 0x1a0c0c283ca8917 0xeb2258c25b06e6 0x103c25885410322) (w 0x1bd420c440f8916 0xacc2768373081e 0xdcc33484d48567 0x80c32c440f8566)) (q (w 0x103c27683f7082e 0x19ca207c2b30a7e 0x122e34086590476 0x14fc1b9841109da) (w 0x13b2207c40f0566 0xdc62078371078a 0xacc1e581810d01 0x70420a42b3881e)))) (q (q (q (w 0xdc415983f7085e 0x7bc24542b3881e 0x9142a0837189aa 0xdc429f43c58a7e) (w 0xd4356814e86e3 0x10b41ce8213042a 0x6ec3398204829f 0x8c40a7848b8336)) (q (w 0xf6c2ab414f878a 0x194c23c82c10963 0x12dc1c2832b0a92 0xbb40698323093a) (w 0x152c04785530616 0x66c1098215026a 0xe740a78541048e 0x8c4217842d0726))) (q (q (w 0xacc2ac8547078a 0x4dc1c2414f8a1e 0xace1868548826f 0xda414943c58646) (w 0xa1c18b4369873e 0xc5e1f8836906fe 0x67c1eb82d707da 0x50c056811709da)) (q (w 0x153c2a280030292 0x187c19a835b0252 0x194089833c822f 0xc741ea83d7029a) (w 0x44c0a6414387da 0xf5c03281a3067a 0xfcc18b406587aa 0x574276814300ca))))) (q (q (q (q (w 0xd6c094854f0a8a 0x2b408b861f066a 0x1562032c3350722 0x2b617382e90832) (w 0x44e18c86470845 0x85a08bc1f90dc1 0x1a742c641438452 0x22606580888293)) (q (w 0x10620a6c20b0bfd 0xbb428f431783f2 0xbac305431d85d2 0x147218ec31d0a46) (w 0x9c21b4c5fd05ee 0x18021cfc18303ea 0x108218ec31d06d2 0x126c1a743698c92))) (q (q (w 0xfce13b83dc87db 0x126e0bf823f04d5 0x61c27d82bf0bd1 0x19cc135855502ea) (w 0x148e01981728a3b 0x152c29ac2eb0a8d 0x8fc33945458a1e 0x1740d6440f881e)) (q (w 0x13b20d6c1df03b6 0xf222b1c1ad020e 0x9442a2458182c6 0xba418b85588a8b) (w 0x1dc01385470542 0x13b40e38089011a 0x9c40c1817f030e 0xb9c2a580cb04da)))) (q (q (q (w 0x2261748546804f 0x103c0e485810485 0x156a046c1890ce6 0x724276849b0226) (w 0x156a089c3df0436 0x5fc18c84ed07ee 0x44e089826b0a3a 0x158c13583e90485)) (q (w 0x44c07a80f30306 0x8dc0468555057e 0xba4056855906ba 0x35c27d85250a8e) (w 0x152c01380b101b6 0x13542a280cb05ce 0x1a0412282510a82 0xafc2f840278416))) (q (q (w 0x36c06b84fb0a4a 0x2b42a3408d8162 0x8f411c84ed025a 0x44e0fb826d04e2) (w 0x71e11e823909d9 0x9160c8818d09d9 0xa86103820309d9 0x1a7a207c3730795)) (q (w 0x7d40f784e90276 0x106418e44d584d6 0x424274454585ce 0x104a084c34304ee) (w 0xd24148834505fa 0x514224428b8516 0x152a209c215042e 0x2fe05f84fb01aa)))))) (q (q (q (q (q (w 0x14206ac27b0671 0x2cc2c7405184f2 0x2fe05f84888167 0x131a19cc01108d5) (w 0xd0c199446b8d6e 0xb7607c82dc8667 0x792093c68f024d 0xd0426e41e58d32)) (q (w 0x21e1a080868913 0xb5219cc0ff0671 0x6f424541ab8356 0xd060c486ea85ab) (w 0xeba23ac17b08e9 0xb41f543af82ba 0x15c03781b301c6 0xf4c1e68307060a))) (q (q (w 0x15e19682c70e06 0x1be1168227074d 0xf5a071c5c90bd9 0xd320d9c2d7074e) (w 0xb1c15e42d786be 0x58c274847e869b 0xfae1e583c9068a 0x9c4137851b03ea)) (q (w 0xc8a245c14d049e 0x8742fc44c78c96 0x158e0ae815089bb 0x158a26ec02709b9) (w 0x1a322b1c1730a46 0x135c257834f07ae 0x1564144840b074e 0x7e40f781d106fa)))) (q (q (q (w 0x9dc0e3826b03c6 0x40408881070aa2 0x1a040a680270ac6 0x1374292835d0416) (w 0xa2612883930ab6 0x13a41d3c1ef04d5 0x163e2a781c70b03 0x168e19e80130341)) (q (w 0x16d6083804b0092 0xa241d0858f03ea 0x2c40a684dd0a4a 0xf241c983cb0916) (w 0x9442ad820b0d02 0x7d40f784e88513 0xec614383b08917 0xa2612882890a95))) (q (q (w 0xdc42b1810709d1 0xf2414483a9073a 0x94410586810a9e 0x772144c659029a) (w 0x122c274826b037a 0x7d40f7847e86e3 0xd141a383c68b1f 0x58e0b1843a8b93)) (q (w 0x168c2f4c01b03bd 0xdf22f6c5230b47 0x1c642a543b18762 0xf7c08381c70a4a) (w 0x1a042f6811103ca 0x9ac10d82890416 0x5340fc82710162 0x156c12880270cb2))))) (q (q (q (q (w 0x17b408881e507d2 0x82c340865903f2 0xfa60a6828904a2 0x7922f8c6650d75) (w 0x82c34045fd8222 0x1c411f84ec8c03 0x17f408881070392 0x17dc23086010bda)) (q (w 0x9441f4865903f2 0xfa60a684010512 0x13222f6c5fd03bd 0x12c0744607806a) (w 0x4f406a81a90c17 0x7841ad83430916 0x534342865903be 0x152a30fc52302e6))) (q (q (w 0x9bc18580b10272 0xe141ca855b0862 0xf7c20484d7096e 0x155432c802707b2) (w 0xfa412885590512 0x57419580d50aa6 0x13b41ad813d02b6 0x17c0f181f503de)) (q (w 0x6c22480e903b6 0x5cc29181350c3e 0x19640a682510d0a 0x4f424581a08893) (w 0x5cc13d834304ee 0x12c19e461f8a46 0x17c1ee462584a2 0x148c31281a903c2)))) (q (q (q (w 0x53432c84490c3e 0xb8c161827e8c3f 0xa6c06f854708b6 0x93c0358081023a) (w 0x15342a1824d004e 0xf3a040c01904a2 0x2040f081970d66 0xe542ad826f0162)) (q (w 0xd3c1c383850556 0x195c25784b70d42 0x102c27084d70856 0x1a342a9835f0c56) (w 0x156428785510aae 0x53401382510aaa 0x78c32c83e90512 0x4f40ad815d0196))) (q (q (w 0x187c0b981350892 0x9440fa81ef09da 0x9442d18659029a 0xa62040c523029a) (w 0xa242aa80270c6e 0x137c325854b04a2 0xd7c20580cb0a1e 0x4442a882890aaa)) (q (w 0x1564013814d0102 0x1964138825107d2 0x39208ec6590bf6 0x18743148199036e) (w 0x8ec27640e58942 0xa620ccc49b04d6 0x6de26f864b0d9e 0x2c401382510816))))))) (q (q (q (q (q (q (w 0x9440db424d86be 0x3941d241b7804e 0xc8c1ca839b093a 0x9c10e831909ba) (w 0x18b41e040e586be 0x128c287843d01b6 0x39419181e9023e 0x2c401381b70632)) (q (w 0x9442a685370a86 0x21a072c24d06be 0x10f434383bb052a 0x64c24e84a3095e) (w 0x143c15f863703da 0x149406c80d709f6 0x78c0cc855b01ca 0x1964013854b049a))) (q (q (w 0x47405881070202 0x15641af85370a86 0x204088855107d2 0x9441448555029a) (w 0x37a013c2510a8e 0x9c340408188b6 0x163c13640278416 0x396025833081bf)) (q (w 0x39408ec19d03b5 0x5fc27681ef02de 0x94401386010306 0x1152013c659029a) (w 0x185c003800d0022 0x5361c9838e823f 0x7bc13181f50c9d 0x666013853f0312)))) (q (q (q (w 0x41c0b9820d03b1 0x19cc370822709d2 0x14fc0c485c90332 0xf6c346419d804e) (w 0x22c25b8059070a 0x109403782e709ce 0x11641c9828d0bf2 0x83409a821b0792)) (q (w 0x154c098837506e6 0x15440b9814704ee 0x1b8427483cb06d6 0x156c18c85c9044e) (w 0x8ac2928189075a 0x374013853f0ce6 0x121411580b1008e 0x674013853f0ce6))) (q (q (w 0x1be1c985f880b3 0x13a4349805901c9 0x172433986e1044e 0x166013853f0312) (w 0x14ba045c1470a0d 0x1a9c0d58097056a 0xf2c097864f038a 0x78c030813b0542)) (q (w 0x9c29f80cb0a1e 0x51431041318312 0x624098833d001e 0x121413180270a7e) (w 0x4ec23982168263 0xf12002c009000a 0xbdc20584df0c96 0xa841e5855906ba))))) (q (q (q (q (w 0x2c42ad8131000a 0x98c065850f03c6 0x12140c480270a7e 0x4c6311840a800b) (w 0x53c217835d0616 0x143c17b81e3038a 0x1564351864f0196 0x98c05881890542)) (q (w 0x9c29f8005090a 0x53c1d483c8829f 0x164002c189000a 0x13942454059833a) (w 0x6242e4803d04e2 0x67602d809a829f 0x14fc0a781990009 0x12432d4005804e))) (q (q (w 0x14fc0a780590036 0x13342584199804e 0x9dc174871907be 0xf2c207836b0ab2) (w 0x8640a384850a8e 0x66402d805d00be 0x86c0a780590162 0x89c27683ad0ab6)) (q (w 0x8ac29281890dc2 0x9c29f80050ce6 0x5cc10681da80b3 0x13b402c814f820e) (w 0x1433986e1044e 0x160c480270a7e 0x89c00881070341 0x172426a82630452)))) (q (q (q (w 0x16600580130312 0x8f40ed810701c5 0x9c13181998472 0x7542b183c88357) (w 0x1740c481ab0ce6 0x75409e81728357 0x4f60c485c90916 0x6ac09e81990ce5)) (q (w 0x9c02d805d00b2 0xe742fc85d28333 0x174a0d5c0270726 0x86c1f585f90476) (w 0x9c08381d50ce6 0x6241e4839302ce 0x6ac10d8672836f 0xf240db8563027a))) (q (q (w 0x171417581990a56 0x145c2e080b10312 0x9c03a805b00b2 0xdcc33085f880b3) (w 0xeb410d832f0b76 0x16ac0c480cb0ce6 0xdcc0be85f8827b 0xeb410d832f0b76)) (q (w 0x8520bec1890ce6 0x4f428a817d04c6 0x16ac1e583c90726 0x62400282550a52) (w 0x17fc058805d00b6 0x1642ff80ab00b2 0x122a02cc05d00b6 0x9c413780b302c6)))))) (q (q (q (q (q (w 0x159a055c1890b92 0x7540b985230276 0x6c2e480270916 0x58c33940b38312) (w 0x1405580590166 0x66600d8078827b 0x17441e482e900dd 0x66404285c1082e)) (q (w 0x8ec29585d30b8a 0x41c07181c90472 0x2c401385670a46 0x19cc10d81890036) (w 0x1405580590166 0x53c274406f827a 0x19cc09e806f044e 0x1640c485c90166))) (q (q (w 0x16403d80050156 0x16600280ab0036 0x35c29483190985 0x19cc10d83ad0b76) (w 0x2ac2ff85ab0196 0x1be0c4800504aa 0xc8c1e583730cc1 0xc6403784f10c96)) (q (w 0xeb42dd80d70a52 0x16ac0658673065e 0x95405580b10bfe 0x372037c189000a) (w 0x1bc055807b808e 0x25c10a40b3800a 0xcbc00882d50166 0x1412a81890b92)))) (q (q (q (w 0x17fc0a2865b0276 0x1a8c33940b38096 0x4f62ff81890456 0x4bc1c9817d0909) (w 0x4f429483cb0792 0x2ac05881890166 0x1412a806f0a2a 0x1a242ff40b38bfe)) (q (w 0x4f4030865a827b 0x1ec02585ff0456 0x1bc00280ab0166 0x59c11383ea80df) (w 0x3c209ec1890167 0x19cc1be848b0502 0x6242e4813d0bee 0xf2c088810f020e))) (q (q (w 0x3c60c4806f02e6 0x4f6114822709d1 0x83409e810703b1 0x3c409d848b0ce6) (w 0x1bc02c81890b92 0x6242e4837081e3 0x58c037810700b2 0x32c03d414f8ce6)) (q (w 0xf841eb85ce82c7 0x170a0bec5d307be 0xbdc0be8139061a 0x174c1d082770b8a) (w 0x145c2f0843b0ba2 0x32c24581f903a2 0x9c088814f03c6 0x2ac05881890b92))))) (q (q (q (q (w 0x16078806f000a 0x1724245815d0875 0x6240b981df0312 0x16002806f00b2) (w 0x195202cc18d022d 0x17dc18b841505b6 0xce40c8843506e6 0x7e434c82d5034e)) (q (w 0x14340820500b2 0x91412b847e8157 0xf2c0c8805901e3 0x7740ed801f07de) (w 0x1a0410281f90156 0x16c10a4059800a 0x9b40428079029f 0xfbc18b8059044e))) (q (q (w 0x2ac0ee81db003e 0x14102868103f2 0x2ae12b833c80b3 0x3e434b846d0429) (w 0x2ac345417d844e 0x76c00f80788157 0x8140f781dd029e 0x1434082d5044e)) (q (w 0x162404884788333 0x166c2c585270b1a 0x72a0d5c2570b32 0x2ac0cc80830602) (w 0x7740ed814f003e 0x1a04113826d05aa 0x20e002820503de 0x4e40f186ed04d5)))) (q (q (q (w 0x167436a82f707c2 0x144c2cd858b0b1a 0x4e20ccc33b0b32 0x133417b830d03c6) (w 0x15642a4854b04d6 0x9142ab855b0a1e 0x14340819904ae 0x16820ccc08300b2)) (q (w 0x20c02c8199073a 0x72e1ce8486836f 0x1c0f6c1910d69 0x2ac0e581b30686) (w 0x8540a080a5012e 0x15dc0db81a70426 0x164102822b01ae 0x2c400286810106))) (q (q (w 0x440fa81dc836f 0x5040a5809b00b6 0x76c34986dc8397 0x72c109826504c6) (w 0x69c0d98343066a 0x1a040418059040a 0x3c20e5c1b7000a 0x20c002818d0322)) (q (w 0x3400880aa81e3 0x1c440d5420b800e 0x9cc287421d84ae 0x155c266871905ee) (w 0x1564292854b0b06 0x2ac085821d0ab6 0x87615a82050d02 0x155c26680890e31)))))))) (q (q (q (q (q (q (w 0x156c2ac85250a96 0x91617b87188113 0x6ae15a81ab0111 0x8140d581cb0d99) (w 0x86c0db80b100b2 0x14078868104d6 0x4a41c483c6849b 0x6cc0e585830dee)) (q (w 0x82c126821d034a 0x86c04185c90dc2 0x2c40db80f104d6 0x14340820500b2) (w 0x14135821b0356 0x6dc05880f100b2 0x82c0e5857a836f 0x32c13181f50332))) (q (q (w 0x1a040418205036e 0x2c407885c9000a 0x6dc1ce83c8836f 0x7d410541b781e2) (w 0x17240db827109ca 0x20c00282050d02 0x95c27641b781e2 0x7d4105c58f0397)) (q (w 0x814340827109ca 0x8760788083000a 0x20c002820b0409 0x137c18684c68417) (w 0xd741d4840b0b3a 0x163417b83cb0792 0x162c2cd81e30162 0x1406582570a26)))) (q (q (q (w 0x82c10e80f100b2 0x93e0d383a2849b 0x854160808f0ca5 0x1b7c0cc81a707b2) (w 0x814340813907be 0x66610e80b1000a 0xc342ad83a90861 0xbdc2a481990616)) (q (w 0x143c02c85590a96 0x32c131820b049a 0x11fa0ccc21d03c6 0x66437081cb8396) (w 0x3c404180050d02 0x6cc08682768333 0x1c1c0d581a70b06 0x7d413583ad0436))) (q (q (w 0x81434081b70332 0x3c40418059000a 0x152a002c21d0162 0x13fc36f405985d2) (w 0xbec09c40838752 0xc2c1ef813881e3 0xbdc18c81388333 0xcb41f684208357)) (q (w 0xf8430c41b3872a 0x12b20dbc6170c2a 0x4422a85eb07c2 0x82e0db8007001a) (w 0x1c006801101d9 0x66c19c40ed8686 0x9360bf86e0843b 0x9aa128c1070279))))) (q (q (q (q (w 0x1a941de427382d6 0x9fe196835f079e 0x8961fe84670449 0xa0629282550a51) (w 0x143c27d85350e29 0x36400284bf0162 0xf4123848501ae 0xbac2d342898bfe)) (q (w 0x140428a8715051b 0x35c242828904aa 0xe6c111828101b2 0x17fc01e80b102ae) (w 0x55e1238005097e 0x892146c28d0c6d 0x1af420f81790372 0x19c20bcc027072a))) (q (q (w 0x18432d836507fe 0x5e42d981470aee 0x127c21e86650572 0x145415f828d0946) (w 0x8142b085ad0a02 0x86c00284bf04b6 0x121406b80d902ae 0x17fc01e82470502)) (q (w 0x22c0ba80428373 0x10f433281790aa6 0x81419284a3093e 0x55c10d80b104b6) (w 0x13ec15f854d0a6e 0x121406c81b904aa 0x12fc2ff803d0502 0x9541598247000a)))) (q (q (q (w 0x16a2021c4850372 0x1212045c54904aa 0x5e602181578632 0x16c20dcc18304d5) (w 0x9aa112c55104aa 0x17fc01e824702c6 0x86c021809d040a 0x23415f869082c7)) (q (w 0x5d40c380dd09f6 0x17fc01e820502c6 0x2741238005097e 0x1b8a0b1c4850086) (w 0x61c280825b857e 0x32c135428d82ea 0x10c04e821b01ba 0x12140b18255051a))) (q (q (w 0xf40588005097e 0x5e42ff8205048e 0x1402021c205008e 0x58e19282bf008e) (w 0x5e62a982550b65 0xa661c983950ce2 0x12fc10285ff0086 0x196a021c247000a)) (q (w 0x8142ff80610096 0x17fc14c82048537 0xa661238005097e 0xa0e13d82830765) (w 0xf413280490535 0xa6e2ff8247040a 0xb3c19f83610905 0xab401582750552)))))) (q (q (q (q (q (w 0x27c1848307069e 0x10cc24984af0142 0xc4c21284f309ce 0xadc37b808f0116) (w 0x196c1958321044a 0x4041c884fd0502 0x8a4113822b0096 0xa6c024862102e6)) (q (w 0x81420e83810506 0x12fc2ff803d0162 0xa640218247000a 0x1bdc03183dc8507) (w 0x12c32d80130c76 0xa0c0b981090092 0x17fc1238229044e 0x9542db4109840a))) (q (q (w 0xa6e0bc868d065a 0xd84154c44b08f9 0x5541a780e1067e 0xac13a82cf070a) (w 0x27c1848307055a 0x124c25784b70142 0x1aec27984e70866 0x9c047808b0626)) (q (w 0x17fc01e80b108f6 0x10c1238005097e 0xaa4070402b8532 0x27c1838155059e) (w 0xbc13a80270142 0xc0c1e98556805f 0xd84152802f0122 0x12bc350834f067e)))) (q (q (q (w 0x13cc27384330926 0x11ec04583130d76 0x12fc2ff803d0162 0xe0c0218247000a) (w 0x1aec27384b7070a 0xac10c819702ae 0x1425f81090536 0xa0c0bc82990086)) (q (w 0x8ac14081730202 0x89c27e8321044a 0x8142ff82470452 0x124025865b00c2) (w 0x16e2015c2050bfe 0x1c5417b82e708be 0x121412a85010a2a 0x12fc05880d70512))) (q (q (w 0x5d414c8043000a 0xf41028267030e 0xa32017c2470bfe 0x2c412a84850632) (w 0xf414c8005097e 0xa0410282470bfe 0xa0204fc02b005e 0x286015802f02ae)) (q (w 0x10f41df82bf0909 0x13ec05086bb09de 0xac0ba8187013e 0x91c00284bf040a) (w 0xa0c0bc82990086 0x13c432581628057 0x12fc01e80b10d76 0x5e40218247000a))))) (q (q (q (q (w 0x8142ff802b028e 0x22e186808a813f 0x121204fc485013e 0x12fc2ff803d011a) (w 0x27c12a8247000a 0x121429a8322811b 0x9542ff803d0162 0xa8413540a1813e)) (q (w 0x121436782f70ab2 0x8ac06c802f09f6 0x1425f803d0162 0x814015813b048e) (w 0xbe04f82550bfe 0xbc14081570141 0x1aec0458484805f 0x12fc017849f0cca))) (q (q (w 0x5e40218247000a 0x8142ff802b028e 0x127c18c85f0805f 0x35c04684850502) (w 0x27c12a802f0a1e 0x10c015814702f2 0x81401e8005097e 0x962015c5ff048e)) (q (w 0xefc090817707fa 0xbe01382bf0776 0x62c276821d02f9 0x9b2021c187031e) (w 0x150401784fb01b6 0x86c10f82210446 0x127c21e86650d76 0x14dc01581cd0946)))) (q (q (q (w 0xbe1ca80cb0a9a 0x13b2021c54f0085 0x9c41148227031e 0x2362a0808b84da) (w 0x120427d869b0081 0x9c29f802b005e 0xc410c402f8196 0x45a04fc14b0083)) (q (w 0x1a0c33e821d02c2 0x27c0d382b70662 0xba41c783910ab2 0x1dc19e85470296) (w 0xac34d82e70a9e 0x27e013853f0196 0x1c410e83530949 0xba405685590252))) (w 0x69c2a7841d0a8e 0x9c29f802b0336 0xac04f81dd03be 0x9f8196)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(2,1974465),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(16,693282995252667918627511648273),(19,59),(21,1491069),(23,378847435122635420431817097245),(27,1135039060446134318),(30,12550848672),(32,102816283967627),(33,70729281732942006118916126),(34,13577348635934797389872),(40,116009685147786),(42,846779546028163211),(43,2268352339660451890939053325606752926706107784534572679193),(44,66526426882078),(48,103366643761299),(50,133606435250206),(55,132504104648879),(56,5111783787408652626005323712725159),(61,96218073235608),(64,14462490573459618586630),(65,76473708765689468830515373),(67,2535600817311215543840439949131810),(68,76171477310739073701511198),(69,7121285486748013568030),(70,6899911033869470007326),(74,1121529911972389045),(79,72544219835711862946340894),(83,133602609111123),(84,842269344901447710),(85,95667310641286),(89,72844901926277005385785512),(95,12886081569),(98,7158165463547197448330),(101,1515673),(106,16242262243),(111,58337607596431973335433262),(113,837768498281513018),(114,11745247262),(115,873790146729820294),(116,873792345753075846),(117,873796743799586950),(118,124806650757288),(119,14905419600110310195234),(120,4929145522305519294551222976446496),(127,107214464712872),(130,480499473734255572127530993747382554083357),(137,477900169424069408243508256798),(139,9187347846252058771629),(140,101167352135815),(142,828762948898177171),(143,1116991675178483832),(147,9298276039463033012434),(152,36573843403009611417452576),(155,13355929156955920621615),(156,36574286124867380446691360),(158,68915893012529460567990440),(161,869297544030929050),(164,136351119515694),(166,15771975789),(167,846779546229465235),(168,1053944578930204810),(192,1085466478122491934),(201,36574286156395326617550880),(204,74054860457265503704383520),(206,85772310077578),(208,873799495061913738),(213,309521584107469916310260129817),(214,8929061902373466046630),(215,15827815375332907941905),(216,36574175493945280184918033),(217,2535588437306359771240771785031718),(218,34714767393885933500583382057903757640672481845282),(219,1135043461781430389),(220,869298094524981417),(225,1067455927769473054),(227,869298643206905886),(229,98967724851368),(242,9187577558973266985127),(244,13872496541112807530521),(246,1085473625686335657),(258,1491118),(261,76171477310752275358351477),(270,8412557571359201657000),(274,15436529766),(283,1121530462130938039),(290,309521584107469918509283385369),(291,1573046),(294,869297544769167533),(295,76171477315281164759933111),(296,564558995558641344821335548071),(301,34156139337732940059901969),(303,102816753819818),(313,7121289990348647784615),(315,15705358563),(318,1135041812513890484),(319,2454458798891753094050231674617904),(320,12215091228),(325,16711983256),(331,69823878667341090608521391),(334,13208904641871515795486),(336,1121502422503882782),(339,13577348635934058946608),(343,36574286124860781229244446),(344,819754099772031030),(345,68725987057694),(346,16912711773),(347,16242229475),(349,36574286205938771480215602),(350,29319808829438021958082586),(354,133056679428266),(357,14564352151),(361,16644776088),(363,13208413754460270772294),(366,9335169527061300076717),(367,1117027414004367540),(375,1139544860908757171),(377,869287647553724561),(383,869289846577012881),(384,134702725243019),(394,869295895300276381),(395,1121523865061171383),(397,9335079443521531822237),(398,16644243545),(400,1040428282691272873),(404,2535581007247682056356713288040480),(408,96217066422302),(409,1090000867430719627),(411,130303873360038),(412,1026919683100868776),(414,80273610948638),(416,76473745654669069155442734),(422,284755528844466903997535723546),(424,343045836670818756239423834386959838937118),(426,1139544860371943580),(436,1670904189016703036),(444,1117024664621465768),(445,98417968562207),(447,1117024664621220008),(463,869295345141883040),(467,869298094457921712),(470,1139516821147680944),(471,1080994218401956011),(472,623996741945458426917663637672),(475,702614870398582801),(476,1139547610761617589),(488,1666466560019677234),(501,8892181922825435938862),(505,1094503367748239538),(508,5111783787408652626005325860470984),(509,14499591230488700059682),(518,76171514204269013099806900),(521,58639839069350577686372486),(525,873796744135196810),(533,3547417),(537,3547421),(538,9335174003719671251113),(539,1080994218402029740),(540,15089887040847405711394),(542,3481969),(543,3547423),(544,1860050425496748082),(545,3350797),(546,3318037),(550,828762948495417479),(551,1035908187906162790),(552,1089951383434608754),(553,1080944184179867760),(555,1053922586415644778),(558,1040432681274695830),(560,15369437304),(561,1085473625619234989),(562,2974055),(564,9335151511563211866284),(565,837769598330044584),(567,864790096045736000),(568,101716571013289),(570,309519165923762277076787503121),(571,128654538801323),(572,299616249703458678613349761050),(574,15052993570294320398402),(575,810743601982406702),(576,12987016787981905403921),(578,1491040),(579,1139540462862344379),(580,2535581007851665260734022372622370),(582,284755528881373903497283764246),(584,3514711),(585,3383643),(586,3416411),(588,32342381650910976496189482),(589,1139516820946280621),(595,29319845722928921511723030),(597,1711498158918238300),(598,8929034874177625145458),(599,3383655),(601,3481959),(603,3383659),(604,564559297937638673671957897362),(606,134702725243050),(607,16107618416),(610,3088753),(612,7158129430352400441490),(613,1099011914909311159),(614,1135043453391888414),(615,3449203),(621,9297942706013082640430),(625,72542670448848202592682128),(628,8412526042313250930856),(629,12765709898993713274909),(630,98967590600734),(634,114852565094406983399596124),(638,100067639132328),(648,684627416971264024),(653,106115020226720),(654,3914970574576588225931615683215390),(657,96768768655499),(663,5111781311525474403186864887676953),(666,53332286881817),(668,1715924790516842528),(674,127555698098265),(687,37783211944479808718872593),(691,837749804301860922),(692,864771402066083904),(693,1860035030454779926),(694,98967590600790),(695,80273610948698),(696,80273610948704),(697,1139516821147566234),(698,846779545692643467),(700,940907879848905379600898433116),(701,1058452027854921882),(702,1135006073687965820),(704,564558995521729838427049132200),(705,1094477526137757862),(711,7121276478999942758446),(720,9335169527061367193780),(721,828762947891314718),(730,828762948495548446),(740,16175112368),(756,101167352037511),(758,75264635363083714307678358),(761,136904768422005),(763,1121502422705299632),(764,37782916796574629366071325),(766,75264635363083714307678375),(769,76473413581726355199271084),(771,7158129430351393734795),(773,873794546454118538),(774,15772131501),(781,95668988412038),(782,3449209),(784,7158183480145401471146),(787,36574286124865180886564896),(788,13872496542763753201752),(792,34156139337730740969537553),(794,15839617219),(796,1139547609687875765),(798,842273746773524627),(799,139104596893867),(800,1044962122311065775),(801,16980418780),(802,1121529912375042229),(805,3514721),(806,1085473625417785504),(807,56826413414915840278855710),(808,842273747780214938),(809,29319845736440270149648410),(811,3383639),(814,869298093920985248),(815,1139516820342284448),(817,2892119),(818,3416445),(819,9187573042176412975271),(821,16980418748),(822,869297544769192109),(823,103366643826827),(825,1085473625686343855),(826,873801694353678509),(827,1139547611231699122),(828,63227757748254),(829,127558852468911),(830,1121523315305275561),(831,12483674158),(832,1523886),(833,1573038),(836,103366643761291),(838,1089999759597133854),(842,846779546565255338),(844,16711983288),(845,842274297670213779),(848,3383667),(850,3039601),(851,102816753819802),(852,6420169582762187407393),(855,36574175471427282584936465),(856,3481963),(860,1139544860908855483),(862,13577366650333239574576),(863,76473745654660273062395950),(864,1697914241036337190),(866,13872496542762007986201),(867,9002983991055238496320),(869,1094477526070509718),(875,1094498968359362743),(876,1085497268139204777),(877,869298094524833945),(880,869297544769175725),(882,7121271971550816567440),(884,14020088512500852293692),(887,869297544769020057),(888,1139516820946133145),(889,16980091054),(892,127008761110663),(893,127558852468871),(896,34155991763778151360233489),(897,12618090910408166268950),(898,1139547609419415733),(906,34156139337730741036646417),(908,37783211944479808718897181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1238581,get4 s1238581 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1238581 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c08882b70719 0x43415b40a18d06 0x2b60d3821d0722 0x15ec0b083330715) (w 0x153c05680a10dc2 0x14fc0a5802b034e 0xed404f40a1804e 0x152c287802f0aa6)) (q (w 0x33c04684fa813f 0x14fc38c855f0162 0x22c27d408d804e 0x155a056c0b1019a) (w 0x33616082c707b2 0x2b606780ad0a81 0x5c000844700e5 0xb84182802d0126))) (q (q (w 0x124c32b82bd094e 0x84a000c323093a 0x15e410d809b0296 0x155c1ef87190d36) (w 0x416082c7019a 0x27429b8543039a 0x32c2a380270a7e 0x127c332802b0a1e)) (q (w 0x154c05685490646 0x32c013853f005e 0x45403840018a1e 0x152200bc07703be) (w 0x1ac2a3802d8e06 0x5c19e80a103be 0x127408286570ab2 0x6942ab80ad0646)))) (q (q (q (w 0x27c00081a70336 0x10741da802f0aa6 0x153c013853f0056 0x152c2a685370a86) (w 0x1a0a000c50f0196 0xbe00280178092 0x1ce34d844d0679 0x15540028683005e)) (q (w 0x9c29f802b0002 0xcc2000c50f0196 0x27e00580938006 0x28610e8233042d) (w 0x27c34180d70225 0x1494287854b0056 0x1bbc29f409f8002 0x2a2066c0cb004e))) (q (q (w 0xafc0bd87150652 0x15042a584fb017e 0x1554013853f0d06 0x28605082188153) (w 0x2fe117819b0421 0x6040b981070141 0x51405f854f0152 0x9c29f80990d06)) (q (w 0x334341803f0056 0x4292850f013e 0x14fc039802a807f 0xfc28780cb004e) (w 0xfc3778682807f 0x143c06580010a4a 0x154a000c0270a7e 0x10f435e83bf029a))))) (q (q (q (q (w 0x344192803f8946 0x155429d8177057e 0x87204fc683000a 0x9a4054c18b031e) (w 0x8ac04f84fb01b2 0x14fc01586830a9e 0xa5417240bf804e 0xf8c24e84890cae)) (q (w 0x23419185f90586 0x151c2a882eb094e 0x4cc035808906de 0x46c085802303be) (w 0x9ac10d8229043a 0x150c2a7841d0152 0x155c00285550a6e 0x9c29f802b034e))) (q (q (w 0x42a585250192 0x108c2f985588047 0x9b4066c21b0dd2 0x10f433283c106ba) (w 0x5dc15f84a3093e 0x8c27d80dd0902 0x1f42a580bf0a4a 0x142aa853b0002)) (q (w 0xac0d385570d06 0x592011c0270a7e 0x2a401d86650956 0xbdc20484fb09b2) (w 0x13340e3821d013e 0x7e40fa852f0ab2 0x69c2ab802303c6 0x9c29f802b083a)))) (q (q (q (w 0x1a0c000854b0a9e 0x7d408581da8047 0x84c1138229000e 0x153c013853f0056) (w 0x1a0c19e8023067a 0xee11585748047 0x27e34180270a7e 0x13ec24082bf007d)) (q (w 0x9c29f802b0152 0x5d400285550a9e 0x1a0c013853f0426 0x152c011809f0a4a) (w 0x127c33280cc807f 0x13ec2c184810aae 0x13b40458123025a 0x89c114826104ca))) (q (q (w 0xac04f8525007e 0x15542a580270a7e 0xfe0118683000a 0x7d4000807d0dc9) (w 0x14fc114822709da 0x22e0158683004e 0x1940b4832b0539 0xd8c15381a707ae)) (q (w 0x21c257843d0aae 0x1274251810507be 0xac17b83230e32 0x14ec2a685370a86) (w 0x13b408d80c90436 0xe542a98229044e 0x14fc34180050aaa 0x1e40ef4065804e)))))) (q (q (q (q (q (w 0xe00184150252 0x19c22180390145 0x13cc244847d0866 0x23421182f505e2) (w 0x1942ac800307be 0x14dc2a183990736 0xa400285550a9a 0x89c27681f50236)) (q (w 0xac013853f0452 0x1f434180c90436 0xc29a85f88007 0x8c10d808b009e) (w 0x152c29280c9007e 0x69c10940038002 0xc8c08285570053 0xc2fb855905ee))) (q (q (w 0x14fc01585250192 0x153429b8543004e 0x142aa80010a96 0x9ba001c03f0d06) (w 0xec001403981b2 0x1a0c013853f0046 0x9c030853e8007 0xee02d82188047)) (q (w 0x13b40fa803f83ba 0x69401182270452 0x9c29f802b0006 0xf6403840038d06) (w 0x1c6403283df0ab2 0x4342a382eb0bf2 0x7d40ee81db00be 0x8a429284ed0192)))) (q (q (q (w 0x107410d822b044e 0x69434180050a9e 0x8e013853f0056 0x156429782f701e1) (w 0x10740ee81e303f2 0x16c29280c90056 0x152c10a809700c6 0x14fc01581a50002)) (q (w 0x42a58023004e 0x14e427a40238d06 0x93c2ab404f85ee 0x19941c284f50656) (w 0x107424e849f096e 0x1564013853f0056 0x5641374063872a 0xac0f781f509da))) (q (q (w 0x324292822b0162 0x8ac13680270a7e 0x14fc05880c90a4a 0x11da032c683004e) (w 0x1a0c013853f0cda 0xb9c18b40678006 0x87427d812d0c62 0x13c0ac80430ab2)) (q (w 0x69c106855704d6 0x153c013853f0056 0x142aa8553072a 0x194341853b00ce) (w 0x10e2a580010006 0x10142a8835d0df5 0x7c0ee404f8c52 0x772033c1a70b06))))) (q (q (q (q (w 0x1f600f810b043a 0x151c1758679094d 0x155c03e81df00d6 0x52c0a0833d00ce) (w 0x9c29f802b0086 0xc01180650a9e 0x154a011c54b0002 0xbdc0a0832300c6)) (q (w 0x7e40fa855909da 0x4d4032802303de 0x1a0c00285550006 0x152c013853f0056) (w 0x7cc0ed40018002 0xe2a784ed043a 0x69431e805b0421 0x4ec0b9815f01ca))) (q (q (w 0x140c086828047 0x18e018833c8087 0x101c1e682cd0369 0x133c26084e7080a) (w 0xe1425d84b70c3a 0x14dc2a1868d06be 0x155c2a983950a9a 0x1f600d833c80cb)) (q (w 0x9dc276812f0cf5 0x17c02d83dd0d4e 0x69c365801b067a 0x51409d8147048e) (w 0x17e013853f0d06 0x6c19e805b0d4d 0x153c276821d03c2 0x14fc123813b028a)))) (q (q (q (w 0x1552043c683004e 0x102c1c9835f078e 0x195c35884d7070a 0xbb40168559091e) (w 0x4d431e806b0a8e 0x32c28781e30aa6 0xd6c2a8868d0aae 0x14fc0a3824701aa)) (q (w 0x156402f8683004e 0xa02fc087025e 0xe013853f03fa 0x91c001805f01c9) (w 0x1a0c013853f0276 0x4c2001c68302e2 0x10bc185854b05ee 0x9bc05882bb07be))) (q (q (w 0xd4434685a102c2 0x3541ad855106be 0x1554065850f03c6 0x155c0fc8559000a) (w 0x84c0e881970052 0x14fc0f784ed0452 0xd2c162405f804e 0x143c1768546810f)) (q (w 0xd6c04385508117 0x135c35083cf0656 0xb74266808b0812 0x84c0cb81d100be) (w 0x7e42ac80cb03c6 0x13b411480290aae 0x17e013853f03de 0x152418882a50931))))))) (q (q (q (q (q (q (w 0xf6423e832b0582 0x155c21c81a70996 0x156c26683e507ce 0x153429b85430c7e) (w 0x154c09a81530ab2 0xf7c013853f0282 0x102420581e906c6 0x142aa850f03c6)) (q (w 0x32c0fc85590116 0x15241898524813f 0x45410a833d012e 0x13d42a8835b03a2) (w 0xcac12785570d1a 0x15542ad8395070a 0x4fc09a8559000a 0x14fc11481410aa6))) (q (q (w 0x135c25b81f9004e 0x17c04f84d90cca 0x152a051c1ef09da 0x28c243830b0646) (w 0x137c325826f0162 0x5640ae808b013e 0x7e42ac80cb00be 0x14fc0f784ed0452)) (q (w 0x11d42a4405f804e 0x1a0c2a0804709f6 0x9c29f82330a4a 0x27c1f58554813f) (w 0x13b40af860d0aa6 0x150412481e30382 0x744011409f80be 0x9c29f813b0426)))) (q (q (q (w 0x28e04f805f0d06 0x102426b86570059 0x784035854705da 0x155c00184cd02d6) (w 0x143c0f18277049e 0x51c2ac841d0196 0x2fe34180270a7e 0xf6426b82c10ad5)) (q (w 0xbb41ae80d50816 0x1ac2a3867b06b6 0x51c05f811103c2 0x78c013853f0426) (w 0x156434180cb0a1e 0x87427681f3038a 0x14fc2a7809f0146 0xa04fc05f004e))) (q (q (w 0x1a0c10981e102d6 0x28e013853f00be 0x2fe0e0823509d9 0x153c0e880230439) (w 0x9c29f805f0d06 0x51402d807c819b 0x33410982150146 0x1a0c04f855b017e)) (q (w 0x17e013853f00be 0x4ac092800302e5 0xe02f81f50d06 0x121402386af09f5) (w 0x12fc065850f03c6 0xc123820500de 0xebc216405f8ab2 0xdfc1048287038a))))) (q (q (q (q (w 0xd642a8407d825e 0x4ec150807d00be 0x98c015855b028e 0x91c102806f007a) (w 0x9c29f80cb0006 0x494301820880fb 0x4ec0a382a100fa 0x98c102806f0196)) (q (w 0xac2ad8247007a 0x1f6013853f0006 0x81c190805f0449 0x81403e825f0c9e) (w 0x91c01e826304ce 0xe013853f0006 0x11a42d0843705bd 0xbdc15f862680bf))) (q (q (w 0x156405882ae80fb 0x126c116846907be 0xf424282bf028e 0x156c1d6818709f6) (w 0xc013853f0056 0x91c102806f097e 0x3540b5835a813f 0x13f4116846907e2)) (q (w 0xeb40a381830936 0x9c29f802b0ab6 0x91c102806f0006 0xf0435283ce8147) (w 0x28c112835f0d1a 0x121415f809f039e 0x11a41ef83f10aae 0x1bc25f853d028e)))) (q (q (q (w 0x126c27e8175045a 0xeb40c384fb0306 0x9c29f802b0ab6 0x156410282470006) (w 0x192c2408484813f 0x81403784bf09a6 0x100c28e40a3848e 0x28c1e784850e2a)) (q (w 0x155c14083910656 0x68c1c9830b014a 0x10b42178469032e 0x27c25e82170426) (w 0x2c403784bf0ab2 0x13f40ba822d007a 0x61c27d81830936 0x14fc015855b075a))) (q (q (w 0x8141238003004e 0xc2c12d8484813f 0x27c1dc86390726 0x61c0c184fd09f6) (w 0x156c1d6849b02ea 0xac03784bf0162 0x14fc1238205007a 0xcf2037c003004e)) (q (w 0x105a04fc009001e 0x26a051c3f505b2 0x27c2a7831b0062 0x9c29f821700c2) (w 0x127434684408137 0xc0568323071e 0x65c03780290aae 0xc2c013853f0426)))))) (q (q (q (q (q (w 0x15040698652817f 0x2942a4826d058e 0xf7c21380bf0a4a 0xbe420a85470a1e) (w 0x155c00182e7053e 0x85c047806f0052 0x26c18580270a7e 0x1a0c0878022817f)) (q (w 0x264052833d04da 0x1bc00180270a7e 0x10641bb821d063e 0x1842a78551017e) (w 0x9c29f82170426 0xa1c001806f0146 0x2a406e40238136 0x1a0c13685f7014a))) (q (q (w 0xdb420c82f90cf6 0xc2a7809b0046 0x14fc10b821300de 0x1a0a011c54b004e) (w 0x4b41d6809b8992 0x14fc2a783ab043a 0x27c0378003004e 0x58408b809a817f)) (q (w 0x2fc1498377043a 0x85c001854f0832 0x18404f821300de 0x8c218842f07ea) (w 0x1522011c0270a7e 0xa42ab8547069a 0xb9c10b808f00de 0x14fc2928003015a)))) (q (q (q (w 0x8e2a58023004e 0xcf400ec01d0bd1 0xc0118099015b 0x14fc030821700de) (w 0x16d43794023804e 0x8c118823509da 0xc03780270a7e 0x152c15980008047)) (q (w 0x5ca05fc55b0003 0x39400040cd8302 0x13b2000c0230ab6 0x8a41138071021a) (w 0x9c29f854f000a 0xfa011c06f0006 0x14fc00080e1834a 0x60378003004e))) (q (q (w 0x1bc0d28003007d 0x84a01fc0270a7e 0x6c03140e5834a 0x2fe37980be80c7) (w 0x77400f80410679 0x76c013853f007e 0x24a078c00300de 0xc01f80ad007e)) (q (w 0xc642a5409380de 0x24c05f40ad8dd2 0xf841af81b28127 0x66c00d81d8817f) (w 0x9c29f810f019a 0x14341806f0006 0x414017833c820b 0x1a5429f402f807e))))) (q (q (q (q (w 0x416049806f004e 0x15641af802f0aa9 0xb440da41098002 0x1682089c39509ea) (w 0xeb402fc05f02c2 0x139c31481130ab6 0x1344350843d09ae 0x154c34683cf0576)) (q (w 0xc2a685370a86 0xa42ab80010ab2 0x9c29f806f0126 0x15540788197020a) (w 0x21a082c109005e 0x14fc03780930052 0x21e2a08105004e 0x416049800304d5))) (q (q (w 0xe5c00c83fb0101 0x12cc13f834f05ae 0x134412e81e703d6 0x154c34683cf0576) (w 0x65c04382490722 0x424017855501e2 0x153429b834b056e 0x155c0008559039a)) (q (w 0x14fc03780930052 0x18c22e4019804e 0xbe01f806f0006 0x64031c6f90aa1) (w 0x414341408180de 0xc1c1638546810f 0xc4c27a84e70926 0x1524043805f0ab6)))) (q (q (q (w 0x20419e80990a4a 0x85c0cd808f005e 0xfc00085590426 0x154c00c85510aae) (w 0x1bc049802901aa 0x2061da80270a7e 0x444066819b03b5 0x9c29f80050d06)) (q (w 0x202066c06f0006 0x154406685550722 0x22c02740818032 0x152a027c06f00ee) (w 0x2a427d83bf057e 0x9c29f854f02ea 0xccc1c9808700de 0x10f410b802f0d06))) (q (q (w 0x20419583cf09a2 0x65c03780290aae 0x154406685550426 0x9c29f80930032) (w 0x45402781de80ef 0x1a8426b8077067a 0x65c040832b079e 0x154406685550426)) (q (w 0x42ac80030032 0x24c0148557007e 0x66013853f00de 0xa41c88359056d) (w 0x9c29f806f0126 0xb7410e8123025a 0xc2a783ad00be 0x6426682130336)))))))) (q (q (q (q (q (q (q (w 0x24c00080290aae 0xed4013853f00de 0xe4402f84c8809f 0x13c341802f056e) (w 0x85c01f809f076a 0x6426682130336 0x24c00080290aae 0x6013853f00de)) (q (w 0x155400280430135 0x84c10b819b0002 0x14fc01f809f0126 0xcf2000c06f004e) (w 0x76c0ee801f00b6 0x9c29f8035041e 0x66000806f0006 0x85200fc08d0a95))) (q (q (w 0xc00e833d034a 0x14fc341814500de 0xbe00c8001004e 0xb201fc3b10795) (w 0xb9c1a784b50922 0xc20a841706ba 0x8bc29280c70112 0x1ac27682310392)) (q (w 0x7742878101020e 0x1bc001807303b6 0x155c0a2813b0a82 0x1a34017820d0436) (w 0x9c29f8683028e 0x4440ed402d8002 0x151c01685510087 0x1bc001802f041a)))) (q (q (q (w 0x9c29f80010d06 0x44402883f2805b 0xb40d3858303ba 0x14fc3418145028e) (w 0x40378003004e 0xd7c3608628805b 0xb400285550116 0x199c173801e805f)) (q (w 0x14fc03780030b06 0x15440178559004e 0x14942ad84ed021a 0x8b4113832b07be) (w 0xf6410d815b0456 0xcf410a807507ba 0x640ee810100a2 0x9c29f858300ce))) (q (q (w 0xb4000806f0006 0x14fc1168022803f 0x6410a802d004e 0x6600f80270a7e) (w 0x5ac09180530329 0xc135826d02b2 0x8e01680050002 0x18a426c86650159)) (q (w 0x4342a8854700b2 0x14942ad84cd09da 0x56c115822d044e 0x642ac80230436) (w 0x403780270a7e 0x155c01680050aaa 0x1bc00181db003e 0x156403280628033))))) (q (q (q (q (w 0xeb42fb855b099a 0x8742bd815901aa 0x155409a80030a9e 0x83c106802d000a) (w 0xcf40d385570002 0x14fc0378019034a 0xc2d1401f804e 0x69419e801f0216)) (q (w 0x9c29f806f0032 0x77c086821c8007 0xcc001401983ba 0x21403c40018002) (w 0xc1c05384228007 0xdcc2068316803f 0x105413e84188047 0xbe1b483ce805b))) (q (q (w 0x1442019c2310429 0x1c290800d0022 0x1c22b404f8a42 0x14e3088011001a) (w 0x3a202cc13b00c1 0x9aa031c011000e 0x119409b40658322 0x1052033c103069e)) (q (w 0x1ce135842d0786 0x84c03bc0270acd 0x44006800701d2 0xd241fb833901fe) (w 0x9ac0c6806500e6 0x1ce01380e280cb 0x19411d823f045a 0x105421486d88103)))) (q (q (q (w 0x196040806506e6 0x84c35f806701c5 0x3a41c9826309d2 0xd740fc82b101fe) (w 0x113c19684110786 0x44003845106ce 0xd1c19c8677001a 0xe741d4805301da)) (q (w 0x19e03282070406 0xea40fc822d08d5 0x20603282070406 0x2041e1806704dd) (w 0x11fc1a0817280cf 0x3400380e901ce 0xd1c1d4801101fe 0x19c03282070406))) (q (q (w 0x206116821280cf 0xea4158825300cd 0x19410381f90406 0x7e412982b080cf) (w 0x21e0328203040e 0x13a2044c22d0859 0x11fc0c4808b8b92 0x1941038203010e)) (q (w 0x1940c683c880cb 0x1c2b8406580ce 0x1702033c00d0022 0x21e28b853f00da) (w 0x23605c80bd0a11 0x19a049c00d0029 0x8ec13640678c12 0x27e00884ac8137)))))) (q (q (q (q (q (w 0x2053c1f903b5 0x95c00040ad8496 0x84c0e881728173 0x9e41428126818f) (w 0x69c1ec40cd84f6 0x40e088833681e3 0x102082c11106b5 0xc341924041828a)) (q (w 0x199424a801e8213 0x8e410086da803f 0x42615f81088217 0x19ca01cc1870071) (w 0xe3a086c1bd0376 0x1c2089c15902c2 0x10b2038c1e5037e 0x68208ac1c50382))) (q (q (w 0x7040ed41178a46 0x41c0d6411b837a 0x2408781168243 0x28604c80a08013) (w 0x1c00680e703c1 0x49610e80ff0022 0xf42093c2330ce9 0xb9c24b8417099e)) (q (w 0x2441638653060e 0x1bc12a85ba8253 0x5640a1402b8056 0xc04006406f8dc2) (w 0xb6414f82fc8263 0x18a099c417082a 0x27a031c0ff001a 0x39c0ed409f8c2a)))) (q (q (q (w 0x4de003800d026b 0xa3c148831f0c85 0x1c0088092827f 0x4de19c81368127) (w 0x3a209ac0eb0269 0x506109866f0232 0x50e2d081bf0859 0x34003801108a5)) (q (w 0x53605b852c8297 0x18a0aac1a901d5 0x8fc041415782b2 0x2dc06084f88107) (w 0x3fc008813682b7 0x3d407c819481ff 0x56c1db84fa826f 0x58e002803682b7))) (q (q (w 0x39a0b2c0db05e5 0x7740ed811900ea 0x36c089819480eb 0x3fa089c26d04d6) (w 0x1a0a0b4c23f0476 0x65c0944177800a 0xa4040805f0b32 0x19fc29d85270b16)) (q (w 0x56409b80b10172 0x584218830b0226 0x36c0bb826b032a 0x1bc409f816904da) (w 0xa6341820503ee 0xa402fc0b90b11 0xd3409481488053 0x244187819706f6))))) (q (q (q (q (w 0x162c379869b0282 0x19fc2c3853b0a4e 0xa40b2815b0172 0x1a0c10281f70de2) (w 0x2e42c6402980be 0x2e40b140298052 0xa6341802900bf 0x146206dc133085d)) (q (w 0x143a089c0c3017a 0x15ba069c0c301a6 0x1e008800d000e 0x3605e80b70a19) (w 0x3428780c90a49 0x4a6309814a801b 0x1742003c605000d 0x7cc382413385ee))) (q (q (w 0x24e2858092826f 0x143a099c1330a2d 0x13da060c0c101a2 0x2f606084fb017a) (w 0xce2060c1f50c99 0x3e4041414188c2 0x36606c82fe8107 0x8a07cc0270ba1)) (q (w 0x872011c1f501ea 0xeb40ee81df0246 0x6520a5c22d0cd6 0xd24098416582c2) (w 0x20e03280828263 0x8a02ec05d029d 0x3240d5402380ca 0x1f6068807c8193)))) (q (q (q (w 0x15a038c69900e1 0xd7c3804057804e 0x26e0f7809a81a3 0x18a20a7c27907a9) (w 0x1712022c045098a 0x17342e5850301a2 0xba42e240d1804e 0x8a423f41698b82)) (q (w 0xf220bbc67f044e 0x5dc06f403f807e 0x62428d808a81bf 0x1972045c0c101be) (w 0xcb401740c1847a 0x3d4090402f87c2 0x8f40bf826a81bf 0x5de0f783148243))) (q (q (w 0x19a0bcc23b074d 0x5ee2b6811f05d2 0x17420bec1f509d1 0x61c068416982d2) (w 0x16c20940d182ea 0x84a0c0c0790026 0x6020c5c1db02d6 0x8740c5418d8036)) (q (w 0x64624685e4831f 0x34e08980d30a81 0x3a20cac30f0919 0x68610b8215034a) (w 0x8620a6c14d0a81 0x14920d4c147034a 0x30e0a680cf0186 0x614067c10702e5))))))) (q (q (q (q (q (q (w 0x15602a81a0829b 0x16620c2c1bf05dd 0x2342a541a189b6 0x152a046c0bd0a3e) (w 0x30c2ed8531016a 0x25c07484c8816b 0x97c0ee40978132 0x77a04cc125043a)) (q (w 0x26604c810708e2 0x53a05ec1a50835 0x80c27440c384f6 0x2c30340e9840e) (w 0xb0407885e48017 0x51431e860a824b 0x11bc04b8650829f 0x53c087810702d6))) (q (q (w 0x17542ee81270132 0x91c34180270b7a 0x1040ce8218812f 0x642020c13b024e) (w 0xbac0e482b501e2 0x34c0c080330ca2 0x14403a805b0a32 0x1ac08785d701ce)) (q (w 0x75c020846f03aa 0x9c2de85db0bb2 0x91c34181070baa 0x65409282bc8067) (w 0x1b1a028c0270b7a 0x23c02882e705d2 0x28410c852d016a 0x10401981450262)))) (q (q (q (w 0x177403581d503ae 0x175c01385bd0baa 0x1a0c08385db0bb2 0x183402c4033848e) (w 0x71436b846f04ee 0xaf402885e50582 0x146403682eb032a 0x39c0d281dd0196)) (q (w 0x14b405a8091002e 0x4440838033012e 0x9c2de85d5021e 0x175c12386830a82) (w 0x3aa00bc5db0bb2 0x78431e804b0092 0x16f42ea80bc8067 0x1a0a028c247004e))) (q (q (w 0x1abc2f140758096 0x179c28283cb0bbe 0x7f409580470cf6 0x60408d8011025e) (w 0x32c28c80750ad2 0x1440ed804103c6 0x16f434182470066 0x1242ee85d5004e)) (q (w 0x462ed8683002e 0x4200bc1a50075 0x1b41714011815a 0x6f41ec403385da) (w 0x7d40dc403b8392 0x1040c7826a8083 0x3f41138051849a 0xe6115803880db))))) (q (q (q (q (w 0x4ec114817f0c41 0x9c01e859e80eb 0x9b40958156807b 0x198c381409784de) (w 0x11a204cc2eb064e 0x7040ee40a18c7e 0x41c309821d0252 0x2b41148010815b)) (q (w 0x43c2fa8054815b 0xc42294055815a 0x2f613980e4816b 0x2f40f780590251) (w 0x7441094059820e 0x164229803500a2 0x43c05680550022 0x57c09440358c26))) (q (q (w 0x1560e0817308e2 0x16608b807502f9 0x1240d2804b08a5 0x7c40fd81288097) (w 0xd402581e0815b 0x4a40fa8010806b 0x2b40c680348097 0x84a025c04b0382)) (q (w 0x74c025813b00aa 0x76c025c03503aa 0x15408780b480ab 0x15601a80170432) (w 0x12e42f1824b0aa9 0x1540cd81d702e6 0xd400b86130bea 0x12c0b880c4802f)))) (q (q (q (w 0x5c01a85f5028a 0xd608985da802f 0x51429182510c41 0x4f42c0400f801e) (w 0x3d408380588097 0x5400980750096 0x1b2007c50b001e 0x8a4063401583de)) (q (w 0x156126817f0276 0x60c0fa801d001d 0x3e00a80550126 0xda00ec28500b1) (w 0x7402cc00104ae 0x4b41bb83ad07f2 0x66c0d380230cfa 0xc5c0e9869903ae))) (q (q (w 0x2a4344804c803b 0x1b84126822902b2 0x6c0cd801d0672 0x138a00ec1d30d32) (w 0x93423180a90006 0x66c0d283390dc2 0x740e986990036 0x134018857280db)) (q (w 0x16421a80a90c36 0x1b401181d30d32 0xe7a011c1a70036 0x7403680230006) (w 0x44001c01b034a 0x37405284308037 0x1bc1d684e302ca 0x9c200ec23500ca)))))) (q (q (q (q (q (w 0x2ec01a40238152 0x8c069851f0a96 0xb2011c0b1011a 0x1c2016c1fd06e6) (w 0x7f401681df0032 0x6c0cd81a70672 0x1a640ff828a8033 0xb6354858c8037)) (q (w 0x15a018c05500bd 0x1ae42c585890616 0xf7c32b84930d42 0xd7c20582bb09ae) (w 0x16542c982f7065a 0x16642c285130b2e 0xa42cd858d0aba 0xb7406a835b0172))) (q (q (w 0x7340f181d103f2 0x69c0418055032e 0x2a400e85a0806b 0x69c01a86e102c2) (w 0x8a407d80f30336 0x7601880550052 0x166c2cb80450b25 0xf7c2a283590172)) (q (w 0x52424640318052 0x16342cc858b0b12 0xc435c830b0172 0x1ac00181430726) (w 0x52c0ba8123025a 0x7b4014802304d6 0x19ac19c804103ea 0x740cd81a7045a)))) (q (q (q (w 0xd7c0bd81928007 0x24c08282bf0c1e 0xd0c30b81b70c12 0x1440c38183002e) (w 0x66c0d380b9006e 0x9b40588003003a 0x6240e5402384d6 0x66c135802303da)) (q (w 0x6841224023803a 0x144c01685270b36 0xa405c859d0b1a 0x8ac10d8003034e) (w 0x6240a680b28053 0xba014c20d0052 0xe443078053072a 0x27c0768141020a))) (q (q (w 0xb60cb83390afa 0x5c0168183019d 0xa402c819b034e 0x74011821b041a) (w 0x51c1c640178006 0x1a841e7832d0c22 0x183c2c7840909ae 0xd1c1ab80b905ee)) (q (w 0x47c105804f068a 0xce404f80ed00ce 0x78c0e881f703ea 0x66c0d38197002e) (w 0x6200bc003003a 0x5c20081f908c2 0x3fa001c01d0006 0x17c00ac015020e))))) (q (q (q (q (w 0x29c20084610cda 0x2aa00bc1f90006 0x8b400cc66f00ba 0x77408c8015002e) (w 0x7e405384610cda 0x77200bc0030802 0x6600181190032 0x5400c822d00bd)) (q (w 0x5600181db0cda 0xfc02980bf0c25 0x16c07081a902d6 0x132c04f86190202) (w 0x3dc07e83490686 0x24a00cc60f0c2e 0x181405b86130212 0x2c2a78189030e))) (q (q (w 0x6407381450432 0xc6437484f10c96 0x76c10d822b0a66 0x27c2f7811903ba) (w 0x19b407e83430996 0xd1c044861901ee 0x2e42c880430692 0x62c135400b8c2e)) (q (w 0x182405c85910016 0x2e00b8003002a 0x14ca00ac1890b91 0x1abc00780c90072) (w 0x190430780150c26 0x2e410586190b1e 0x182429084cb0112 0x3ec1a283470c2e)))) (q (q (q (w 0x78c00b83430692 0x2c0fa81ef03ee 0x18c1308212801f 0x7d40f780550096) (w 0x6605c858e802b 0xbdc21681990861 0x163428981630b36 0x57404b80b10172)) (q (w 0x5400c82290426 0x78c0fb81ef001e 0xe00180170016 0x7dc05881330271) (w 0x9c24d865f03c6 0x10c0b480d08017 0x6fc007c0270006 0x4540bc80b10ce6))) (q (q (w 0x9c00580e30136 0x10b41ef80410006 0x45a005c4310616 0x560c1810703ea) (w 0x5cc08b863502a1 0x60c08381f50a46 0x13a413080fe802f 0x8ec00b813f0033)) (q (w 0xc005823f0482 0x37c06181168017 0x640c1810703ea 0xd1c11f84290476) (w 0x24c0d8804e8033 0x6240c381f70252 0x7627480ff02ea 0x4d2011c1ef0bd1))))))))) (q (q (q (q (q (w 0x7bc08e80230092 0x8c01385be8047 0x740bc816f0006 0x640208393068e) (w 0x140a00ec0030016 0x9c26f85cd035e 0xc6c21783df0812 0xc7415180770026)) (q (w 0x9406e804905a6 0x2c424d81e3068e 0x11c32f83a906f2 0xcdc08181f7021e) (w 0x64020801d0936 0x3e2005c0030016 0x2e005801d8006 0x7dc138818702b5))) (q (q (w 0x1ca006c00d0162 0x34011c1770182 0x3633f80b1073e 0x8e33f839f0045) (w 0x7d406f80cd022d 0x960398183020e 0xb1c2e7819f001d 0x19cc28b85c10066)) (q (w 0x7bc11c810b04d6 0xc8c24e8657004a 0x3401385d3061a 0xc33f800b003a) (w 0x9ac33980d0801f 0xc0cf803b0086 0xb1c2e0402983de 0x13ac16080290b9e)))) (q (q (q (w 0x124c012800f0a56 0x174c1868323093a 0x2c00e800d004e 0x9c29f80030cfe) (w 0xc01381690006 0x960018168801f 0xb24077844500d1 0x8403f83e507ce)) (q (w 0x145c04386c50066 0x36406b81e30a06 0x54c04e80230242 0x12a421585650b8e) (w 0x1704250861d0cae 0x174c1868323093a 0x2ba010c67f001a 0x552011c091010e))) (q (q (w 0x9ac10d801f0092 0x173c01181f7089a 0x14ac04884eb058e 0x127c2df817f0042) (w 0x124c2e084a9087e 0xc340128323093a 0x74006800f0ba6 0x14fc001867f0016)) (q (w 0x170c005c0270006 0x3601381670006 0x192c24080470a05 0x17341ef842309e2) (w 0x14ac00283190bfa 0x48408b821b0ba6 0x340fc85f70936 0x5fc00180270b7e))))) (q (q (q (q (w 0x7601385c4801f 0x72007c003001e 0x9c2e1401d8006 0x4340df85ed0016) (w 0x740b3800303ba 0x3400e401f83de 0x42c275852a801b 0x26424e85170926)) (q (w 0x170416382bf0212 0x174c2e185030a7e 0x8601385cd0b9e 0x8404a82cb0c89) (w 0x624035801d0006 0x34058801f030e 0xfdc04280da8043 0x9940068021026e))) (q (q (w 0x1ea010c01f03de 0x7c0068237010a 0x8413581c90472 0x794006401f83de) (w 0x9b408d81c9052e 0x7bc00f808b04e2 0x7e007816701fa 0x3c0fc801b01fd)) (q (w 0x2c003401b803e 0x7c1cf81670036 0x1e2003c01d001e 0x240ef801301ae) (w 0x5c00a80190486 0x6c0208183020e 0x7c003800d03f2 0x1e3408003001e)))) (q (q (q (w 0x3a428a807d0b71 0x140413581e30196 0xf7c2d7804702da 0x1425f81470142) (w 0x440158075045a 0x16ac2d280270b3e 0x11e405185b8800b 0x16dc18580a506aa)) (q (w 0x6140478267097a 0x18431084b90346 0x169c00280810ae6 0x8b405885ab0b52) (w 0xac2d785a5007a 0x954013857f0b3e 0x6000801104ae 0x400380110006))) (w 0x22 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h99 h101 h103 h104 h119
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u111 := (R (R (R u103 (R (R Z2005 u99 99) u101 101) 103) u104 104) u119 119)
  have u71 := (R (R (R u103 (R (R Z2007 u99 99) u101 101) 103) u104 104) u119 119)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u7 := (R u71 Z300 71)
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s1238581 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1432,Z3071,(R Z4122 u107 107)⟩,⟨Z590,(R u98 Z1730 98),Z3651,Z590⟩,⟨Z917,(R (R Z2274 u107 107) u112 112),Z3901,Z917⟩,⟨Z1212,Z2700,Z4018,Z1212⟩⟩,⟨⟨Z158,Z1519,(R (R Z3199 u61 61) u64 64),Z158⟩,⟨Z695,(R u98 Z1841 98),Z3760,Z695⟩,⟨(R u18 Z983 18),(R (R Z2456 u47 47) u64 64),Z3933,(R u18 Z983 18)⟩,⟨Z1267,Z2783,Z4035,Z1267⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),Z1542,Z3341,(R u103 (R u71 Z330 71) 103)⟩,⟨Z786,Z2064,Z3826,Z786⟩,⟨Z1058,(R u34 (R u18 Z2560 18) 34),(R Z3966 u79 79),Z1058⟩,⟨(R u82 Z1325 82),(R (R Z2884 u55 55) u64 64),(R Z4054 u107 107),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z449 65),Z1643,Z3546,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2191 u47 47) u59 59),Z3864,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),Z2653,Z3983,(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2966,Z4074,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1444,(R (R Z3094 u59 59) u64 64),(R Z4134 u112 112)⟩,⟨Z614,(R u98 Z1736 98),Z3716,Z614⟩,⟨Z950,(R (R Z2300 u47 47) u61 61),(R Z3909 u112 112),Z950⟩,⟨Z1217,Z2733,(R Z4023 u107 107),Z1217⟩⟩,⟨⟨Z194,Z1528,Z3221,Z194⟩,⟨Z720,(R Z1875 u39 39),Z3764,Z720⟩,⟨(R u82 Z1000 82),(R Z2461 u64 64),Z3944,(R u82 Z1000 82)⟩,⟨Z1277,Z2794,(R Z4040 u109 109),Z1277⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),(R u63 (R u31 Z1562 31) 63),Z3439,(R u103 (R u71 Z342 71) 103)⟩,⟨Z790,Z2077,Z3830,Z790⟩,⟨Z1065,(R u98 (R u82 Z2587 82) 98),(R (R Z3971 u79 79) u109 109),Z1065⟩,⟨(R u82 Z1332 82),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4058,(R u82 Z1332 82)⟩⟩,⟨⟨(R Z484 u2 2),(R Z1653 u95 95),Z3602,(R Z484 u2 2)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2229,Z3874,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u31 Z1134 31),Z2679,Z3988,(R u31 Z1134 31)⟩,⟨Z1410,Z2992,Z4078,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1494 u95 95),Z3117,Z4144⟩,⟨Z622,(R u98 Z1742 98),Z3722,Z622⟩,⟨Z961,Z2337,Z3921,Z961⟩,⟨Z1226,(R (R (R Z2752 u101 101) u119 119) u125 125),Z4027,Z1226⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1533,(R (R Z3227 u125 125) u128 128),(R u71 (R u65 Z231 65) 71)⟩,⟨Z777,Z1929,Z3786,Z777⟩,⟨(R u82 Z1012 82),Z2512,(R Z3952 u112 112),(R u82 Z1012 82)⟩,⟨(R u18 Z1290 18),Z2804,Z4044,(R u18 Z1290 18)⟩⟩,⟨⟨(R u71 Z382 71),(R u63 (R u31 Z1569 31) 63),Z3489,(R u71 Z382 71)⟩,⟨Z795,(R u34 Z2128 34),Z3839,Z795⟩,⟨Z1074,(R (R Z2619 u55 55) u59 59),(R Z3975 u79 79),Z1074⟩,⟨Z1369,(R (R Z2935 u59 59) u61 61),Z4063,Z1369⟩⟩,⟨⟨Z531,(R (R Z1657 u95 95) u128 128),Z3616,Z531⟩,⟨(R u82 Z902 82),Z2236,Z3878,(R u82 Z902 82)⟩,⟨(R u71 Z1167 71),Z2690,(R Z4000 u112 112),(R u71 Z1167 71)⟩,⟨Z1423,Z2998,Z4092,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1499 u95 95) u125 125),(R (R Z3122 u123 123) u128 128),Z4152⟩,⟨Z652,(R u34 Z1800 34),Z3738,Z652⟩,⟨Z966,Z2345,Z3925,Z966⟩,⟨Z1256,Z2767,Z4031,Z1256⟩⟩,⟨⟨(R Z270 u2 2),Z1538,Z3328,(R Z270 u2 2)⟩,⟨Z782,Z2025,Z3803,Z782⟩,⟨Z1044,Z2538,(R Z3962 u79 79),Z1044⟩,⟨(R u18 Z1306 18),Z2878,Z4048,(R u18 Z1306 18)⟩⟩,⟨⟨(R u65 Z441 65),(R u31 Z1574 31),Z3496,(R u65 Z441 65)⟩,⟨Z817,(R u98 Z2154 98),Z3859,Z817⟩,⟨(R u82 Z1103 82),(R (R (R Z2645 u99 99) u119 119) u123 123),(R Z3979 u79 79),(R u82 Z1103 82)⟩,⟨(R Z1388 u95 95),(R (R Z2961 u123 123) u125 125),(R Z4069 u109 109),(R Z1388 u95 95)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R u98 (R u65 Z1694 65) 98),Z3632,(R (R Z560 u79 79) u107 107)⟩,⟨(R u82 Z910 82),Z2269,Z3896,(R u82 Z910 82)⟩,⟨Z1201,Z2695,Z4012,Z1201⟩,⟨Z1427,Z3013,Z4100,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1433,Z3085,(R (R Z4124 u109 109) u112 112)⟩,⟨Z592,(R u98 Z1731 98),Z3661,Z592⟩,⟨Z935,Z2294,Z3902,Z935⟩,⟨Z1213,(R (R Z2721 u55 55) u61 61),Z4019,Z1213⟩⟩,⟨⟨Z173,Z1520,(R (R Z3200 u61 61) u64 64),Z173⟩,⟨Z697,(R (R Z1850 u99 99) u104 104),Z3761,Z697⟩,⟨(R u82 Z997 82),(R (R Z2458 u47 47) u64 64),Z3938,(R u82 Z997 82)⟩,⟨Z1268,Z2787,Z4036,Z1268⟩⟩,⟨⟨(R u71 Z332 71),Z1551,Z3380,(R u71 Z332 71)⟩,⟨Z787,Z2067,Z3827,Z787⟩,⟨Z1059,(R u98 (R u82 Z2577 82) 98),(R Z3967 u79 79),Z1059⟩,⟨(R u82 Z1328 82),Z2898,(R Z4055 u109 109),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z450 65),Z1644,Z3553,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2193 u47 47) u59 59),Z3866,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),Z2664,Z3984,(R u82 Z1120 82)⟩,⟨Z1394,Z2972,Z4075,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1447,(R (R Z3096 u59 59) u64 64),(R Z4139 u112 112)⟩,⟨Z615,(R u98 Z1737 98),Z3718,Z615⟩,⟨Z951,Z2329,Z3911,Z951⟩,⟨Z1222,(R (R (R Z2747 u101 101) u119 119) u125 125),(R Z4024 u109 109),Z1222⟩⟩,⟨⟨(R u1 Z201 1),Z1529,(R (R Z3224 u125 125) u128 128),(R u1 Z201 1)⟩,⟨Z723,(R u34 Z1911 34),Z3765,Z723⟩,⟨(R u82 Z1007 82),Z2488,Z3945,(R u82 Z1007 82)⟩,⟨Z1280,Z2799,(R Z4041 u112 112),Z1280⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),(R u63 (R u31 Z1563 31) 63),Z3458,(R u103 (R u71 Z345 71) 103)⟩,⟨Z791,(R (R Z2112 u107 107) u109 109),Z3831,Z791⟩,⟨Z1069,Z2594,(R (R Z3972 u79 79) u112 112),Z1069⟩,⟨Z1337,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4059,Z1337⟩⟩,⟨⟨Z512,(R (R Z1654 u95 95) u128 128),Z3609,Z512⟩,⟨(R u82 (R u65 Z864 65) 82),Z2230,Z3875,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,Z2680,Z3992,Z1156⟩,⟨Z1412,Z2994,(R Z4084 u109 109),Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1495 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),Z4146⟩,⟨Z625,(R u98 (R Z1745 u66 66) 98),Z3733,Z625⟩,⟨Z962,Z2339,Z3922,Z962⟩,⟨Z1228,Z2753,Z4028,Z1228⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1534,Z3319,(R u71 (R u65 Z232 65) 71)⟩,⟨Z778,(R u98 Z1948 98),Z3789,Z778⟩,⟨Z1021,Z2513,Z3954,Z1021⟩,⟨(R u18 Z1297 18),Z2805,Z4045,(R u18 Z1297 18)⟩⟩,⟨⟨(R u71 Z387 71),(R u63 (R u31 Z1571 31) 63),Z3491,(R u71 Z387 71)⟩,⟨Z796,(R u98 Z2145 98),Z3840,Z796⟩,⟨Z1076,Z2624,(R Z3976 u79 79),Z1076⟩,⟨Z1370,(R (R Z2938 u59 59) u61 61),Z4064,Z1370⟩⟩,⟨⟨Z533,(R u34 (R u1 Z1663 1) 34),Z3617,Z533⟩,⟨(R u82 Z906 82),Z2240,Z3879,(R u82 Z906 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2691,Z4006,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1424,Z3001,Z4094,Z1424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1500,(R Z3123 u128 128),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1803 34),Z3756,(R (R Z666 u79 79) u109 109)⟩,⟨Z970,Z2374,Z3927,Z970⟩,⟨Z1262,Z2768,Z4032,Z1262⟩⟩,⟨⟨Z287,Z1539,Z3333,Z287⟩,⟨Z783,Z2027,Z3805,Z783⟩,⟨Z1051,Z2539,(R Z3963 u79 79),Z1051⟩,⟨(R u82 Z1316 82),(R (R Z2880 u55 55) u64 64),Z4049,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z443 65),Z1606,Z3500,(R u65 Z443 65)⟩,⟨Z820,(R u98 Z2157 98),Z3860,Z820⟩,⟨(R u82 Z1107 82),(R (R (R Z2646 u99 99) u119 119) u123 123),(R Z3980 u79 79),(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2963 u125 125),(R Z4070 u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R u98 (R u65 Z1695 65) 98),Z3633,(R (R Z564 u79 79) u107 107)⟩,⟨(R u82 Z912 82),(R (R Z2270 u107 107) u112 112),(R Z3897 u79 79),(R u82 Z912 82)⟩,⟨Z1202,Z2696,Z4014,Z1202⟩,⟨Z1428,Z3015,Z4102,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1437,(R (R Z3092 u59 59) u64 64),(R Z4126 u109 109)⟩,⟨Z598,(R u98 Z1732 98),Z3670,Z598⟩,⟨Z938,(R (R Z2297 u47 47) u61 61),Z3903,Z938⟩,⟨Z1215,(R (R Z2722 u55 55) u61 61),Z4020,Z1215⟩⟩,⟨⟨(R Z188 u66 66),Z1521,(R (R Z3201 u61 61) u64 64),(R Z188 u66 66)⟩,⟨Z701,Z1860,Z3762,Z701⟩,⟨(R u82 Z998 82),(R (R Z2459 u47 47) u64 64),(R Z3940 u79 79),(R u82 Z998 82)⟩,⟨Z1273,Z2788,Z4037,Z1273⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),(R u63 (R u31 Z1557 31) 63),Z3418,(R u103 (R u71 Z333 71) 103)⟩,⟨Z788,Z2074,Z3828,Z788⟩,⟨Z1063,(R u98 (R u82 Z2583 82) 98),(R Z3968 u79 79),Z1063⟩,⟨(R u82 Z1329 82),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4056 u112 112),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z452 65),Z1646,Z3560,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2195 u47 47) u59 59),Z3868,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,Z2665,Z3985,Z1126⟩,⟨Z1404,Z2977,Z4076,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1478,Z3111,(R Z4140 u112 112)⟩,⟨Z617,(R u98 Z1739 98),Z3719,Z617⟩,⟨Z952,Z2332,Z3918,Z952⟩,⟨Z1223,(R (R Z2748 u119 119) u125 125),(R Z4025 u112 112),Z1223⟩⟩,⟨⟨(R u1 Z212 1),Z1530,(R (R Z3225 u125 125) u128 128),(R u1 Z212 1)⟩,⟨(R u31 Z736 31),(R u34 Z1912 34),Z3774,(R u31 Z736 31)⟩,⟨(R u82 Z1009 82),Z2499,Z3946,(R u82 Z1009 82)⟩,⟨Z1286,Z2801,Z4042,Z1286⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),(R u63 (R u31 Z1566 31) 63),Z3467,(R (R u71 Z347 71) u79 79)⟩,⟨Z792,(R u34 Z2119 34),Z3833,Z792⟩,⟨Z1070,(R (R Z2615 u55 55) u59 59),(R Z3973 u79 79),Z1070⟩,⟨Z1341,(R (R Z2933 u59 59) u61 61),Z4061,Z1341⟩⟩,⟨⟨Z519,(R (R Z1655 u95 95) u128 128),Z3613,Z519⟩,⟨(R u82 (R u65 Z866 65) 82),Z2233,Z3876,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u71 Z1158 71),Z2681,(R Z3996 u107 107),(R u71 Z1158 71)⟩,⟨Z1414,Z2995,(R Z4086 u112 112),Z1414⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1496 u95 95) u125 125),(R (R Z3119 u123 123) u128 128),Z4148⟩,⟨Z634,Z1754,Z3735,Z634⟩,⟨Z963,Z2341,Z3923,Z963⟩,⟨Z1231,Z2755,Z4029,Z1231⟩⟩,⟨⟨(R u65 Z237 65),Z1535,Z3325,(R u65 Z237 65)⟩,⟨Z780,(R u98 Z1949 98),Z3791,Z780⟩,⟨Z1023,Z2525,Z3960,Z1023⟩,⟨(R u18 Z1299 18),Z2859,Z4046,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z405 u104 104),(R u63 (R u31 Z1572 31) 63),Z3493,(R Z405 u104 104)⟩,⟨Z797,(R u98 Z2148 98),Z3854,Z797⟩,⟨(R u18 Z1082 18),(R (R (R Z2641 u99 99) u119 119) u123 123),(R Z3977 u79 79),(R u18 Z1082 18)⟩,⟨Z1375,(R (R Z2959 u123 123) u125 125),Z4066,Z1375⟩⟩,⟨⟨Z541,(R u34 (R u1 Z1666 1) 34),Z3619,Z541⟩,⟨(R u82 Z907 82),Z2241,Z3881,(R u82 Z907 82)⟩,⟨Z1182,Z2692,Z4008,Z1182⟩,⟨Z1425,Z3003,Z4096,Z1425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1510,Z3177,(R u71 (R u65 Z126 65) 71)⟩,⟨Z671,(R u34 Z1810 34),Z3758,Z671⟩,⟨(R u18 Z973 18),Z2375,(R Z3929 u107 107),(R u18 Z973 18)⟩,⟨Z1264,Z2781,Z4033,Z1264⟩⟩,⟨⟨(R Z296 u66 66),Z1540,Z3335,(R Z296 u66 66)⟩,⟨Z784,Z2028,Z3806,Z784⟩,⟨Z1053,(R u34 (R u18 Z2551 18) 34),(R Z3964 u79 79),Z1053⟩,⟨(R u82 Z1319 82),(R (R Z2881 u55 55) u64 64),Z4050,(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z446 65),(R u31 Z1611 31),Z3517,(R u65 Z446 65)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z2160 98),Z3861,(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1109 82),Z2647,Z3981,(R u82 Z1109 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),Z4072,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z565,(R u34 Z1719 34),Z3641,Z565⟩,⟨(R u82 Z914 82),(R (R Z2271 u107 107) u112 112),Z3899,(R u82 Z914 82)⟩,⟨Z1203,Z2697,Z4016,Z1203⟩,⟨Z1429,Z3016,(R (R Z4115 u107 107) u112 112),Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1438,(R (R Z3093 u59 59) u64 64),(R Z4132 u109 109)⟩,⟨Z610,(R u98 Z1735 98),Z3675,Z610⟩,⟨Z948,(R (R Z2299 u47 47) u61 61),Z3905,Z948⟩,⟨Z1216,(R (R Z2726 u55 55) u61 61),Z4021,Z1216⟩⟩,⟨⟨(R Z190 u66 66),Z1527,Z3220,(R Z190 u66 66)⟩,⟨Z718,Z1862,Z3763,Z718⟩,⟨(R u82 Z999 82),(R (R Z2460 u47 47) u64 64),Z3943,(R u82 Z999 82)⟩,⟨Z1274,Z2789,(R Z4039 u107 107),Z1274⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),(R u63 (R u31 Z1560 31) 63),Z3424,(R u103 (R u71 Z336 71) 103)⟩,⟨Z789,Z2076,Z3829,Z789⟩,⟨Z1064,(R u98 (R u82 Z2586 82) 98),(R (R Z3970 u79 79) u107 107),Z1064⟩,⟨(R u82 Z1331 82),(R (R Z2907 u119 119) u128 128),Z4057,(R u82 Z1331 82)⟩⟩,⟨⟨Z471,Z1649,Z3601,Z471⟩,⟨(R u82 (R u65 Z859 65) 82),Z2223,Z3873,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1129,Z2678,Z3986,Z1129⟩,⟨Z1407,Z2978,Z4077,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1490,Z3113,Z4142⟩,⟨Z618,(R u98 Z1740 98),Z3721,Z618⟩,⟨Z960,Z2333,(R Z3919 u79 79),Z960⟩,⟨Z1225,(R (R (R Z2750 u101 101) u119 119) u125 125),Z4026,Z1225⟩⟩,⟨⟨(R u1 Z213 1),Z1532,(R (R Z3226 u125 125) u128 128),(R u1 Z213 1)⟩,⟨(R (R Z746 u7 7) u47 47),(R u34 Z1916 34),Z3784,(R (R Z746 u7 7) u47 47)⟩,⟨(R u82 Z1011 82),Z2511,(R Z3951 u109 109),(R u82 Z1011 82)⟩,⟨Z1288,Z2802,Z4043,Z1288⟩⟩,⟨⟨Z353,(R u63 (R u31 Z1568 31) 63),Z3488,Z353⟩,⟨Z793,(R u34 Z2126 34),Z3837,Z793⟩,⟨Z1072,(R (R Z2616 u55 55) u59 59),(R Z3974 u79 79),Z1072⟩,⟨(R u31 Z1342 31),(R (R Z2934 u59 59) u61 61),Z4062,(R u31 Z1342 31)⟩⟩,⟨⟨Z521,(R (R Z1656 u95 95) u128 128),Z3614,Z521⟩,⟨(R u18 (R Z900 u2 2) 18),Z2235,Z3877,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u71 Z1161 71),Z2682,(R Z3998 u109 109),(R u71 Z1161 71)⟩,⟨Z1421,Z2997,Z4090,Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1497 u95 95) u125 125),(R (R Z3120 u123 123) u128 128),Z4150⟩,⟨Z650,(R Z1769 u39 39),Z3737,Z650⟩,⟨Z964,Z2343,Z3924,Z964⟩,⟨Z1235,Z2757,Z4030,Z1235⟩⟩,⟨⟨Z262,Z1536,Z3327,Z262⟩,⟨Z781,(R u98 Z1950 98),Z3801,Z781⟩,⟨Z1038,Z2537,(R Z3961 u79 79),Z1038⟩,⟨(R u18 Z1303 18),Z2872,Z4047,(R u18 Z1303 18)⟩⟩,⟨⟨(R u1 Z417 1),(R u63 (R u31 Z1573 31) 63),Z3495,(R u1 Z417 1)⟩,⟨Z815,(R u98 Z2151 98),Z3858,Z815⟩,⟨(R u18 Z1087 18),(R (R Z2642 u119 119) u123 123),(R Z3978 u79 79),(R u18 Z1087 18)⟩,⟨Z1381,(R (R Z2960 u123 123) u125 125),(R Z4068 u107 107),Z1381⟩⟩,⟨⟨Z546,(R u34 (R u1 Z1669 1) 34),Z3620,Z546⟩,⟨(R u82 Z909 82),Z2242,Z3895,(R u82 Z909 82)⟩,⟨Z1192,Z2693,Z4010,Z1192⟩,⟨Z1426,Z3004,Z4098,Z1426⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1516,(R (R Z3198 u61 61) u64 64),(R u65 Z128 65)⟩,⟨Z694,(R u98 Z1839 98),Z3759,Z694⟩,⟨(R u18 Z981 18),(R (R Z2377 u109 109) u112 112),(R Z3931 u112 112),(R u18 Z981 18)⟩,⟨Z1265,Z2782,Z4034,Z1265⟩⟩,⟨⟨(R u71 Z329 71),Z1541,Z3339,(R u71 Z329 71)⟩,⟨Z785,Z2031,Z3823,Z785⟩,⟨Z1057,(R u34 (R u18 Z2557 18) 34),(R Z3965 u79 79),Z1057⟩,⟨(R u82 Z1323 82),(R (R Z2883 u55 55) u64 64),Z4052,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1632 u64 64),Z3525,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2163 98),Z3863,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),Z2652,Z3982,(R u82 Z1113 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2965,Z4073,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z588,(R u34 (R Z1729 u2 2) 34),Z3642,Z588⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2272 u107 107) u112 112),Z3900,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1210,Z2699,Z4017,Z1210⟩,⟨Z1430,Z3017,(R Z4117 u107 107),Z1430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
