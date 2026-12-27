import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2404417 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 102816082649227) (lf 100949364644900102929465414) (lf 8121147447)) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (lf 100617462112403) (lf 16443482325) (lf 3326221)) (node (node (lf 118209782145171) (lf 133056611369066) (lf 118209782145171) (lf 118209782145171)) (lf 32439015923739) (lf 6376087639) (lf 3490127)) (node (lf 434221) (lf 963883583378350214) (lf 130307900334251) (lf 3408249))) (node (node (node (lf 9597689991) (lf 16241680498) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 62128917192783) (lf 13872496543863466164280)) (node (node (lf 1187857) (lf 128656685744206) (lf 1187857) (lf 1187857)) (lf 12416622771) (lf 118761685827734) (lf 3244331)) (node (lf 972878684850667656) (lf 12685107381) (lf 106994141370980030466244642) (lf 3473755)) (node (lf 30239724199943) (lf 15638077641) (lf 7584211051) (lf 3441023))) (node (node (node (lf 900812294652502150) (lf 11677859886) (lf 900812294652502150) (lf 900812294652502150)) (lf 91277957943850287122137102) (lf 63228026216531) (lf 68727732019293)) (node (node (lf 5570256915) (lf 14630559834) (lf 5570256915) (lf 5570256915)) (lf 93696104730989123407855638) (lf 66526426767385) (lf 3506487)) (node (lf 12550627467) (lf 811075) (lf 65427989127207) (lf 3457383)) (node (lf 6715398561535624495238) (lf 129206509478091) (lf 62129722695729) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 12214796342) (lf 13624500363) (lf 13624500363)) (lf 11215841098488869093392) (lf 1089988771796639890) (lf 909407)) (node (node (lf 954862087250813074) (lf 15436914790) (lf 954862087250813074) (lf 954862087250813074)) (lf 66524279119897) (lf 990912328639266970) (lf 3260741)) (node (lf 10335993998) (lf 56630687948871) (lf 62129454243881) (lf 3375473)) (node (lf 15637881001) (lf 7315628109) (lf 133605898215603) (lf 15369175064)))) (node (node (node (node (lf 1204363) (lf 786467) (lf 1204363) (lf 1204363)) (lf 6862972516324592599178) (lf 114912858300615) (lf 7986798679)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 102816619585683) (lf 1761367) (lf 3244321)) (node (node (lf 118209782145159) (lf 983152) (lf 118209782145159) (lf 118209782145159)) (lf 94905178124557991190806554) (lf 53332555800609) (lf 3293523)) (node (lf 1482915) (lf 5436416071) (lf 1062978719843958954) (lf 3506553))) (node (node (node (lf 11208351879) (lf 1335420) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 62128917192777) (lf 8389615731)) (node (node (lf 97316511015049) (lf 13825441870) (lf 97316511015049) (lf 97316511015049)) (lf 12685090997) (lf 66526426882133) (lf 3408175)) (node (lf 50031738707979) (lf 1548461) (lf 1089999767986790562) (lf 3408225)) (node (lf 88858040197222780681601030) (lf 15638012041) (lf 7449960551) (lf 83572547584016))) (node (node (node (lf 5033287691) (lf 102266795671606) (lf 5033287691) (lf 5033287691)) (lf 96218744414351) (lf 102158438002440724053245970) (lf 68726792364093)) (node (node (lf 12013707411) (lf 14630649946) (lf 12013707411) (lf 12013707411)) (lf 101717107957911) (lf 119311374549144) (lf 3359035)) (node (lf 120409073868939) (lf 1679561) (lf 108203214782563847118798886) (lf 3342697)) (node (lf 3288670247) (lf 129207314800843) (lf 13577312605488510992432) (lf 9664692240))) (node (node (node (lf 11610988683) (lf 117660227125306) (lf 11610988683) (lf 11610988683)) (lf 11879686289) (lf 5973385299) (lf 3162371)) (node (node (lf 47832446984199) (lf 1876080) (lf 47832446984199) (lf 47832446984199)) (lf 12416639145) (lf 1810525) (lf 3227975)) (node (lf 10335993998) (lf 98530627489893313900199942) (lf 108807751488355205353373736) (lf 3482023)) (node (lf 58827831877675) (lf 13758980237) (lf 1099011914909499570) (lf 133051108442136)))) (node (node (node (node (lf 1105927) (lf 1876131) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 936862535504150670) (lf 66528440393817)) (node (node (lf 11745222795) (lf 983107) (lf 11745222795) (lf 11745222795)) (lf 6863008549520194945170) (lf 103367511432038939215151126) (lf 3260709)) (node (node (lf 48932092911641) (lf 1015928) (lf 48932092911641) (lf 48932092911641)) (lf 103366643826858) (lf 12986944728738600517664) (lf 3424599)) (node (lf 1482925) (lf 5436416009) (lf 68727060930667) (lf 3391869))) (node (node (node (lf 13356032135) (lf 113261375242286) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 114912858316945) (lf 8255332459)) (node (node (lf 936845489248256140) (lf 15369683030) (lf 936845489248256140) (lf 936845489248256140)) (lf 16443154581) (lf 66526426882121) (lf 3522863)) (node (lf 1794203) (lf 1432179320012849198) (lf 893029) (lf 3514795)) (node (lf 127005338443943) (lf 58829979639883) (lf 7449927727) (lf 100065222246416))) (node (node (node (lf 9597722763) (lf 119858981978166) (lf 9597722763) (lf 9597722763)) (lf 96218677297294) (lf 118211795902611) (lf 14020088513050138345532)) (node (node (lf 12013756563) (lf 827488) (lf 12013756563) (lf 12013756563)) (lf 101167352135846) (lf 51133398278171) (lf 3244349)) (node (lf 14832607373) (lf 1876173) (lf 127558852821190) (lf 3457387)) (node (lf 7046897705) (lf 981897982156300426) (lf 1990771) (lf 100065759117336))) (node (node (node (lf 918828891648401546) (lf 15369453626) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284441139) (lf 7852499029) (lf 3350935)) (node (node (lf 10268893319) (lf 1876088) (lf 10268893319) (lf 10268893319)) (lf 12416524441) (lf 68725987057749) (lf 3162443)) (node (lf 352291) (lf 127007486189767) (lf 59930565173291) (lf 3391859)) (node (lf 90067113590792198824411146) (lf 14832738445) (lf 66528306159669) (lf 11678277678)))) (node (node (node (node (lf 4764852231) (lf 15704809578) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 1712209) (lf 66528306077785)) (node (node (lf 13892706439) (lf 13825212494) (lf 13892706439) (lf 13892706439)) (lf 3825639475) (lf 119311441649815) (lf 3211559)) (node (lf 119309428007049) (lf 1548349) (lf 1859683) (lf 3178841)) (node (lf 1368103) (lf 14564270279) (lf 110016824868412175078228012) (lf 3506557))) (node (node (node (lf 84122371432583) (lf 11677769774) (lf 84122371432583) (lf 84122371432583)) (lf 26941189316623) (lf 114912656949392) (lf 8255266875)) (node (node (lf 1812127763) (lf 133055269191766) (lf 1812127763) (lf 1812127763)) (lf 34638441930791) (lf 66526426865689) (lf 3359031)) (node (lf 14698111115) (lf 12617973936) (lf 1941733) (lf 3309923)) (node (lf 100617059360903) (lf 99739700883462732043010058) (lf 62129856946225) (lf 119856431841296))) (node (node (node (lf 11476787339) (lf 126456051843126) (lf 11476787339) (lf 11476787339)) (lf 62125695688745) (lf 120410953375891) (lf 1007679)) (node (node (lf 10268876947) (lf 917600) (lf 10268876947) (lf 10268876947)) (lf 1515577) (lf 104576584825608357357895706) (lf 3547567)) (node (lf 120958896783500) (lf 47834058006599) (lf 127008761233574) (lf 3244397)) (node (lf 15637749927) (lf 5436448843) (lf 111830139851395719213367346) (lf 117657945423896))) (node (node (node (lf 43433863553039) (lf 133053390143546) (lf 43433863553039) (lf 43433863553039)) (lf 32439284424723) (lf 14295916693) (lf 3547567)) (node (node (lf 118207768879239) (lf 133056342933606) (lf 118207768879239) (lf 118207768879239)) (lf 34638710399019) (lf 121510666338508) (lf 3359055)) (node (lf 1400995) (lf 127008023109831) (lf 109412288176133265261609002) (lf 3539315)) (node (lf 96218878664843) (lf 44535523139655) (lf 134705476960436) (lf 12483584058))))) (node (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (lf 129205167055019) (lf 100949364644900102929465358) (lf 7986896999)) (node (node (lf 113809185431691) (lf 14630469699) (lf 113809185431691) (lf 113809185431691)) (lf 133602945179827) (lf 14832803989) (lf 3375385)) (node (node (lf 12282159239) (lf 15704457322) (lf 12282159239) (lf 12282159239)) (lf 94905178124558541550665770) (lf 6376087631) (lf 3162451)) (node (lf 10773348927599370633250) (lf 1035941177416278150) (lf 129207851638955) (lf 3424633))) (node (node (node (lf 10134560903) (lf 983075) (lf 10134560903) (lf 10134560903)) (lf 12684992683) (lf 53331750412305) (lf 13872496543863466033208)) (node (node (lf 44532435656719) (lf 13825343566) (lf 44532435656719) (lf 44532435656719)) (lf 12685058227) (lf 118211594469526) (lf 3326251)) (node (lf 972878684850651272) (lf 12685107373) (lf 133606435250403) (lf 3490139)) (node (lf 56628540203047) (lf 14027399305) (lf 7584211047) (lf 3473791))) (node (node (node (lf 1138699) (lf 133052584837166) (lf 1138699) (lf 1138699)) (lf 91277957943849737030778894) (lf 50033618214931) (lf 68727329366109)) (node (node (lf 5570453523) (lf 15369715802) (lf 5570453523) (lf 5570453523)) (lf 93696104730989123407757334) (lf 103972048137830297449857048) (lf 3522871)) (node (lf 14698111115) (lf 630857) (lf 57731273252903) (lf 3506535)) (node (lf 8486285992611741450374) (lf 129207314784459) (lf 62129722499121) (lf 9664593936))) (node (node (node (lf 7453250302387237781643) (lf 12214829110) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702701) (lf 1089990970819895442) (lf 909375)) (node (node (lf 1237015) (lf 15704342629) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 120960977617050) (lf 3293509)) (node (lf 1261718) (lf 47834057990151) (lf 66528037642313) (lf 3408241)) (node (lf 15637749897) (lf 14027432139) (lf 134156727894226) (lf 126454038577176)))) (node (node (node (node (lf 1335435) (lf 1335392) (lf 1335435) (lf 1335435)) (lf 8633859947400709554314) (lf 114912858300559) (lf 7986798647)) (node (node (lf 11745239183) (lf 15704342595) (lf 11745239183) (lf 11745239183)) (lf 133603213631667) (lf 48934106488855) (lf 3178789)) (node (node (lf 7896026202252887867526) (lf 1015920) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 103916399648939) (lf 53332555735073) (lf 3342675)) (node (lf 1417385) (lf 7047028807) (lf 129758144315562) (lf 3187075))) (node (node (node (lf 13355835527) (lf 100067235512366) (lf 13355835527) (lf 13355835527)) (lf 15906250925) (lf 53331750363153) (lf 8389615723)) (node (node (lf 97316510998665) (lf 119861129461846) (lf 97316510998665) (lf 97316510998665)) (lf 16443187381) (lf 53332287348809) (lf 3440943)) (node (lf 1269907) (lf 4228341815) (lf 1876069) (lf 3440993)) (node (lf 88859811084653856798556166) (lf 1663051) (lf 7449960527) (lf 9663963152))) (node (node (node (lf 2885902347) (lf 12214362166) (lf 2885902347) (lf 2885902347)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 14020088513050675347548)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 101717107859607) (lf 119311240331416) (lf 3391803)) (node (lf 12684845205) (lf 1745097) (lf 108203214782563847118569510) (lf 3359083)) (node (lf 3825541159) (lf 120410416439435) (lf 13577312605488510795824) (lf 10200834072))) (node (node (node (lf 11611021453) (lf 119859250413626) (lf 11611021453) (lf 11611021453)) (lf 11879653521) (lf 6241820755) (lf 3187075)) (node (node (lf 10268893331) (lf 16241279077) (lf 10268893331) (lf 10268893331)) (lf 12416639129) (lf 53332555817045) (lf 3293511)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 128108407095464) (lf 3506545)) (node (lf 32438747488267) (lf 14832771277) (lf 133605831098546) (lf 10201530392)))) (node (node (node (node (lf 2617319431) (lf 15435874339) (lf 2617319431) (lf 2617319431)) (lf 3288703019) (lf 114363102478478) (lf 66528440393785)) (node (node (lf 13892706443) (lf 1015875) (lf 13892706443) (lf 13892706443)) (lf 8929043885775664726162) (lf 103367511432038939215052822) (lf 3309861)) (node (lf 84628054252200188107210760) (lf 103366643826842) (lf 12986944728738600452128) (lf 3473751)) (node (lf 1876141) (lf 7047159881) (lf 68726792478765) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 117659421818926) (lf 22541666230281) (lf 22541666230281)) (lf 1433647) (lf 114912858284177) (lf 8255332443)) (node (node (lf 936845489248256136) (lf 126458199326806) (lf 936845489248256136) (lf 936845489248256136)) (lf 9002857885867424759956) (lf 66526426882073) (lf 3211569)) (node (lf 12550627475) (lf 1548473) (lf 958565) (lf 3539297)) (node (lf 100616656707719) (lf 50033081278475) (lf 7449731119) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 12214599734) (lf 11476770955) (lf 11476770955)) (lf 1450033) (lf 133605361361107) (lf 1007735)) (node (node (lf 14161240211) (lf 1876064) (lf 14161240211) (lf 14161240211)) (lf 101167352135830) (lf 104576584825608357357961290) (lf 3277117)) (node (lf 103364428988556) (lf 1876181) (lf 127558852821158) (lf 3506539)) (node (lf 7046766601) (lf 1053955576194228362) (lf 64329148555347) (lf 102264782405656))) (node (node (node (lf 1171471) (lf 126456320278586) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 14564368595) (lf 3449251)) (node (node (lf 12282175639) (lf 1876092) (lf 12282175639) (lf 12282175639)) (lf 833265998702641304) (lf 68725987057741) (lf 3244363)) (node (lf 417827) (lf 127008023060679) (lf 61030076801099) (lf 3424627)) (node (lf 90068884478223274941366282) (lf 15906480269) (lf 68727597867093) (lf 12214255651)))) (node (node (node (node (lf 4764917767) (lf 917539) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 53331750412365) (lf 66528306077753)) (node (node (lf 113811198697607) (lf 13825253454) (lf 113811198697607) (lf 113811198697607)) (lf 4094074931) (lf 118211661586583) (lf 3309863)) (node (lf 828746454143238280) (lf 68723570860085) (lf 63229100089443) (lf 3359067)) (node (lf 30239724216359) (lf 15638012103) (lf 110016824881924623227781164) (lf 3359103))) (node (node (node (lf 92919001325703) (lf 15369355310) (lf 92919001325703) (lf 92919001325703)) (lf 91277957943850287122169894) (lf 1728595) (lf 8255135803)) (node (node (lf 3422740499) (lf 14362280022) (lf 3422740499) (lf 3422740499)) (lf 34638441930775) (lf 66526963769417) (lf 3408183)) (node (lf 14698373275) (lf 581699) (lf 2007269) (lf 3342691)) (node (lf 127005875364007) (lf 99740291179273090748661770) (lf 62129856913489) (lf 9664462864))) (node (node (node (lf 13624270987) (lf 128655075131446) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 133605092909203) (lf 974959)) (node (node (lf 12147925139) (lf 16241279072) (lf 12147925139) (lf 12147925139)) (lf 66524279136309) (lf 104576584825607806998102042) (lf 3178821)) (node (lf 990895282450497676) (lf 56630151028807) (lf 1908841) (lf 3309933)) (node (lf 12416589993) (lf 6241755211) (lf 111830139851395719213236274) (lf 119856968712216))) (node (node (node (lf 43433863536651) (lf 12483231802) (lf 43433863536651) (lf 43433863536651)) (lf 63225878470707) (lf 14832836821) (lf 3383707)) (node (node (lf 118209782161559) (lf 15436021862) (lf 118209782161559) (lf 118209782161559)) (lf 34638710399003) (lf 6510338139) (lf 3408207)) (node (lf 1466531) (lf 118211393151111) (lf 109412288176133265261412394) (lf 3309941)) (node (lf 129204361732267) (lf 61028331806795) (lf 8121147507) (lf 1335363))))) (node (node (node (node (node (lf 1204359) (lf 14630469667) (lf 1204359) (lf 1204359)) (lf 129204361715851) (lf 100949364644900102929432590) (lf 7986896983)) (node (node (lf 9731956871) (lf 786499) (lf 9731956871) (lf 9731956871)) (lf 102816485367955) (lf 16443416725) (lf 3522841)) (node (node (lf 14429642887) (lf 15704490090) (lf 14429642887) (lf 14429642887)) (lf 94905178124558541550665754) (lf 6376054863) (lf 3195219)) (node (lf 1384611) (lf 1035945575462789254) (lf 129758144512202) (lf 3449251))) (node (node (node (lf 13355786375) (lf 1335416) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 62127843434513) (lf 13872496543862660726840)) (node (node (lf 44533509398537) (lf 133054732320846) (lf 44533509398537) (lf 44533509398537)) (lf 12148170901) (lf 1777753) (lf 3457325)) (node (lf 1269787) (lf 1548475) (lf 1053968771944571042) (lf 3318163)) (node (lf 56628003266567) (lf 15638143177) (lf 7584211023) (lf 3506559))) (node (node (node (lf 1812062219) (lf 11677925422) (lf 1812062219) (lf 1812062219)) (lf 97318524510375) (lf 63227757748243) (lf 68727329366077)) (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (lf 93696104730988573316399126) (lf 119311441764505) (lf 3211577)) (node (lf 14698373275) (lf 696393) (lf 65427854647335) (lf 3178857)) (node (lf 8486322021408760414342) (lf 120410282221707) (lf 62129454063665) (lf 133050571571216))) (node (node (node (lf 1207006482650996746) (lf 12482797626) (lf 1207006482650996746) (lf 1207006482650996746)) (lf 11879702697) (lf 1089990970954113170) (lf 778303)) (node (node (lf 47832447000599) (lf 15705350250) (lf 47832447000599) (lf 47832447000599)) (lf 11511025036863824265240) (lf 120960977551514) (lf 3342661)) (node (lf 1261710) (lf 56630151012359) (lf 66528037642281) (lf 3441009)) (node (lf 1400875) (lf 14832738507) (lf 134156727894194) (lf 128653061865496)))) (node (node (node (node (lf 1335443) (lf 1876003) (lf 1335443) (lf 1335443)) (lf 8633913990596238000266) (lf 113813078204559) (lf 7986667575)) (node (node (lf 13892722831) (lf 917571) (lf 13892722831) (lf 13892722831)) (lf 133602945163411) (lf 47834326425623) (lf 3195173)) (node (node (lf 1253401) (lf 16241328242) (lf 1253401) (lf 1253401)) (lf 103916399648923) (lf 53332287299617) (lf 3359063)) (node (lf 1482921) (lf 5973352521) (lf 129207784521898) (lf 3219847))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 62127843385361) (lf 8389615707)) (node (node (lf 792713258540826760) (lf 14362083414) (lf 792713258540826760) (lf 792713258540826760)) (lf 12685058197) (lf 66526963769431) (lf 3457327)) (node (lf 1269899) (lf 4228341807) (lf 827491) (lf 3473761)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 7449960495) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 113261912113206) (lf 5033385995) (lf 5033385995)) (lf 96768768688270) (lf 120410953392339) (lf 14020088513050675347516)) (node (node (lf 12013723795) (lf 14630715482) (lf 12013723795) (lf 12013723795)) (lf 100617327796375) (lf 1794139) (lf 3506491)) (node (lf 12684845197) (lf 1876169) (lf 108203214782563297027211302) (lf 3391851)) (node (lf 3825606697) (lf 129206509461643) (lf 13577312605488242360368) (lf 10939990040))) (node (node (node (lf 13758505101) (lf 12483035194) (lf 13758505101) (lf 13758505101)) (lf 797232803100295312) (lf 7852433491) (lf 3293443)) (node (node (lf 100615582834835) (lf 16242221170) (lf 100615582834835) (lf 100615582834835)) (lf 101717107875993) (lf 53332555817037) (lf 3342663)) (node (lf 158331889188880) (lf 98531217821732469624815622) (lf 1925227) (lf 3539313)) (node (lf 58827831894059) (lf 15906513101) (lf 2007157) (lf 10201563160)))) (node (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 114363102445710) (lf 66528440295513)) (node (node (lf 113811198697611) (lf 117661569302606) (lf 113811198697611) (lf 113811198697611)) (lf 8929061900174174208146) (lf 103367511432038389123694614) (lf 3326245)) (node (lf 119307280507017) (lf 103366643761306) (lf 12986944728738332016672) (lf 3490135)) (node (lf 1876149) (lf 99135754527527676485877768) (lf 68727060930637) (lf 3441021))) (node (node (node (lf 40133852274697) (lf 119858445107246) (lf 40133852274697) (lf 40133852274697)) (lf 26941189349415) (lf 114912791199888) (lf 8255332411)) (node (node (lf 936845489248239752) (lf 128657222615126) (lf 936845489248239752) (lf 936845489248239752)) (lf 1499191) (lf 66526963769429) (lf 3326257)) (node (lf 14698111123) (lf 1548465) (lf 1876195) (lf 3162467)) (node (lf 127005875314855) (lf 58829174300683) (lf 62129856946281) (lf 113259361976336))) (node (node (node (lf 13624254603) (lf 12214640694) (lf 13624254603) (lf 13624254603)) (lf 26941189365777) (lf 133604958691475) (lf 1007727)) (node (node (lf 14161436819) (lf 15435874400) (lf 14161436819) (lf 14161436819)) (lf 101167352037526) (lf 104575551798932480008470554) (lf 3326271)) (node (lf 120956615032972) (lf 125358554317000) (lf 1044962122311188646) (lf 3539307)) (node (lf 11879653543) (lf 1053962173263995018) (lf 64329148424243) (lf 10201096216))) (node (node (node (lf 43431850270731) (lf 128655343566906) (lf 43431850270731) (lf 43431850270731)) (lf 63225878454323) (lf 14832804051) (lf 3482023)) (node (node (lf 14429659287) (lf 128658296356966) (lf 14429659287) (lf 14429659287)) (lf 1531963) (lf 14832853205) (lf 3293515)) (node (lf 811043) (lf 118210990497927) (lf 58830516477995) (lf 3473779)) (node (lf 90068884532266470469812234) (lf 8707854109071898132620) (lf 68727597867061) (lf 12215148598)))) (node (node (node (node (lf 4765048839) (lf 1335408) (lf 4765048839) (lf 4765048839)) (lf 7315365933) (lf 62127843434573) (lf 66527500640313)) (node (node (lf 13892968591) (lf 15369617486) (lf 13892968591) (lf 13892968591)) (lf 4094107701) (lf 118761685926086) (lf 3326247)) (node (lf 972861642219094152) (lf 68723570860077) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 56628003282983) (lf 13490512009) (lf 130307900154029) (lf 3383707))) (node (node (node (lf 92919001391241) (lf 126455514972206) (lf 92919001391241) (lf 92919001391241)) (lf 91277957880799342247591950) (lf 50033618231379) (lf 68727732084845)) (node (node (lf 5570224147) (lf 14362312790) (lf 5570224147) (lf 5570224147)) (lf 34638307581975) (lf 53332287234073) (lf 3424567)) (node (lf 12550627475) (lf 614467) (lf 1892455) (lf 3359079)) (node (lf 127005338427527) (lf 99740291233316286277107722) (lf 62129856913457) (lf 15369109520))) (node (node (node (lf 11476885643) (lf 12214730806) (lf 11476885643) (lf 11476885643)) (lf 62125695672337) (lf 133605361344659) (lf 974943)) (node (node (lf 12147957909) (lf 983136) (lf 12147957909) (lf 12147957909)) (lf 66524279136297) (lf 120410684874907) (lf 3195205)) (node (lf 120958896734348) (lf 56630687899719) (lf 66528037642343) (lf 3342701)) (node (lf 15637815465) (lf 7315497035) (lf 111830139851395168316571698) (lf 10201333784))) (node (node (node (lf 43433863536647) (lf 12483264570) (lf 43433863536647) (lf 43433863536647)) (lf 92487031319405306755432466) (lf 16443449557) (lf 3490055)) (node (node (lf 12282159251) (lf 15436054630) (lf 12282159251) (lf 12282159251)) (lf 33539064487963) (lf 6510338135) (lf 3440975)) (node (lf 1859747) (lf 127007486173319) (lf 109412288176132714901618730) (lf 3252619)) (node (lf 102815948431499) (lf 61028331806791) (lf 8121147495) (lf 13825064995))))) (node (node (node (node (node (lf 1335431) (lf 14631067738) (lf 1335431) (lf 1335431)) (lf 129205167022219) (lf 100949364644899552838074382) (lf 7986896951)) (node (node (lf 96216999387271) (lf 1876035) (lf 96216999387271) (lf 96216999387271)) (lf 133603213615283) (lf 9003002018649834406036) (lf 3211553)) (node (node (lf 14429905047) (lf 16241279088) (lf 14429905047) (lf 14429905047)) (lf 94905178124558541550600218) (lf 53332555800657) (lf 3277139)) (node (lf 1417379) (lf 1646665) (lf 129758144512170) (lf 3473785))) (node (node (node (lf 10134610055) (lf 1015843) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 62128917192781) (lf 13872496542763149099064)) (node (node (lf 44533509529617) (lf 13825409102) (lf 44533509529617) (lf 44533509529617)) (lf 16443154611) (lf 53332287348821) (lf 3359023)) (node (lf 50031738707987) (lf 1548469) (lf 1089997568963535010) (lf 3375457)) (node (lf 56628540137479) (lf 14564270217) (lf 7584210991) (lf 3539327))) (node (node (node (lf 2885804043) (lf 11677958190) (lf 2885804043) (lf 2885804043)) (lf 97318524477583) (lf 102157552558725185994768402) (lf 68727329235005)) (node (node (lf 10403094675) (lf 128657491050586) (lf 10403094675) (lf 10403094675)) (lf 101717107957927) (lf 119311441666201) (lf 3309881)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 108203214782563847118798918) (lf 3309929)) (node (lf 1384489) (lf 129206375243915) (lf 13577312605488510992464) (lf 9664659472))) (node (node (node (lf 9731940491) (lf 113262180548666) (lf 9731940491) (lf 9731940491)) (lf 11879702673) (lf 1744981) (lf 14093861976347205419070)) (node (node (lf 47832446984211) (lf 917605) (lf 47832446984211) (lf 47832446984211)) (lf 12416639157) (lf 120410617757850) (lf 3211591)) (node (lf 1228942) (lf 56630687883271) (lf 108807751456828358694338600) (lf 3457393)) (node (lf 32438747504683) (lf 15906480331) (lf 134156727763122) (lf 10201464856)))) (node (node (node (node (lf 89070240874630) (lf 1335397) (lf 89070240874630) (lf 89070240874630)) (lf 8633913991695749628042) (lf 114363102478534) (lf 66528440393833)) (node (node (lf 113811198713999) (lf 16241279043) (lf 113811198713999) (lf 113811198713999)) (lf 133603213598867) (lf 103367511432038939215151174) (lf 3227941)) (node (node (lf 31338296188951) (lf 16241361010) (lf 31338296188951) (lf 31338296188951)) (lf 102816351084699) (lf 12986944728738600517712) (lf 3408215)) (node (lf 1876137) (lf 7047094345) (lf 1941613) (lf 3375485))) (node (node (node (lf 13355901063) (lf 11677491246) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 62128917192721) (lf 8389615675)) (node (node (lf 936828446616682632) (lf 14362124374) (lf 936828446616682632) (lf 936828446616682632)) (lf 16443220149) (lf 53332287348761) (lf 3506479)) (node (lf 1532059) (lf 4228309039) (lf 860261) (lf 3490145)) (node (lf 100617059377319) (lf 58829174317131) (lf 7449927759) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 117659958689846) (lf 5033517067) (lf 5033517067)) (lf 96768768655502) (lf 133605092925651) (lf 14020088513050675216444)) (node (node (lf 14161207443) (lf 14630748250) (lf 14161207443) (lf 14161207443)) (lf 828762948696850582) (lf 51133398278219) (lf 3522875)) (node (lf 12684796045) (lf 1745101) (lf 127008828350631) (lf 3441003)) (node (lf 7046832169) (lf 129207314768011) (lf 13577312604388730732592) (lf 95667712540696))) (node (node (node (lf 13758734477) (lf 12483076154) (lf 13758734477) (lf 13758734477)) (lf 1466419) (lf 7852466261) (lf 3326211)) (node (node (lf 118207768879251) (lf 983141) (lf 118207768879251) (lf 118207768879251)) (lf 12416622745) (lf 68725987057755) (lf 3424585)) (node (lf 319523) (lf 118211393167559) (lf 59930565173323) (lf 3359091)) (node (lf 58827831861259) (lf 15906611405) (lf 68727597867123) (lf 11677319203)))) (node (node (node (node (lf 2617368583) (lf 15704342563) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 113813011087502) (lf 66528440295481)) (node (node (lf 11745222791) (lf 119860592590926) (lf 11745222791) (lf 11745222791)) (lf 1482805) (lf 119311441748119) (lf 3162407)) (node (lf 101715094446217) (lf 102816283967642) (lf 12986944727638820388896) (lf 3539287)) (node (lf 1026919682631073954) (lf 14027399367) (lf 68727060930605) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 11677728814) (lf 40134926082057) (lf 40134926082057)) (lf 26941189349391) (lf 114912791167120) (lf 8255266907)) (node (node (lf 1204243) (lf 14362214486) (lf 1204243) (lf 1204243)) (lf 34638441930803) (lf 53332287332377) (lf 3326259)) (node (lf 12550627467) (lf 1515697) (lf 1908965) (lf 3195235)) (node (lf 127004935774343) (lf 58829979607051) (lf 62129856946257) (lf 117657408552976))) (node (node (node (lf 10403045515) (lf 15369420854) (lf 10403045515) (lf 10403045515)) (lf 62125695688749) (lf 133605361377491) (lf 1007711)) (node (node (lf 7748434236364146507923) (lf 15704342624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617260679318) (lf 104576584825608357357961242) (lf 3350935)) (node (lf 120958896783508) (lf 1630279) (lf 127558852591782) (lf 3178861)) (node (lf 12416524455) (lf 1679437) (lf 111830139851395719213367378) (lf 113259898847256))) (node (node (node (lf 43431850270727) (lf 12483166266) (lf 43431850270727) (lf 43431850270727)) (lf 63225475784723) (lf 16443416787) (lf 3514795)) (node (node (lf 100615582834823) (lf 15435956326) (lf 100615582834823) (lf 100615582834823)) (lf 34638710399027) (lf 14832853197) (lf 3342667)) (node (lf 1368227) (lf 127007083520135) (lf 109412288176133265261609034) (lf 3506547)) (node (lf 102816082665643) (lf 1695823) (lf 112434676543674628493180980) (lf 12482723875)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16241279011) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 90673421238059478307651596) (lf 53331750412361) (lf 13872496543863466164312)) (node (node (lf 7600842263877932630150) (lf 126457662455886) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7852204085) (lf 118761685926038) (lf 3162411)) (node (lf 972878684850667668) (lf 1423171021246464044) (lf 106994141352965631956762658) (lf 3440987)) (node (lf 56628540153895) (lf 14564335817) (lf 130307430383788) (lf 3408255))) (node (node (node (lf 900812294115631238) (lf 128654538260526) (lf 900812294115631238) (lf 900812294115631238)) (lf 91277957943850287122169870) (lf 63227623530515) (lf 68727732084829)) (node (node (lf 3422773267) (lf 14630518874) (lf 3422773267) (lf 3422773267)) (lf 93696104730989123407855654) (lf 66526963769369) (lf 3473719)) (node (lf 14698111123) (lf 680003) (lf 61029942616103) (lf 3424615)) (node (lf 127005875298439) (lf 120410416455883) (lf 62129722695761) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 133053121708086) (lf 13624369291) (lf 13624369291)) (lf 62125695639569) (lf 981902380739747986) (lf 974911)) (node (node (lf 14295441557) (lf 1015904) (lf 14295441557) (lf 14295441557)) (lf 66524279136281) (lf 120960977617098) (lf 3227973)) (node (lf 10403111055) (lf 56629748359175) (lf 62129454243913) (lf 3285391)) (node (lf 12416524425) (lf 6241787981) (lf 134706483716275) (lf 10201374744))) (node (node (node (lf 9731956875) (lf 13825065027) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 14564368533) (lf 3522823)) (node (node (lf 14429642899) (lf 15704391786) (lf 14429642899) (lf 14429642899)) (lf 33539064422427) (lf 6510338127) (lf 3457359)) (node (lf 335907) (lf 127008023044231) (lf 130307900334283) (lf 3375481)) (node (lf 129205167038635) (lf 61028197556295) (lf 8121147479) (lf 13825761358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20da489c4570939 0x100248ac7bb04b6 0x245e21085a509fe 0x24662d185a5113d) (w 0x246e19d83410a8d 0x24760b781750a91 0x104a48fc39f06a9 0x151a490c417072e)) (q (w 0x169c41e49238bfa 0x16c4420492591ee 0x1cf2492c9250b46 0x1e1435549278f3a) (w 0x2372495c73f1253 0x1f8a496c8d50aba 0x12fc3f3492f897e 0x104a498c90911b2))) (q (q (w 0x2352499c08f0862 0x1e0a497c8fb125e 0x1e143b249358f0a 0x148c2a849378f06) (w 0x131e26383549273 0x1caa353c79d0d4d 0x145449dc7830f0a 0x187a49fc623127b)) (q (w 0x199a4a0c55d0bfa 0x1dfa4a1c67b0f36 0x1e7439349458f3a 0x25263ce879a928f) (w 0x14544a5c6670e4e 0x253e493877e929b 0x168c2ae89410a8e 0x1e7436449518bfa)))) (q (q (q (w 0x23dc21787be8d93 0x255633a874092a7 0x25243bf49578a9a 0x1ae24acc6671293) (w 0xafc310895b928a 0x257e1e484de92bb 0x10524b0c1d90ad5 0xf8c48f4963804e)) (q (w 0x1d824b3c41512cb 0x25ae3cd89698f3a 0x10ce218843306a9 0x25b6076828d05a5) (w 0xe124b7c6770f11 0x1d624b8c4171242 0xd1c2cc86df0efa 0x25ce10182508b33))) (q (q (w 0xb4a4bac1a30475 0x6e416a49778516 0x1a9c3b0497981ee 0x25f63d2866692f7) (w 0x5924bfc357082d 0x260e0b389818196 0x2616217816b0a29 0x21aa4c3c0f90941)) (q (w 0x22ca4c4c6370c72 0x23da4c5c5fd0bfe 0x22aa4c6c5a10b52 0x22ea4c7c4fb09fa) (w 0x26464c588fb0c12 0x22fa4c9c13f09c5 0x263e4c788ad0a02 0x265642285ff1065))))) (q (q (q (q (w 0x265e2ff860d10c1 0x265c45d8601109d 0x259e4b384169333 0x266e2fe860110b1) (w 0x266c430860b11f5 0x105c02b84e49337 0x7b411f499d8796 0x26860de8556933f)) (q (w 0x268e0bd828f001d 0x17e24d2c10702d1 0xc6c32642ab8556 0x15942e449a78bea) (w 0x25a439e49a984b2 0x26b615082909357 0x154a4d7c47312c9 0xbbc0cb49b18376))) (q (q (w 0x1e443c987289367 0x26de07a8162936b 0x20ca4dcc0f502cd 0x3d442749bb936e) (w 0x5924dec16301e6 0x200c00749bf813a 0x20ac04e884c9383 0x2716048800e9387)) (q (w 0x211a4e3c82b0fea 0x1e3a4e2c829138a 0x1cc439749c98cf6 0x1bfe3b486fe9397) (w 0x1c024e6c3010589 0x273e35787018e62 0x3a4e8c6730d79 0x3a09ac1350272)))) (q (q (q (w 0x1c6a4e9c133026e 0x275e39389d58f3a 0x2766435862d10f9 0x1b2a4edc6770d99) (w 0x276c39149dd8f26 0x201e403800e93b7 0x3a4efc829001d 0x1fe4007480b9016)) (q (w 0x278633886e48ff3 0x103a4f1c695068e 0x1e8433349e586f2 0x26ce17889b293cf) (w 0x225a263c4c5098d 0x1ab24f4c8070126 0x24c44c49eb8cea 0x24c00749ed9016))) (q (q (w 0x13f4401889513df 0x141445649f193da 0x27c64f889f389fe 0x58c4fac0eb01ea) (w 0x27441b49f782ca 0x27441949f99132 0x27ee4fc84fd112a 0x1ae2408c811001d)) (q (w 0x25bc31146b98f3a 0x27f633b86c092df 0x1c32388c7850e21 0x28063bf89ff8f3a) (w 0x280e45e85ff1221 0x281645386011099 0x1e8a503c7f5001d 0x199c3568a098ed2)))))) (q (q (q (q (q (w 0x1ac2505c2410d5b 0x25bc38a46b18cf2 0x283638886fc92df 0x2182507c1bb05ad) (w 0x2846429884f095a 0x1e42509c9ff0e4d 0x17fc46e4a158f26 0x1cbc2894a17915a)) (q (w 0x24c0b246778cee 0x211c13181969433 0x93250dc8f31052 0x18a43274a1d813a) (w 0x286c1328846943f 0x22c440181969437 0x288636d83469007 0x20a64798829032d))) (q (q (w 0x19c60c186710d29 0x59234ac09504a1 0x3ac0b14a238122 0x1792513c13d144b) (w 0xc42514c5350a76 0x127a515c31300ba 0x2444184a2d88b2 0x5ec16b4a2f8126)) (q (w 0x2440b44a3182ee 0x28d604e81689467 0x28de429860111b9 0x1aea51cc0d1001d) (w 0x148c2c349dd93ba 0x1f3c04e87d69477 0x28fe09f8162947b 0x1c9c520c79d0df1)))) (q (q (q (w 0x1c763c9871c9487 0x148c2f54a458e1e 0x19cc39f854a948f 0x152c4aa87128ce7) (w 0x25420a4a498926 0x1af649486bc9497 0x262443a863b118d 0x26263c286fc9253)) (q (w 0x155a526c3cb09bd 0x6ec1284a4f8376 0x294e22088c494a3 0x3a52ac55d0a95) (w 0x28c40074a578fe2 0x1ffe3ff800e9463 0x178a52cc51b11ad 0x162252dc5350a76))) (q (q (w 0x16261e081fb0b3a 0x23fa0e1c1770385 0x1e9252ec5a90b46 0x9fc1884a5f8e62) (w 0xa241694a618642 0xf8c21c4a6381da 0x299620a8417073e 0x2102533c6750ecd)) (q (w 0x20fa534c8ff0b5a 0x29a653485a70b42 0x29ae41984ad1089 0x29b641b85ad11ad) (w 0x29be29c83ed0b3d 0x29c61a5834f0871 0x1892539c79d0e95 0x29de2e38a75926e))))) (q (q (q (q (w 0xbca53cc37d0829 0x59253dc18b0322 0x1e143b94a7d8262 0x29fe1f183d48ee7) (w 0x1dba540c9690e95 0xf941e94a838f3a 0x3a542c4e309ce 0x29cc3c74a878132)) (q (w 0x2a2e54187609513 0x2a363b887930d75 0x145a4e4c9c90edd 0x4ac0b14a8f9276) (w 0x1892549c0ff1523 0x2a042bd4a958efe 0x3fc0074a818b96 0x28543c04a97820a))) (q (q (w 0x2a6e07f8a3e9533 0x2a7644c8503117d 0x1a2c54fc78b0cd1 0x188a550c1830002) (w 0x3340b14aa3897e 0x5ec1518293154b 0x1dc63c98770954f 0x1dfa554c0ff02c5)) (q (w 0xb02555c5d91506 0x199432b85d9151a 0x2ab60718162951b 0x58a557c1ed0485) (w 0x2ace09f8ab181fa 0x23744fb82df0fb9 0xfe1d3803e93ef 0x21d3c02702c5)))) (q (q (q (w 0x3a334c66b0cd2 0x15e2335c10301fa 0x1d8a3a5c67b0e96 0xbc20a4ab5942a) (w 0x2ae62f785da956f 0x189255dc13f1015 0x83255ec2c312b6 0x1e4c3544abf8442)) (q (w 0x2112365c6cb1583 0x2292561c87b03da 0x2132562c8db09fe 0x229a563c85309fe) (w 0x237a564c8dd09fe 0x225a565c8a909fe 0x2a7654e84fb09fe 0x199432b827b0611))) (q (q (w 0x19e633c86ce959b 0x59a367c2df0c45 0xb7c5514acf820a 0x2b4606781629547) (w 0x2a3e25f8a8f1545 0x1532569c0e302d1 0x14d42934ad58346 0x2640b3452782fa)) (q (w 0x19d633a86be95af 0x9bc13d831710d9 0x17402f858c8d7f 0x2b6e1e4841695b3) (w 0x2b7602c805b0b19 0x225256fcad109cd 0xf24570c89909fa 0x1892571c9f3131e))))))) (q (q (q (q (q (q (w 0x173228bc5171276 0x2b96330842f04b6 0x2a724b4c9690df1 0x10bc2e64ae78262) (w 0x29d653a85cc95d3 0x1772575c073047d 0x1640b24aed84f6 0x4d42734aef80ba)) (q (w 0x2b864f98ae095e3 0x2bce0a3845909cd 0x60c381878b0d15 0x1d463b4875095eb) (w 0x8a611182290499 0x1d0257bc1d50499 0x7b42bd46758cea 0x2bee3c9874c95f3))) (q (q (w 0x2bf640584ff0ffd 0x138a57fc02d02cd 0x3ac0074b018262 0x19e41814b0381e2) (w 0x25ee4bd823e960b 0x2a1a3a6cac10e99 0x1fd63fa8ac70126 0x27a2543c145062d)) (q (w 0xfdc04c89ed09f6 0x13ec43649e9953a 0x27b609f813d10d6 0x2b0646a84fb1189) (w 0x1c0a583c12502c5 0x2c2636d87038f16 0x145e217855d0a2d 0x1b6c378c78b0de1)))) (q (q (q (w 0x22a2585c3470772 0x27452b4b0d8bde 0x16443284b0f8132 0x2c4e4ff87609623) (w 0x5a258ac0cf1325 0x115c2734b17805a 0x2c6e2c885ca9633 0x152a58ec7850e7d)) (q (w 0xde420b492b9256 0x2c8602e8164963f 0x11ec1aa4b23849a 0x2c9e04e8412964b) (w 0x128a4a2c9450df1 0x1af411d4b2986f6 0x19ec3b785d68d7b 0x2cae3c9870e8edf))) (q (q (w 0xb0a596c4b30c45 0x94233ac54b0cea 0x1d442bd4b2f840a 0x2cce0e085529663) (w 0x105a59ac13102c5 0x75c0e14b37813a 0x34459cc2d705a6 0x2cf607e81631677)) (q (w 0x19423e6c7cd001d 0x1b6a33dc67b0f1e 0x2a7e1a38001153e 0x2a8613882791541) (w 0x59259fc2af0bf1 0x6140074b41825a 0x2d0e03f8164830b 0x2b325a2c28b05ad))))) (q (q (q (q (w 0xa2c18b46cb8d96 0x278e4f18182959b 0x20ca5a3c5f50be6 0xb125a4c8310a0a) (w 0x197433086650d7a 0x140441a46bd8346 0x14d42924b4b9066 0x228427f88d68a4b)) (q (w 0x20c427f8836969b 0x2d462178514969f 0x1daa5a9c09302cd 0x131c4c34b558e62) (w 0x2d6624085e296af 0x127a5adc45309c6 0x17e25aec4a30732 0x2d7e2f3849f08fa))) (q (q (w 0x2d8627383e509c5 0x17aa551c6011545 0x153c2934b638516 0x2d9e14082d296cb) (w 0x252633389490c45 0x14425b4c5fb0bde 0x1c743cf4b6b9296 0x13bc5b6c66709a6)) (q (w 0xb8c0894b6f89f6 0xecc54f40338066 0xe5c2ab4b71875a 0x17c1e94b738742) (w 0xc4a5bac4e309be 0x19ec38d4b77828a 0x290c287467b89a6 0x2de62d284210806)))) (q (q (q (w 0x18ac2d085910aed 0x941ce804096f7 0x124c5098514804b 0x110c21e8a9e96fb) (w 0xa9c157831096ff 0x12fc49e86249703 0x84020493d8aba 0x128a5c1c0b50162)) (q (w 0x13bc26c4b8586f2 0x2bdc1284b878c5a 0x17c02b841295ef 0x135c4eb85109713) (w 0x19bc36b86f69717 0x59a37bc0010776 0x2d543974b8d811a 0x2c0c02f897096ab))) (q (q (w 0x2345c6816501e2 0x2e4614585e4971f 0x2e4e2af84290b8d 0x20d25cac0f51719) (w 0x18a4316884308ae 0x2e6603f8160972f 0x171a4fec9fd0e29 0x81c5664b9b8842)) (q (w 0x2e7620f8514959b 0x2e7e39c85210a8d 0x297e3338a5f0e29 0xb525d0c79f0ccd) (w 0x2daa0d9c1b305da 0x1e4c3cf42ed89de 0x2e963338ba38f22 0x18b42778ba78c96)))))) (q (q (q (q (q (w 0xd1a5d4c5ed108e 0x47c3e746e58dca 0x124c16c810f821e 0x1ca438786230a22) (w 0x192c3c887930f02 0x11f4242884709de 0x2cac2494bab8bda 0x2eac32580e30f22)) (q (w 0x2ea4423865909de 0xaf42494b2b8bda 0x1e743a1870d0a9a 0xaf639787270e62) (w 0x15ac2a880310aa5 0xd3c291859f0316 0x11f4083849e9753 0x2ebe0838166975b))) (q (q (w 0x28243a04bb18126 0x24942ae89230cce 0x2ec40074a099082 0x1fc45d685e7051a) (w 0xbb631682ec975b 0x2a8c5d8c0f50f9d 0x192c3c887930f02 0x17b4415858f09de)) (q (w 0x127c41b88470c5a 0x253c3124bb388fa 0x2104492855d1246 0x128c1ab8bb5907a) (w 0xb7c41e860b176f 0x2eee04984169773 0x2ee40668499001e 0x1fc425284c50f9e)))) (q (q (q (w 0x178c28c85e71056 0xb7c5da44999766 0x20ac30580f50f9e 0x127c24e8357107a) (w 0x2ec625f8bb09773 0x146424c849f1772 0x2eb44228bb30bc6 0x192a24cc837106a)) (q (w 0x18b4277850f136a 0x10e24dac5ed108e 0x28bc0074bad811a 0x2eb25d9c7f1019a) (w 0xe142078417069e 0x108453b44998932 0x21042fe85af0aba 0x1f3c2c7882b05be))) (q (q (w 0x131441b8845020e 0x20f4251849d094a 0x1e6c4a3850e94ef 0x171c4d58546928f) (w 0x2ee62d7855d0842 0x210238ac7310e29 0x18241b08bbd9772 0x2e8c3284bbf8b1e)) (q (w 0x14645df4ba38cce 0xd842d78b2b0bc6 0x2f062c785030c12 0x2f025e1c2071345) (w 0x2f16422883314d6 0xc245e3c6790f4d 0x2f1441b4bc98cce 0x1264418838314ee))))) (q (q (q (q (w 0x4d224cc83d106a 0x2bc424c41358fe2 0xf3400744998fe2 0x127424f8383019a) (w 0x150c24682c494ef 0x134c4158bab0656 0xa34066882d0c3e 0x268c3c086bb0e36)) (q (w 0xf343c9879d001e 0x192c41887910f1e 0x163c3f884ef1782 0x17ac13785ed0756) (w 0x211c31688450bfa 0x20f441b857f0bc6 0x29ac41b448d906a 0x20cc5a5848d0a87))) (q (q (w 0xf3c51c84e2891b 0x11f42408a77091a 0x15fc3f885e30bd6 0x24dc2e3448d8932) (w 0x2104492855d1282 0x16c0b24499907a 0x1b0e36c86c28d77 0x24de33382c10f4e)) (q (w 0x2f160728bab85be 0x2ef25e5c5fd1089 0x20dc2f188450a32 0x2ca41ab847d1062) (w 0x163c08484a3093e 0xbc24f4bbd9796 0x4145db4bcd893a 0x2f2c5de882b05be)))) (q (q (q (w 0x211426287cf107a 0x2f3423e85e30a32 0x103a5dbcbcd094a 0x26d441883570832) (w 0x18242c78bc11656 0x2c3c0b349b5908a 0x2cae00280030206 0x2cac4188bc11089)) (q (w 0x2edc419883d106e 0x103a595c835091a 0x105a5dec4130056 0x199c15e8357161e) (w 0x143c39787310f4a 0x140018bbd0832 0x2efc4224bc18c12 0x178c28c8bc11062))) (q (q (w 0x20ac31684ef136a 0x20cc5a58b2b106e 0x20f42468835176e 0x12345db8a6a936b) (w 0x105a4dac9b5106e 0x2cae594837b004e 0x26d642389251369 0x1e045a5c9411081)) (q (w 0x13bc32587910f26 0x211c31688450bda 0x150c41e8837176f 0x15fc2f1847d179a) (w 0x12342c78835136a 0x26d427a84de936b 0x21042108498977f 0x163c2f6884514d6)))))))) (q (q (q (q (q (q (q (w 0x20c423e8bcd106e 0x2efc2bf83c90bc6 0x143a246c48d136a 0x15fe2e3849996aa) (w 0x59a4dac3250621 0x1ebc0448415005e 0x2efe4208419085e 0x171a5e0c30f0411)) (q (w 0x2f2e210891712d2 0x21025e7c2270b3d 0x1e443c986fb122e 0x18b42c784ef0c96) (w 0x2f3c2c683ab106e 0x12741ab83791062 0x11f42f6883b069e 0x123429185e3108e))) (q (q (w 0xf34146800e979f 0x15442a983810382 0x62c113856b0b1a 0x20d45e7859f0a46) (w 0x1fc441d8ba9069e 0x2f3e24685230bd6 0x2d6c26f805f1471 0x178c2f58481179e)) (q (w 0x1fc424685231752 0xe0c24e448d9076 0xa9c2fc4a39979a 0x20ec5d4c5e30bd6) (w 0x2f4604687ae979f 0x2f562878bd3885e 0x1e743b08bd30b8d 0x21142ae89230e7a)))) (q (q (q (w 0x2104207841306ae 0x12725e9c83d124a 0x2ee42bf8357094a 0x10844228bd78aba) (w 0x24944208bd31062 0x2f4e41e882b0c16 0x2f662078bbd0709 0x2f6e1b08bb91089)) (q (w 0x2f4c4198bd91062 0x20f4420882b0c16 0x104c5de89ee97a7 0xbc16a49ef8fe2) (w 0x21142fe8bd697bb 0x20c421084fb107a 0x20cc3048bda97af 0xa344f7883117ae))) (q (q (w 0x249441e884117a6 0x2f4e28c84ef09f6 0xcac4168b810bf1 0x20ec415860b0cce) (w 0x2f6e08089ee97af 0x2f6c24f84a517a9 0x2f5627d841317b2 0x10842e3855d1089)) (q (w 0x1d8c5eb8bd51062 0x1e443c9879f0e52 0x2f4c2f385ed0c96 0xf9c2c78bcf0b02) (w 0x249441e884107da 0x211c27784fb0c5a 0x160641d848d06aa 0x70a3b1c9591281))))) (q (q (q (q (w 0xb44169879f805a 0xb4c0c6879e979f 0x160441b479f85a2 0x2f0602e8bc08b03) (w 0xf9c2c084df1069 0x20ec246835507de 0x29ac210857e8b03 0x148c5d44bd389de)) (q (w 0x20ec246858117ab 0x2f6422d89ee891b 0x26ea2c0c48d07da 0x1f3c39084d7024a) (w 0x12243b384bf0ed2 0x10845e985c70afe 0x10ec2c785811062 0x21142ae84fb091a))) (q (q (w 0x211c277862d107a 0x16064208837124a 0xd842e38b13091d 0x38c08749ef8842) (w 0x124428a82d9021f 0x1e1c389872d0c4a 0x2c4e2e387670ed2 0x27bc4188bd90832)) (q (w 0x11e4239883314d6 0x15742c08355089e 0x210449288450bfa 0x123421d858f1076) (w 0x160641b84fb107a 0x2f4e18c812502ad 0x20c42778bbf0afd 0x2494304855d13de)))) (q (q (q (w 0x163c41e84fb1082 0x2ed414f85f6977f 0x1dec1ab852112a2 0x22439284150e72) (w 0x109c1a387af0dc6 0x20bc20c8429085e 0x210441e88390fde 0xf340078bbf1626)) (q (w 0x29ac2ae89ef1062 0x1fc44208925108a 0x10ec2c7856d0ba2 0x11e422a846709f6) (w 0x113c419860908e6 0x123441d83e706aa 0x119e41b8581107a 0x15744f78bd91061))) (q (q (w 0x2104492884514d6 0x182427e83e707da 0x115c229883306aa 0x20ec41b8467106a) (w 0x20f4246843b0b1e 0x16064b5866688cf 0xd1c39a878b0db5 0x25ae2ae89228db7)) (q (w 0x27be39587110921 0x1392589c2e905a1 0xfbc2ce858d1782 0x148c229835507ce) (w 0x1b7e36f8346977f 0x1ebc5e0c08d0825 0x143c210842f1062 0x192c3c887930e52)))))) (q (q (q (q (q (w 0x13bc31684fb0bda 0xbec3334791908e 0x192c26b882d0c1e 0x1e6438d8bc30ca2) (w 0x1cc43ce837f0f4a 0x156c39787270aa2 0x1694210857f0a1e 0x35422f89e51062)) (q (w 0x211421d87910bca 0x148c2c684fb099a 0xbee42384ef0c5a 0x15ac2a8849b023d) (w 0xaac2fc82b1031a 0x171c55a864a8e37 0x702308c6150c22 0x15442a9828306fe))) (q (q (w 0xa423c8c56b032e 0x2ad60da87939786 0x148c2a8855306fe 0xb543c94bd7831a) (w 0x7642ac849b06fe 0x1e440c689b317ae 0x116c3e7871b0bca 0xbec2528a6b097e)) (q (w 0xf9c1f6859d0b1a 0x163c41d87f106aa 0x21042338523091a 0xf341c042fb908a) (w 0x15442a98031001e 0x62c113856b0b1a 0xa0c1be81c08e37 0x15ac0cb85510aa6)))) (q (q (q (w 0x154c1be8ab48f23 0x1e4e0c685230aa2 0xe024d9c7270a1d 0x154455ac5530062) (w 0x15625edc55b17af 0x3c0db8bdf86fa 0x14c0aa4be1879a 0x15641be800f00ba)) (q (w 0x148c2c6879303b2 0x14e291879117c2 0xd5c3b48713091d 0x7642e385590ece) (w 0x10845eb855b0ad6 0x1c6c02988310b4a 0x20cc4ca8a6b0bca 0x113c23c847708ea))) (q (q (w 0x20ec3f882fb08aa 0x148c246843b0b1e 0x14e27d884108ce 0xbee2a889610ab1) (w 0x3c30f8bbd17b5 0x13942f2805d0bda 0xfbc22e8457177e 0xd541f3858d07da)) (q (w 0x1e743bf852308a6 0x29ac27e848f0e1a 0x20d422b8833132a 0x123421d87f100a6) (w 0x148c17d8357108a 0x14e41b883b08ce 0x59a233c3250629 0x1fc454b448d8056))))) (q (q (q (q (w 0x1d9e07181668e37 0x2e7a3c8c12f02c9 0x2dfc336855f0e4a 0xecc22180150002) (w 0x245c202848f0926 0x1e743a186f90e1a 0x143c39787270e62 0x10841b084fd0c12)) (q (w 0x157e2f6864a8887 0x1c362498a130a1d 0x179c5af82b101ad 0x2f0c4e98a97001e) (w 0x1fc4195882d040e 0x3d426540d79076 0x248c1ab849d0946 0x199c3d087850e7e))) (q (q (w 0x2cac42285fd01ae 0xf042c285190b16 0x35e029883b06aa 0x127425180fb0995) (w 0x1e4e21787ae8563 0x1294265850f172a 0x1e743938107093e 0xac41ab89230e7a)) (q (w 0x18b427780d71056 0x20dc422855d09f6 0xd541e085850a32 0x17e206bc0531076) (w 0x34410485e70322 0x2d8402e800f028e 0x2cac2c580d7106a 0xd5402987f10782)))) (q (q (q (w 0x1b8c1a340d79076 0x248c392835b0563 0x178c0c185190d26 0x17b42f985f5039a) (w 0x1dac4a086250b9a 0x1cbc39887890e86 0x17f42bf850f0b2e 0x137a371c4210aba)) (q (w 0x13a427788350786 0x2d3c51c84a50dc6 0x20bc41b80d71062 0xf5c41e88390fde) (w 0x2494420883b06aa 0x14642f140d7908a 0xd1c4f0869c8f43 0xd9c15c81cb0352))) (q (q (w 0x248c2a485f306ba 0x1d0c4a086250cce 0x1cbc39887890f4a 0xf045ec84190a1e) (w 0x29ac27786e31062 0xf5c41c87ef105e 0x20f4422855d0bfa 0x20dc31688330a02)) (q (w 0x1464420892506aa 0xae606b883b1752 0x20c45a48a6b0dc5 0x13a41f58bd9106e) (w 0xae441a83c309be 0x20e43f7882f01ae 0x20ec1aa83d7107a 0x35e42289251082))))))) (q (q (q (q (q (q (w 0x211a15cc48d0705 0x86c2cc40d781ae 0x166649d861e891b 0x199a3d2c6430a1d) (w 0x2c241a34947928e 0x1c8e398872292c3 0x199a4e9c14909cd 0x29dc2c249e1978e)) (q (w 0x24943b14b09979a 0x165422147639082 0x2822221c5af09de 0x1d8a504c83d0bfa) (w 0x25023b1c83d0bfa 0x15fa4a2c917128a 0x2f4420a4b498b2a 0x2d7e2878419085e))) (q (q (w 0xd5c3cd879d0e4e 0x21044928a090cce 0x13bc316883d0bfa 0x29ac2218bb88f37) (w 0x17f441c87ef105e 0x2e564198361108a 0x21025cfc32b1059 0x20f42e88837172a)) (q (w 0x5940138bb2972b 0x124a5d9c12f02c6 0x1c9c3898511021e 0x1cf43a0879d0ed2) (w 0x17f45da892305b2 0x20f4420855d124a 0x2f645d68416821f 0x2c3c3358166975b)))) (q (q (q (w 0x43c1ab8bad079a 0x20b4195882b051a 0xd3c3f884831766 0x43e41b88311066) (w 0x10bc0718b8d0f5d 0x1c9c389850f0926 0x1cf43a0879d0ed2 0x157449285fd1246)) (q (w 0xa42335c83d1082 0x59c0b28103025e 0x2eb41e6800f161e 0x324152866b06ae) (w 0x1fc43cd810f090e 0x29ac27780d7069e 0x15b45ca8831106e 0x20cc2f385e30a32))) (q (q (w 0x10645ec410f908a 0x43e0878846854b 0x161c2c2806107a1 0x20c42218840890f) (w 0x15b441c87ef105e 0x2e1c5e9864e8887 0x13bc316871f0f2a 0x1e143c18b4a8e83)) (q (w 0x143c1d582a48f07 0x1e0c277872b0e82 0x20dc5358bb70886 0x17b42428481108e) (w 0x211406b85d1021e 0x58a087c833107a 0x2c3c58182a581a2 0x2e3c1ab8a650126))))) (q (q (q (q (w 0x132425287f10cd6 0x2e54418883709de 0x110e42288330ada 0x211a242c9e10609) (w 0x178c2f385190886 0x43e06b810f08fa 0x25aa221c5df1611 0x132641e8841124a)) (q (w 0x143c39787310e86 0x106407a87cf097e 0x3c2c580590826 0x2f34066835714ee) (w 0x1fc451c849f093a 0x146441b884500a6 0x2d222efc5e70bc6 0x1b8e2ae86e30842))) (q (q (w 0x3c0968b990f5d 0x41c3938b29130a 0x1cf4415879d051a 0x1fc45da84c905be) (w 0x1cbe420883d0bfa 0x128c54b83cd1775 0x20c43f8872f06ae 0x20bc42089250dc6)) (q (w 0x20f442288390fde 0x131c3e7883709de 0x179c28c85df094a 0x35c1a7883b0bc6) (w 0x177e087883709de 0x20f44208bb112a1 0x12742f583570a32 0x17b423e8443093e)))) (q (q (q (w 0x14c3f888370bbe 0x211c087884501ae 0x2ee43218950821f 0x110e2fe83610dc6) (w 0x13a433583571759 0x110c418895f0792 0xd3c41c87ef105e 0x29ac2f18519107a)) (q (w 0x43c41a8833106e 0x249442080d7108a 0x25144204443908e 0x20c41b0883714d6) (w 0x120426f895f0756 0x211406b84430bda 0x20cc0878835107a 0x245c4c4873e8887))) (q (q (w 0x28e22efc8410992 0x414251466b92be 0x3442ef800f06ae 0x137c27183ab079e) (w 0x1fc44188a3908f6 0x20d42218837108a 0x14642f380d7021e 0x2cac57846e38bc6)) (q (w 0x1fc4371872f8792 0x1b8e221810f106a 0x1b8c23e84810cd5 0x35c08788350886) (w 0x20cc27e883681af 0x13ec3978834821f 0x2d3c08787f1106e 0xc9418940d781ae)))))) (q (q (q (q (q (w 0x105a221c12f021f 0xd84200466b8b06 0x1cbe1b089168dc7 0xa340c5856b1665) (w 0xdf44d1800f0412 0xc2c11182088e7b 0x29ac2ad861e8617 0x1cfe422899517ae)) (q (w 0x127c5e680cd001d 0x1be43ce877f0e7e 0xeac3f88831122e 0x20ec17d83571082) (w 0x20ec3f882fb0e7a 0xde424e473d80c2 0x28ec23e873c8e83 0x16142f185eb0bda))) (q (q (w 0x20dc06b80530a46 0x344064815a8e7b 0x1dfc39f837f001e 0xd5c48b86f90f3a) (w 0x210441d87f105f6 0xc2c2f185ed1062 0xf041f487f10bd6 0x20dc39e835507ca)) (q (w 0x161403083ab1076 0x14c06b8a3b0a46 0x33c069816281af 0x1be60cc854882b7) (w 0x1cf60b1805702cd 0x101239fca01091d 0x5f4292474386ae 0xa560bd82948a4b)))) (q (q (q (w 0x14a20e0c1770381 0x5ec149452982fa 0x8260bc82088527 0x82a106c1790419) (w 0x5dc0e2420b82f2 0xa460bd8290838b 0x17e2155c53b0555 0x5e410745f98a76)) (q (w 0x15ae29b856a841f 0x26b22cfc5390b3d 0x24c587478382f6 0x1e6e0bc8abe8f2b) (w 0xc2a240c481167d 0x5c40f9430b82f6 0x17de29985f683e7 0xdb23cec62f134d))) (q (q (w 0xcf41de436d8676 0xeee19e83ba877b 0x7d21dcc33d0771 0x14bc2b341f582e2) (w 0x15a629785688acf 0x6a213ec17304f9 0x14c42cd41a982de 0x112e19f844a8b37)) (q (w 0x1122223c33f088d 0x5c40f84449867e 0x6b60b781ac83e3 0xdaa0d5c16f0355) (w 0xcec1b4436b8676 0x147e0ba851e86d3 0x148228ec1750a39 0x244597452182ea))))) (q (q (q (q (w 0x3de07b81b28fe3 0x2a320d9c4fb170d 0x18b45b749458c0e 0x1bde19e86f692a3) (w 0x2dc24c4c4fd16f9 0x18b433d49a7867a 0xbb627d82ec8cf7 0x1c324d6c33f16fd)) (q (w 0x13ec5c5470d89fa 0x29963068bc493c3 0x184215ec6650579 0x17f428b46118cb6) (w 0x19b633680008a2f 0x7a000c66f0001 0x19fc00f466f8cfa 0x19f63458182803f))) (q (q (w 0x60a33fc68d0305 0x1a440c1468b8d1e 0x60e34981828d1b 0xcc210fc6a5043d) (w 0x1b741a343318daa 0xd1e37083468d1f 0x199a1cac6ef0729 0x1e8c33346918f4e)) (q (w 0xe563c283948ccf 0x19ba10fc769043d 0x1b64342466f8e62 0x7e36c801e8d0b) (w 0x1a5a349c78b0e69 0x1e2c34f46978f16 0x1a963c687368d3f 0x19fa36ac78d0e09)))) (q (q (q (w 0x1e34347467f8f1a 0x1b663be86e88d1f 0x1b7a345c77d0d15 0x1d7c34646dd8efa) (w 0xd1e3af83468d1b 0x1bd236fc7250dd5 0x1c9438446e18e4a 0x19b6392866c8dd3)) (q (w 0x1a02158c7250561 0x1b5c34e46818dae 0x1a8e36b86a28d3b 0x1ada35ac6d70d69) (w 0x1b5c00046b78dae 0xcc636b83308003 0x3a0bbc177001d 0x5f400741898312))) (q (q (w 0x5e60bc800e82fb 0x3a0bdc17b001d 0x1fec0074187830e 0x1bae407800e8daf) (w 0x3a377c815001d 0x207400746f59042 0x1c26412800e8e0b 0x3a392c819001d)) (q (w 0x1c0cb400f8f5a 0x2e0058196800f 0x147a006c00d032d 0xd0428e41978682) (w 0x147e1a085208a3b 0x14720cbc52d032d 0x14b428f451d8a5a 0x148629a85288a3f))))))))) (q (q (q (q (q (q (q (q (w 0x27ea240c53b0901 0x169c4d4452993e6 0x1cc627f8b788a77 0x2a3a39ac5a51795) (w 0x17f449e47378c02 0xaf630682bc8ebf 0x1da625884a90561 0x25023bec357081d)) (q (w 0x117a39fc6090e7e 0x1e1606a817b06fe 0x1b8e2d483b10dc5 0x20aa3c5c71d0df5) (w 0x17923c6c32b020e 0x1c0bd47a381aa 0x1e8c22f47a78016 0xe344f147a38bc6))) (q (q (w 0x1fee013810a8f5b 0x2ce2407c05d0415 0x82a40ac005019e 0x206618b83130446) (w 0x172a40ec00901a6 0xbfc2bd48218b02 0x188c5008490904b 0x26a61df8bd8927b)) (q (w 0x1cc2498a0d080d 0x11d45ac49f381c6 0x179423b85ea93f7 0x1cc09281649403) (w 0x2dec3a8866694ef 0x2a3641f884114d2 0x2a3e1b18359153d 0x4b40b2805102a9)))) (q (q (q (w 0x1e8621d87a0952f 0x56406282ad01c1 0x82a55fc16302aa 0xc4c18b832300b2) (w 0x2794418420b82ca 0x295a578c3ab0762 0x2c0e005800d000e 0x210453485911745)) (q (w 0x3f41694b09907e 0x16444104b0f851a 0x15e402783b89043 0x2cce22d84a2965f) (w 0x193a59cc37f0945 0x1e2c2694b3f942a 0x2d2607184948f17 0x19ea49ec0e51279))) (q (q (w 0x192a33dc5910762 0x285426985d70ade 0x1e363c6882c9697 0x2d3e08180fd14ad) (w 0x167a5acc58f0b09 0x2dc62c68b6f844e 0x3942484b798b0a 0x159410c89e296fb)) (q (w 0x172c326879d0ac6 0x2dfe3b0878f0b8e 0x24f25c3c02902ed 0xac43a3493d85be) (w 0x2e2e02d8a568e8f 0xf242724b8f8206 0x2e8e0428166972b 0x127c5e680cb14ad))))) (q (q (q (q (w 0xbec28d883c975b 0x102441f8521151a 0x20ec26f895f0756 0x210c31488450bf6) (w 0x32c02f8a569763 0x127c5e684df09c6 0x295a5dac44d1767 0x2ede26e8b89177a)) (q (w 0x2ee62cb859513c5 0x295a5ddc1251559 0x16042e34bbf827e 0x2f1e2c885c6978b) (w 0x20525bcc3c916f1 0xac251481581aa 0xdb41a284489797 0x30400086ed0e16))) (q (q (w 0x134c26c8019008a 0x20ec5814bd1922e 0x25864b084489607 0x2db62d583b116d9) (w 0x245c5e9c01906d9 0x2f8621085a50806 0x156c5f1c1990aa5 0x1694210894697cb)) (q (w 0x2f9e07a849e928f 0x134a5f4cb6d0876 0xeac2694beb8876 0x35c291843b0b0a) (w 0xae615c84a097db 0x2fbe2fd863312f9 0x6437680c10001 0x134c26c8bf18096)))) (q (q (q (w 0x15ec3988be1122e 0x15fc41f85630762 0x1fbc417858f00a6 0x1d725f0c4210b4a) (w 0x1b9c5e9475d8ce2 0x141c34784030802 0x17bc5d34bf38976 0x163c02988430bf6)) (q (w 0x17340e6862097eb 0x157428e4bf78aca 0xa6c14e85d90c42 0xac439c8bf70306) (w 0x192c50f85970b2a 0x285453384bb096a 0x199c4a38773126a 0x17ec2f789e71742))) (q (q (w 0xb025fcc4210b4a 0x60c05c80bf05b6 0xd940e481a9134e 0x173450485490b2e) (w 0x1ce42ae851f0b8e 0x1a3c158883d0d32 0x12d41d68bed09ae 0x2c7438e8a670976)) (q (w 0x199c4a389510d86 0x108434889e71742 0x35c21d85a517ea 0x18b44208bf91086) (w 0x20e441787ef09de 0x164432540bf907e 0x13bc2f78bf917eb 0x17ec2d28ba1142a)))))) (q (q (q (q (q (w 0xd5c21d849c97f7 0x211a5fec91709a6 0x1fbc417883917f6 0x33c2314bfb908a) (w 0x135a5ffc4a1093a 0x300e0928c018876 0x1762602c9bb17ce 0x2fec4204c078a3a)) (q (w 0x148c1b9855097f7 0x171c2ad855d107a 0x199c5f48a67107e 0x1282604c4210b4a) (w 0xb6c3104c0b81ea 0x7240d481830bea 0x15741b285490b9a 0x1fbc41c883d1412))) (q (q (w 0x299c4f38935163a 0x282642085a50cce 0x2822606c349090d 0xac428c85230d32) (w 0x165c2ca84870d1e 0x2fc1a48c090b1e 0x20bc41c8be9107e 0x210421084cd07ee)) (q (w 0x16141e38486817f 0xb4c291844f0f0a 0xbac41f84a1093e 0x20ac2c7859101f6) (w 0x17f43008611107a 0x21042108847017e 0x12ec25284cd07ee 0x2fec4218a6b096a)))) (q (q (q (w 0x2fe42284bf0f9e 0xf1e2018bd30801 0xf1a308c37f130d 0x134c26c891717e2) (w 0x20fc1d8857b0e62 0xe1c1b9855b1272 0x20bc2c78be10afe 0x20f421085a50fde)) (q (w 0x148c6068bec878f 0x2f443984785899a 0xf1c3c2883f0762 0x20f452089d514e6) (w 0x17f44ca85ff0e4e 0x20bc21089470a1e 0x210c42283f70fde 0x192a05fc0bf17f6))) (q (q (w 0x2fc42043c78be6 0x1cc62918584817f 0x187c312829f0bed 0x1e1607d84a08bef) (w 0x2fe05f84ef108d 0xf6e1ef83db0801 0x100402480150001 0x2f42254015880a)) (q (w 0x1c2a4c3c48f0926 0x124c05e844b002a 0x4c427240bd891e 0x28261e784e48e17) (w 0xe1c1a34bd18272 0x261c21d870701ae 0x210c4178839091e 0xd5422980d6868f))))) (q (q (q (q (w 0x33c52b47079076 0x13940b1805b010a 0x19324c3c16509c6 0x165c5e9c5cb0432) (w 0x14742ec82990306 0x187c2b182b10e72 0x1dcc2f78b6917ee 0x2e8450a89e7126a)) (q (w 0x187a5f0c66714ce 0x24e25f4c5c70c86 0x2f84421834706ae 0x1fbc41788390ada) (w 0x2fb641e89e70e22 0x2dfc14e8219063d 0x2dfe2f78b690c9a 0x84c0c1879d03e1))) (q (q (w 0x65c5468579076a 0x20fc2c885cb16fe 0x1fbc417883917da 0x2e8450a8afb1286) (w 0x21042d2866714ce 0x1a84368855d0e72 0x15942b186dd0562 0x13cc2788be90ab6)) (q (w 0x279c49a882f1072 0x10842d2866714ce 0x265453588471082 0x2fa605f88451066) (w 0x17642eb80c3088d 0xf0c2638bac97db 0x20ec26f84e3079e 0x2fc62d28840975b)))) (q (q (q (w 0x139422c813914ad 0xc9c0054bfb89be 0x100402483bc9813 0x115c58043bd880a) (w 0x10844204c0d89d2 0x1b445bf85ca981f 0x158c5f086dd0b22 0x187c60788411282)) (q (w 0x13c460688430bde 0x1fbc417883909e6 0x2fa405f8835108a 0x28544f389351286) (w 0x2fc43338a671742 0x1c6c25146d1908e 0x42459c4b7f86ae 0x115c27181351673))) (q (q (w 0x17ec41e882b1086 0x211436885fd0c02 0x2fc41a8be909d2 0x295c1b98b568da3) (w 0x20ec1e183cf06aa 0x2fc63088bfa97c3 0x2eb45da845917c2 0x16bc2d5883d107e)) (q (w 0x2fcc1d58bf097c3 0x12244178839107a 0x12fc3e78be1096a 0x2fc627984e9094a) (w 0xa642ed843b1759 0x188441f85970306 0x2fc42ae851b0b8e 0x299c5f6884117ee))))))) (q (q (q (q (q (q (w 0x199c3b989350e02 0x1c0c5f089e712fa 0x13cc2f782b11442 0x20d43f7882f1072) (w 0x12ec252848909d2 0x12fc3e78507096a 0x17341f0848c8e07 0x211a1f0c55d0b8e)) (q (w 0x1b4405f8be90e06 0x115c5d9448d908a 0x210c2fd848c8e07 0x2fa436884a50e06) (w 0x2fc41a884509d2 0x1b464a38840891b 0x1d22381c48d132a 0x4e458c47498ce2))) (q (q (w 0x1b4624686d0975b 0x20ec5ea834b01ad 0x171c307864a9767 0x28545d9883f0b22) (w 0x143c396872914ce 0x196c24688410842 0x210c22b85fd107a 0x1c0c42286d10bf6)) (q (w 0x1272368c0bf106a 0x35c1b98939074a 0x1b4636888468e07 0x2f9a5d6c3cf1759) (w 0x2fe44234be188ae 0x1fbc41788390ada 0x210c420848d108a 0x2fb62f78bf497d3)))) (q (q (q (w 0x2fa441f8bf1908e 0x2e8450a88451086 0x2f84420848d0b4a 0x2fc41a8a6b094a) (w 0x211436884bf0f9e 0x3ec22b849e891b 0x18042fd882b1086 0x29ac25f87cf091a)) (q (w 0x2fc41a86d1094a 0x52450440bf908a 0x210c3148846891b 0xd242cf46d1817e) (w 0x1cc42c68053044e 0xa458b40538a46 0x1c1c52b83770ab2 0x14c1e183cf09ba))) (q (q (w 0x1b442918bb308ba 0xf0e2f685e486ef 0xe6e2ac839b0aa5 0x1442383c18b0381) (w 0x18ac42349ef93de 0xdde05f8377107e 0x2502504c62f108d 0x24d405e848f08da)) (q (w 0x1c9c3958a4113fe 0x2c5e1b084210a1e 0x19540b289f302c5 0xddc41e83610ca6) (w 0x139c1d5883314d6 0x211c317882d0276 0x1cbc42049f3817e 0x1c4c37f84e50756))))) (q (q (q (q (w 0x211c317882d0276 0x194c4f9843b091e 0xddc41e8361017e 0x21024f9ca6b1066) (w 0x20f44f984e9162e 0x133436885d106ee 0x195442287ef105e 0x29ac41980bf0ca6)) (q (w 0x1cc41f2848686ef 0x18b442343e58a46 0x2fc1bb8487906a 0x27ce1bf84a086ef) (w 0xc5458bc2a30525 0x2dfc2ef4be1862e 0x146409d8b190756 0x1c0c5d6834b1752))) (q (q (w 0x211c315883f01ae 0x1b4422b88451076 0xddc05f8a09105a 0x177e14385e486ef) (w 0x2fe05f8377090d 0x295a1bbc1370629 0x1182243c0f901de 0x2faa368c4e501a6)) (q (w 0x1c0e0298bb30756 0x123a504c2d91291 0x35440e4b7f86c2 0x2fa62ca85c6903b) (w 0xdcc5ff441d883a 0x14742eb4beb8696 0x2fd61e984e497e7 0xb425fcc6351285)))) (q (q (q (w 0x14641e14c0f8516 0x2fe05f88368787 0x2d22580c43b1601 0x2d2627181630876) (w 0x13de27b84f506a9 0x16142c683ef16dd 0x304608289f296df 0x1f3c03f816b0f5d)) (q (w 0x58c4dd81650e36 0x19dc4be49bb9066 0x304e3a385668cef 0x73c1c984f109e6) (w 0x171c2e585130a2a 0x199c4be8a671396 0x305e4b485ca982b 0x261a60cc6430aed))) (q (q (w 0x306e3d789878262 0x10ec1d58c190bad 0x306609884e309ca 0x59260ec479157d) (w 0xc40e04c1f80e6 0x100a610c5530aa2 0x308e27283ab183e 0xb5c16a82a10529)) (q (w 0x309e08181bf184b 0x1d0a614c0ff14ad 0x5a43a1c4a100e6 0x30b621d84de9857) (w 0x16342ce805d0411 0x129c2874c2f8b0a 0xfac48f4c3189e2 0x1b4426f491f88f6)))))) (q (q (q (q (q (w 0x295c22c89928da3 0xa4a619cbfb078a 0x30d6188831501a2 0x1a7e33e869f03e1) (w 0x30de4f387730bad 0x2d6261cc55b0aa1 0x11045bf4b598756 0x16bc52f8b7f8c06)) (q (w 0xc4252fc6050c66 0x11742f54c3b83fe 0x10842c8857e987b 0x29044ea8bfc987f) (w 0x310636d819697fb 0xb42621c3eb06a9 0x10841de4c45837e 0x311e2108bc6877b))) (q (q (w 0x2b2624c6db0a3d 0xa2c5e74c4b80d6 0x4d609a84e6989b 0x313e28f86930cf9) (w 0x5923bec3ab0ef9 0x1df42694c51811a 0x1df64ff89d5091e 0x2de45b7834f0da1)) (q (w 0x12445dd84d68da3 0x2eee4be87150e46 0x4c44dd4c538882 0x315e1bc855098ab) (w 0x4b4046871b02cd 0x31660b589bb0f5e 0x2c2a62dc13118a1 0x122462c4b0b809e)))) (q (q (q (w 0x314e3198c5298b3 0x1bdc376834306d5 0x6c02680b90002 0x124424784d309ae) (w 0x123c21d81348173 0x4d62078bbd06ae 0x12821b5c2270411 0x295a4b1c37b12c6)) (q (w 0xeea62ec0890106 0x54a62fca210de2 0x12bc5be4c6180d6 0x258c5c5841496fb) (w 0x1b425c5c37913ca 0x2d542e546d18792 0x128c0138c2898c7 0x1c9c4ea84d30876))) (q (q (w 0x131c3e78c590a22 0x10541d583c1079a 0x20c441d837913ca 0x1282263c4a5017e) (w 0x1d041bc8b8b019e 0x187c2da864a9717 0x2e2614c5fb0bde 0x16420940b98882)) (q (w 0x1dba62cc3cd0b1a 0xbec21d87270a32 0xe7c48f8bb10a1e 0x1d8c1bc89e50832) (w 0x2fc418883b094a 0x210c2f786290bf6 0x24d4614476f908a 0x1ca43958943142a))))) (q (q (q (q (w 0x2e2a5d8c50f0e4e 0x131e05f8831098e 0x29c25d8c5fb1761 0x1d045ff845118ba) (w 0x2ec4423445186f2 0x211422884a517ff 0x106405f88311082 0x20d44218633098e)) (q (w 0x121c3e74451906e 0x121e25284bf0942 0x114458f83cd17fe 0x20c41bc84c70832) (w 0x18cc4228837017e 0x11464208843106a 0xd5c5dc81cb0a95 0x12ec25a8487053a))) (q (q (w 0x1d8c50f86210c96 0x1fbc41788390bde 0x1dfc420883d0aba 0x279c58e89430f1e) (w 0x211c5ffc5fb124a 0x18cc05f883118b2 0x319642188350a4e 0x161442383cd17fd)) (q (w 0x319420c85c70b1e 0x24942ae89430ec2 0x2104228883d0a4e 0x20c442285fb106e) (w 0x210c41a8633017e 0x2dcc383859e88a3 0x3ec1f584390b16 0x1f3c4ce808300b2)))) (q (q (q (w 0x128425f8487004e 0x210c41b876f1762 0x106458f8379108a 0x20c422883c913ca) (w 0x1e521f5c841017e 0xfaa21cc95f08b2 0xfae42188470c52 0x2ef41048af314ad)) (q (w 0x16142c6822718b2 0x16341138a6f0792 0xf241f585270b0a 0xfae05f883108a2) (w 0x1e3c4208c29108d 0x1104629877d0efe 0x2fc41885fb0c66 0x13940698bb688a3))) (q (q (w 0x13dc243c3c912be 0x20d41e4840f06e2 0x20c4421883b08a2 0x2e2228c833017e) (w 0x18a45d840b98c66 0x123c3ca897e89ef 0x257c272843b01a6 0x13dc42347078792)) (q (w 0x210c22888410832 0x17ec4928c5288a3 0x13dc368883489ef 0x20cc53584510a4e) (w 0x20dc05f883107d6 0x2e121f5c8451086 0x295c0e0844d0202 0xefc1e5802906aa)))))))) (q (q (q (q (q (q (q (w 0x2e2c4f28415074a 0x11460ec83791076 0xbea27bc5ef143d 0x1e3c5f8476f8742) (w 0x17ec4208a691286 0x14424afc83f0c62 0x257c422493b9276 0x128a1f5c84307d6)) (q (w 0x16c269871b0876 0x1c6e20784150756 0x2dac4afc48918a9 0x1a3e34786e692ff) (w 0x16ec3258a990c3d 0x17ec2f78bb10b6e 0x1df6220877c8dcf 0x31744cec3ab0825))) (q (q (w 0x35c21d845b12a2 0x35a50fc71b06de 0x11541aa436f86de 0xdf41b88a5701ae) (w 0xa40e040d79076 0x2dec3d084d288ab 0xeac5e04af38c56 0x301441a4bb195e6)) (q (w 0x15fc20c8af0976f 0x24e43b784c695e3 0x20c41bc883b0a46 0x2bc457944c7817e) (w 0x285432585ed0c1e 0x1c9c39489d514e6 0xde45af85910c5a 0x143c20c871a95e3)))) (q (q (q (w 0x250c4be87270e46 0x131c41f8a6915e2 0x211442388410c5a 0x20c41bc883707d6) (w 0x18044bf44c7817e 0x29a431581071056 0x115c5d98b85107e 0xfac41b84c7106a)) (q (w 0x2fc4188847108a 0x192c2f687a2898f 0x143c17d85b70696 0x2eec394878f01ae) (w 0x1c744ea83c1079a 0x1c0c29180530876 0x20c4420883b1766 0x13344ca8833017e))) (q (q (w 0x1eba06bc8470c5a 0x106421785ed1762 0x1c8c57d850f0c96 0x25f45d087270f1e) (w 0x20fc53485911286 0x211c420862d01ae 0x35e4ca80bf1062 0x2a32029c3c900a5)) (q (w 0x1a4c3788197165e 0x109c21485f31442 0x1e3c57d850f0c96 0x16444a18ba10e4e) (w 0x14c41f8a690c56 0x131c4ca80d7106a 0x20c441788390a7a 0x211c42085d1017e))))) (q (q (q (q (w 0x14e41b83eb108a 0x172410c81cd04c1 0x1ad441f8b090b22 0x10a43d786e5143e) (w 0x189420c842f084e 0x1d843bf87230a1e 0x250c4be85f30e4e 0x20bc41c862d0ec6)) (q (w 0x17f449280bf1062 0x35e420883d0aba 0x2cac2738bad177d 0x1d8a263c4570792) (w 0x149431585e30bda 0x20d422b84c7107e 0x211c05f883101ae 0x14c41b83eb108a))) (q (q (w 0x194410c85c881af 0xac40e58bb90306 0x146421384290a92 0x2c742f1850f0c4a) (w 0x1c9c3b0877f0f1e 0x10ec21e85ed0bea 0x2eec3b1894313ce 0x1fbc41788390c5a)) (q (w 0x20f42ae85fd124a 0xd5c1a346b59082 0xd1e20c8427081e 0x17cc39387150a1e) (w 0x21043b1894312fa 0xf2441e85fd124a 0x1bc605f8831106a 0x18f42f983470afd)))) (q (q (q (w 0x1cac4ff89351282 0xf242ae85fd0e4e 0x117462e4347906a 0x10bc27384130f5e) (w 0xd1c287813b0832 0xf24378862f105a 0x21042e880bf1062 0xd1e41a8925107a)) (q (w 0x189410c81cd0ce1 0x109c21486e50b92 0x17d42f987610efe 0x1d8c4a18b090afe) (w 0xd1c41f862b0b22 0x157406b88330d6a 0x14c41e89250bfa 0x1fbc4178839108e))) (q (q (w 0x211442083eb106e 0x35e2ad855680a7 0x295c1a3c3cd0825 0x40424f46b598ba) (w 0x1ad43d746f188b6 0x1ad620c842f12c6 0x144a1b7c36f0939 0x135c09286b51376)) (q (w 0x1c8c1b7843b08b6 0x131c41a862d12fa 0x20dc05f88311066 0x14c252884107d6) (w 0x51c27344c7908e 0xde43c246b588ba 0x17f4300883d1056 0x1f3c1bc8c0a8e07)))))) (q (q (q (q (q (w 0x20c42528a6b097e 0x2e5c4a5471b817e 0x1c0c256836f098e 0x129453584bf0f9e) (w 0x1c6c49280bf1062 0x20dc1f58053108a 0x244c5db436f908e 0x60c0e4854b06ae)) (q (w 0x109c10c85f50562 0x2c742e385c90c96 0x2c243b0878f0e46 0x16444a1897d13ce) (w 0x211c1b7883f0c56 0x12ec3f7882f1072 0x1f3c38184b5095a 0x20c42528a6b097e))) (q (q (w 0x20f42ae8925017e 0x20dc1f580530e36 0x127a029c8451082 0x17c0b2436f88b6) (w 0xa42263c41707d7 0x2e2452b47038546 0x275405c471b9306 0x1814288872713fe)) (q (w 0x1d8e158877a8173 0x1dee2e38b550a29 0x15642ad84510832 0x2c2a228c37918ae) (w 0x2bec53385791726 0x146c5d08667151a 0x2fc41788390c06 0x21042c88a690c52)))) (q (q (q (w 0x10e420b4785907e 0x13a41e48bfb06f6 0x20dc02984ef106a 0x20f221cc0bf1062) (w 0x29a43c2859108a2 0x20c421c883f0a42 0x20d427984f1017e 0x210c41b805309de)) (q (w 0x30bc5bc44399082 0x105c01389f30a4e 0x13945fd813b06f6 0x30cc1aa44518792) (w 0x12842ac83a1005a 0xde462b8bb51716 0x11442908785107a 0x13a441d8439094a))) (q (q (w 0x13bc41a84f309e2 0x20c441b8053108e 0x105a21cc843017e 0x27fc383445186fa) (w 0x106441b85150e4e 0x20c402984e9090e 0x2efc2714707817e 0x30523d1c43b149a)) (q (w 0x1c9c2178b51095a 0x29a43c285911286 0x18a441788391082 0x15f2489c605107e) (w 0x2b4c24841ef83de 0x25f43d78715011a 0x2fc4188a691226 0x181441a81310c52))))) (q (q (q (q (w 0x138c21d84391066 0x13a409884e50792 0x210c05f8831106a 0x14c27784f109e6) (w 0x3062489c837108e 0x16a45d08afb0ee2 0xf2441f86290a36 0x20d4274813109ca)) (q (w 0x20c441b805309de 0x29ac489494b817e 0x303421cc8370872 0x14c42384ef106a) (w 0xeac5464913906e 0x20c429e8197026a 0x18ac4be8715017e 0x264a09aca69107e))) (q (q (w 0x244c4ca497f88ba 0x10a436d81349377 0x250c39385150832 0x20bc41c884114d2) (w 0x26ec383883f0c56 0x20cc2e884f309e2 0x13bc41a84391226 0x4d60298837108e)) (q (w 0x13a44208b511835 0x18ac2d489430e4e 0x13bc41a8707107e 0x20f4304884700a6) (w 0x20dc4898833026a 0x4d641b891314d6 0x1d0221cc47308c5 0x118e1bc84a1019e)))) (q (q (q (w 0x1b6e06980cb1709 0x1c1e2a883a505f5 0x1dda2ccc5990a29 0x23420a49138e2a) (w 0x2d445aa85cc9377 0x17ec4224a1f885e 0x20f4301894a94d7 0xdf43d1848e9297)) (q (w 0x171c2ad855106ae 0x25f44a187150ec2 0x210453488330b22 0x142c2848a6b12be) (w 0x121c41f8629026a 0x14c277883509d2 0x252c05f8831106e 0x20d427484870a42))) (q (q (w 0x20c441b805309de 0x1c2a3d1c843017e 0x30b4247494b8792 0x315c1ab84091066) (w 0x1d842e3855b0aa2 0x29ac4be89430e2a 0x20fc2908a690b22 0x142427488411296)) (q (w 0x13bc41a81350a16 0x2fc418883700a6 0x211c3d188430c52 0x4d43c2883c826b) (w 0x13a405f88311296 0x13bc41a84f309e2 0x210c41b8053108e 0x25fc3ca8a7c826b))))))) (q (q (q (q (q (w 0x13bc41a84e9026a 0x20c441b8053108e 0x11042484053817e 0x4d6220848e817f) (w 0x24f23c2c9a30625 0xc1a3d1c5ef0882 0x9bc168494b93b6 0x29ae380875292bf)) (q (w 0x1732546c679060d 0x318c5a84ad38932 0x3f414a4af1885e 0x143a579c2d105aa) (w 0x7742b54b098b86 0x2ac45c74b0b874a 0x2ee2597c4e502c6 0x1c25aac5f50be6))) (q (q (w 0xa6460343e987d2 0x16445108bb90d26 0x193427884f30ac6 0x193c311861f1282) (w 0x2a0c32f86590bde 0x24d43948a150e4e 0xb8c3124b5f8e56 0x17325c5c65f0aca)) (q (w 0x2e3e33184290ac6 0x5da5cbc52305f5 0x21625d6c02d019e 0x17342ad855d0aae) (w 0x284428a872d14ce 0x213c42984fd10c2 0x1814523885e9763 0xecc42d89ad0922)))) (q (q (q (w 0x139c42883b1075a 0xd641b183ab10b2 0x27fc202840306c2 0x1fcc28a87271482) (w 0x8142c547f390aa 0x2ece100831490ab 0x15c5dac12b140d 0x16442c5885a976f)) (q (w 0x138c4284bbb8b1e 0x143c21d84cf09d2 0x27fc4e584030922 0x172c3b0876b1482) (w 0x284442e825b1776 0x12242118863132e 0xeac5dd4bbf8a0a 0x299c37f85cb0806))) (q (q (w 0x5144284bc18b4a 0x2fc6317862d1092 0x27ac5e081e5047d 0x21725fdc5a50cce) (w 0x2ec442e4bff84b6 0x265c5fd885c980b 0x301e282816317e2 0x2124605c12f02c5)) (q (w 0x301c4314c0d865a 0x214c2118bff181a 0x214426882b0f62 0x1cc0138099012e) (w 0xf2422e84e6980f 0x18a4428885b10be 0x110a606c62d0c56 0x305609e8163019a))))) (q (q (q (q (w 0x15c3d88aad177d 0x281c03f805b00b2 0x1cc60a8aad938e 0x1fca5dfc853180e) (w 0x33c06687d102d6 0x13f40b180e301d6 0x271c04587b10256 0x2efc424832d1056)) (q (w 0x12245088c0700e6 0x1fce429885d0842 0x13a42778c2310a1 0x18bc33389470dfe) (w 0x58c06684431092 0x265c4318c07176e 0x108427e84891422 0x2ab43f9885310ba))) (q (q (w 0x1fce4298c0700e6 0x79460281990479 0x1ccc5dd83570d62 0x5ac4c28af11312) (w 0x218c07180eb0fa2 0x13f42448a11132e 0x2ffc429885d085e 0x79418b8848955b)) (q (w 0x1ac44a1823d065a 0x301439987270332 0x1f44206816b130a 0x58c07580cd155a) (w 0x10bc5ff812b181a 0x24c0468a070f62 0x1cc3f9884d1386 0x28444cb8863180e)))) (w 0x214c27e885d0912 0x47b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,556757449782777159774275282973507859963922),(15,130868802688602808906743815),(18,109412682498185),(25,693282995252667918627511648273),(31,977373487780929670),(41,95663820357678),(92,10505725096662711347581582543027477927166791139360),(94,2096703839156378508812041875946904044733190707972340727842),(95,846786654426053264943509856278),(107,127006881923177),(123,100616656593031),(135,12550815898),(154,846786654426053264943509856326),(173,1728659),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,194621209362531),(212,10846928735012546469894),(213,10847144907794660253702),(214,10847144912192706764806),(217,12765709902292852490266),(224,819750800968704134),(225,1035923583082487942),(226,1035927981128999046),(247,896305464738879200474060775435),(248,10994520702001000833034),(249,10994736874783114616842),(250,10994736881380184383498),(260,837765199746654346),(261,1053945129088696474),(262,1053944578930204810),(263,1053944579064422538),(271,128452353101016640017219596),(276,103915594293390),(286,819733754645504054),(318,11289920815357093109778),(328,837769598330101906),(329,1089971177462849682),(330,1089973376486105234),(338,12013715603),(341,16443408569),(344,14942313105852063088706),(348,8486475169637231820950),(350,7159962968031138256593606494642231),(374,309520677191744295699076333600),(381,1040456873416392902),(389,851278747542053002),(408,1842006886103564334),(419,1058460275534053515),(436,12027664488512367419398),(437,1067455377946534026),(438,12027736550504451858438),(439,1094493471136465043),(443,103366643761291),(458,127243279833567804797796360),(461,127008761258150),(467,10335936647),(476,12175256455500821782538),(477,12175328513094859710474),(478,454672075153384579028220610662417178394694),(481,133602609111139),(483,114852565098913881226182741),(493,100949364644907249755070534),(496,33615920469528519183821735443527359947071711412290),(498,73450951463264434129682638),(500,914325292021031050),(501,13624262795),(526,111225787599531549473235021),(537,1026937277300465809),(540,1089990971155439762),(545,1532082),(547,12470404365078758055954),(548,12470512451469814947858),(549,12470512453668838203410),(552,1040445326933213319),(554,819750800968704143),(561,1040450275608486035),(563,12550750362),(576,16443482301),(578,2474746158743703448010766755971098),(579,71032509456154577713086510),(582,1058466873409495179),(588,13614134027244725272656),(611,113812742193291),(612,108207347141476079723135022),(635,14020088512500852293692),(651,2454451367624149555046293497446417),(654,194620672491619),(655,194621209395299),(656,16242262243),(658,15705358563),(659,16242229475),(660,117657341517870),(669,13577348635934796931113),(673,117659421843502),(687,14020628946655629901916),(691,13282196222757367775272),(692,13282196226605859799080),(693,15638003880),(703,2292184664666116030829683582632016),(704,13614246630430757077054),(708,8670987641972487217325),(716,2454463750953809599534918059819040),(717,13429788193594314162220),(719,15906472108),(751,1099011914909311157),(763,7627107075843421453935468731891796),(764,16443408564),(776,1040450275608043655),(819,15643388478538807754814),(820,14351864145614343323654),(821,8670992145571644792974),(822,14942159955973048975366),(823,129659876868988179732037639),(824,15089887040847405711394),(825,127243796441494256620191782),(826,19608344260406571403115386503294140438),(827,2474746158743814272607990684565536),(828,3547451),(829,2535581007247571375893920432644156),(830,14315123789751604543522),(831,14499591230488700059682),(832,3350797),(834,3547417),(837,14647165183078376472610),(838,14794739135668052885538),(839,12064621030353373036610),(840,15938536383718160580670),(841,3187043),(842,932341341542989963),(843,3186983),(846,3350823),(847,2028384577127457100133599765872650),(849,3350827),(850,3219811),(851,3383599),(854,11179276412701096263742),(856,3547439),(858,1094495119531794579),(859,3350835),(860,3383607),(861,13624361099),(862,255044362110371238552971591702),(863,6272586602632224104499),(865,3547447),(868,3383611),(869,91580374014819517065412634),(871,113643491687329513744031769),(872,8929282601847367581903),(874,3219795),(875,80273610948675),(876,3252551),(877,1040449725315375251),(878,14647165200672710262850),(879,3318087),(880,3318091),(881,826976288808761382545797021775),(882,15052993570294320398402),(883,170161456641861274105886863732882367250494),(884,3318099),(885,80273610948709),(887,1035908187906162790),(888,1094493471136735379),(890,1089951383434608754),(891,262466865186225991416331452422),(892,108205022599515166275854434),(895,3481935),(896,3514703),(897,851282596369686674),(898,80273610948720),(899,1040456873416532166),(900,80273610948728),(901,14765744330),(902,292183169117072673797571133462),(904,3449175),(906,3514711),(909,62871780355718789683265582),(910,3416411),(913,3514715),(914,1053922586415644778),(919,100949475365906288218857546),(920,1094504467595583690),(922,34156139369260888311283782),(923,299616551934913576221182001177),(926,1228939),(927,2454458798286921186300601679102022),(928,1040450275608510671),(929,6774859662701926677460795519533135),(931,13318999627365622546498),(932,13318999609771288756258),(933,124826092376219787239112746),(934,2973999),(936,3481963),(942,13466573562360965169186),(943,2454451367624149564049094705676313),(945,13761721485134651785282),(947,1163287),(948,122408203798455938494070850),(951,8597223195222067519686),(952,3416435),(953,3449203),(957,2292184664666116030829683314130976),(958,562181034280041630447226614162467242836055),(961,837771247731761298),(962,8965964399367460831366),(965,101252038821668127127519306),(966,7932937716893443678254),(968,1532046),(969,6420115518126182506542),(970,113809252540462),(973,1053944579265749130),(974,14020088512500382261301),(975,8486331036855292018862),(976,134156726853715),(977,20771641897889961723304710207089074201),(978,871547570905799729630734385232),(979,8412526043962317013138),(982,16617155289764583561958767352223170594),(998,684627416971264024),(1016,129204361674891),(1018,819735406127603766),(1020,837749804301860922),(1021,7896026202252887867535),(1023,927821796849270862),(1025,963869287847886934),(1027,981864992377716826),(1029,80273610948704),(1031,1053937981860438171),(1032,125903880405126),(1034,1035943925054292115),(1036,8633918497494601515146),(1038,1053958323832209555),(1040,20771662180298961502433198090561765424),(1042,7342534367140935344304050072412187),(1044,98967590600828),(1066,1062978718233125003),(1161,3039575),(1162,783705507583754289),(1163,12322934001327489499206),(1164,126457662546031),(1165,13208400242012188368963),(1166,13208400242012188368931),(1167,125359158403281),(1168,113813011112078),(1169,108203325463028289376108614),(1170,15436464239),(1171,3383655),(1172,128657491705979),(1173,91580484762862695966359590),(1174,126451421356128),(1175,126454038577241),(1176,10201464921),(1177,932357836364963985),(1178,3449209),(1179,2474746158743703448008567464280086),(1180,1094503917638443206),(1181,13909281932424078098464),(1182,2454463750953440624117198528897049),(1183,2454463750953551331603788172034080),(1184,13872496542763753201752),(1185,15237560108917197619262),(1186,287236849347511855567058911254),(1187,2474746159650508637318963102605374),(1188,2474753588802602672452393478111288),(1189,104878816136379232241926170),(1190,2474746158743814272605791661309984),(1191,3088743),(1192,309520677191744295698673778750),(1193,1035907085978312785),(1194,3481959),(1195,128452722261108335703539750),(1196,13909394535610109902910),(1197,3088695),(1198,2454463750953809441888038166085670),(1199,101167352037427),(1200,2312442308819152052944432278290450),(1201,972895730972352647),(1202,1026940026280878283),(1203,8412692695292820635790),(1204,3023183),(1205,108203325476542386793103430),(1206,1094475876802961555),(1207,12655011434998635626552),(1208,8486466158039661658246),(1209,1058448728514674830),(1210,747749032988717620942231429162),(1211,1094477526137757846),(1212,828762948495417479),(1213,111527465422395325798498318),(1214,15790962431128484167742),(1215,133605428519059),(1216,10134642830),(1217,1204366),(1218,106389641527148872540037137),(1219,990912326222880814),(1220,292183168969494213759305252886),(1221,126458199482487),(1222,15435948139),(1223,14631485535),(1224,15436791927),(1225,120960977617043),(1226,117659422089262),(1227,12214788183),(1228,14362787959),(1229,15436529783),(1230,114363101986891),(1231,747749033136291575730931097614),(1232,1044962120431952007),(1233,1094477525801844870),(1234,118209782169742),(1235,2028466290842674116885172300431366),(1236,69521315265630145689002184),(1237,3023207),(1238,2028466291749516060052333485178886),(1239,1026940026213769419),(1240,1044962122311065775),(1241,15200554017583746711632),(1242,12550815914),(1243,14429667481),(1244,14429659278),(1245,114363102445713),(1246,84672663699510),(1247,13892968602),(1248,963850593868234838),(1249,819733752497750062),(1250,657604169671082030),(1251,6715272446999947296814),(1252,3121523),(1253,3514721),(1254,6287839149721816348717595582750742),(1255,2744623),(1256,3449143),(1257,986403780672577675),(1258,3383643),(1259,2892123),(1260,119859250683962),(1261,2842939),(1262,2580791),(1263,80273610948732),(1264,302086689431369227345535959066),(1265,2028448957264014187371642338213922),(1266,1040449725382910154),(1267,15495814525949131341886),(1268,119856566493279),(1269,3481903),(1270,85222016933946),(1271,2393564522011669832017055712542742),(1272,963850594203779167),(1273,1040450275608019079),(1274,689133765713248351),(1275,5682200709835543486519),(1276,78621524475950),(1277,133605831188693),(1278,2810167),(1279,3383639),(1280,133605831123122),(1281,14362312823),(1282,113261912449102),(1283,819735405792378934),(1284,3752547870619504658639281086726206),(1285,2474746158743703448004168880799758),(1286,2810191),(1287,1040432131183337622),(1288,117659958714422),(1289,2892119),(1290,3416445),(1291,14362271840),(1292,13892796555),(1293,98967925784622),(1294,113811266068650),(1295,2292184663456931943283922103959569),(1296,14315123807345938333762),(1297,11745312907),(1298,10336018579),(1299,12550611091),(1300,16309330098),(1301,103366643826827),(1302,986407080079573139),(1303,78624410157102),(1304,824241204979908742),(1305,96217603424395),(1306,113811198787734),(1307,12214788192),(1308,8486475169637500305608),(1309,1094504467595583658),(1310,684625763676569624),(1311,14698070163),(1312,3383631),(1313,2892111),(1314,2842967),(1315,1094503917571162290),(1316,19608344260406572288676212675101114390),(1317,936862535235526795),(1318,990912328639307915),(1319,1044962120432017583),(1320,1040432130981970062),(1321,8486484121853924925523),(1322,886401642488316187993707167782),(1323,783706608773414958),(1324,1053905541636317280),(1325,16309330130),(1326,15704383591),(1327,284757342343890301735884415038),(1328,102816619602090),(1329,842274297670213779),(1330,2474753586383939272883506078171161),(1331,3481969),(1332,15704899695),(1333,2974031),(1334,128654538301536),(1335,15906513068),(1336,14295900304),(1337,3383659),(1338,2454463750047336627274729013051440),(1339,221199),(1340,1040445877024571527),(1341,101717040799896),(1342,1794190),(1343,1053962173599539338),(1344,2474733779343827305715060986740778),(1345,3383667),(1346,8634062630277010899082),(1347,120409074057386),(1348,3121515),(1349,3039601),(1350,130870721258093759498108954),(1351,16617114724944771795730637837180223498),(1352,1228947),(1353,1761427),(1354,15200662117169748443192),(1355,14765162635),(1356,3121529),(1357,14698602643),(1358,14631419999),(1359,2028448957264014187361744988487686),(1360,16616688732438838669006218255830958086),(1361,13872496542762679066649),(1362,12013748371),(1363,1089975025887764634),(1364,14429667475),(1365,113945760035721320269103154),(1367,747749033136291575730863915022),(1368,12282183827),(1369,14698340499),(1370,70126220951341723301773511),(1371,936862532081139847),(1372,916113412504594915006008148018),(1373,986373539807412320),(1374,2454463747326441687233791936217110),(1375,990908476590063756),(1376,126458467762271),(1377,837765196256469035),(1378,133054732320863),(1379,113261912252470),(1380,13825409119),(1381,13825441887),(1382,8966176068551893532811),(1383,14429569159),(1384,14161232019),(1385,2292184663456931943286123811962928),(1386,886400735498758529246915125295),(1387,13892763783),(1388,129207784136843),(1389,1058466322848465038),(1390,129207784038539),(1391,120410080493715),(1392,14362984543),(1393,129206979223647),(1394,111225344837134236367839249),(1395,13825695839),(1396,111225344864159682556985361),(1397,91279175645139630714904618),(1398,916112505662629218849355423799),(1399,1400971),(1400,2292184664665857762898551278665745),(1401,8929061902373466046630),(1402,12507342870528068485154),(1403,96218677321870),(1404,896305464738883709021490470959),(1405,3416427),(1406,927821796849270879),(1407,11208343687),(1408,14765744211),(1409,810743601982406702),(1410,130870721258093759498174506),(1411,1228827),(1412,871543943833138935718927335473),(1413,15638143153),(1414,927808051544481870),(1415,133603012305043),(1416,114852565098909483112562748),(1417,100617260703910),(1418,120960977133715),(1419,1089975025887764626),(1420,1094495120404332698),(1421,111225787599531549674569776),(1422,3449191),(1423,1040449725315760270),(1424,11476779147),(1425,96768768458891),(1426,1026942225639637192),(1427,114363102478511),(1428,968389382498336903),(1429,968389382498762887),(1430,113643491687329513676931097),(1431,66499000576963289048801326),(1432,128452869835063674763034666),(1433,1094492920239800467),(1434,1794198),(1435,113813011087535),(1436,1040449725516931207),(1437,69519986919883712622649478),(1438,1035928531287302278),(1439,15385147574505182036028),(1440,1163403),(1441,10335953035),(1442,1094477526070509718),(1443,20771641895409547508742027653908070434),(1444,846817485871646436140503457862),(1445,38094512531769952951723853362240288182028896788562),(1446,128656685744223),(1447,824254399454986286),(1448,106389641527148872540094481),(1449,13892763787),(1450,20771641895413477735266988153133924386),(1451,8412683683694915035271),(1452,129207783759947),(1453,1094498968963555482),(1454,118211594494102),(1455,32245773834903729331148669626335220712184117264418),(1456,120410617782426),(1457,1094498968359362743),(1458,133056142303399),(1459,828762948898046099),(1460,2535603294400293725707609492144184),(1461,2474746158743814272607991221436448),(1462,2474746157837009218424827670028350),(1463,129207784677578),(1464,1067482319471345866),(1465,127007620407462),(1466,8634067138824709456076),(1467,120409141239986),(1468,1058470171944542412),(1469,13356005721448725102666),(1470,846786653761970476090539827225),(1471,846785747288966696202599587919),(1472,134702725243050),(1473,62871522110316104501043340),(1474,1040449725517127830),(1475,91819019985034),(1476,114363102093451),(1477,113643491664796120766554137),(1478,13892763793),(1479,111225640025571810890735664),(1480,1099011914909311159),(1481,111225344864161881983295561),(1482,1058466873409659034),(1483,8966176092744169619654),(1484,84672462856331),(1485,111225344864161882050404431),(1486,106389051217824415813804064),(1487,837765192430837806),(1488,15348240573359454928958),(1489,10067517575),(1490,14056968488199786315838),(1491,2535603293493636254492482014511166),(1492,1094500068944937170),(1493,20273181399469107113560641739396685846),(1494,116009685147786),(1495,14429905038),(1496,35560865255008371521772808193744175136),(1497,846779546028163211),(1498,819740353594703926),(1500,20771479616325677961960456857401491490),(1502,114363102478471),(1504,578510267150818646510073463714920941355022),(1505,8966176068551625236614),(1506,2474746159650988315721871806562366),(1507,111225787599531549674766416),(1508,2474746158743703448010216396111898),(1509,968389378673074311),(1510,118761685926023),(1511,8486331036855090659496),(1512,129207382007947),(1513,63145794036039534116643755205295996973),(1514,8966176092744169717970),(1515,8560329705974331457736),(1516,8486466158589753508040),(1517,8523413693231168815209),(1518,896317493198766215),(1519,1040455772629418119),(1520,8929066404872709161106),(1521,127558852821031),(1522,127008760471591),(1523,118761685926041),(1524,111225787599531549473243213),(1525,8929264583050610270409),(1526,940872213290302518854589177948),(1527,129359527328805596001165374),(1528,819740352722198582),(1529,7505368051775523558423482646446162),(1530,70730278001249820706291850),(1531,7627097171416302116710106792591401),(1532,124825944824786294338469947),(1533,16625975087291332321014100755247565958839345209358),(1534,562182363670296690680491524056165521154122),(1535,819684822284099601),(1536,104579868472155366803333146),(1537,104579868620789547803574363),(1540,1026924630433398923),(1541,1532054),(1543,1094477526137757862),(1544,127008090284167),(1545,2434149150677748508063339809095720),(1547,12359827496623680389168),(1550,8117517736626174992524),(1551,1261583),(1552,8560329705972183711912),(1554,8929061901822569136274),(1555,8929264565456209068167),(1557,6774859662702074282938582587539535),(1560,106390084249006641502658640),(1562,8929070911221921120426),(1563,2474746160557867156877481502982206),(1564,127008761233513),(1565,1058449279075893421),(1566,1094498968963268755),(1567,20771479618803674398697911343169339471),(1568,282281160255261593010564563010),(1569,1026942225304133832),(1570,1040432681274720391),(1571,911161652015362454935686619215),(1572,282282369181081207639739269186),(1573,792728651904958600),(1574,73450729886136926427529384),(1575,282282369181081190045405478946),(1576,13892796561),(1579,1044962122311327951),(1580,1058470171206344843),(1581,14698537105),(1583,2150183031385254387290908018622474),(1584,846771848037433489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404417,get4 s2404417 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404417 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8f42d285a71385 0x2a4c427423d90ba 0xa740c147f3847a 0x26f64de87d09387) (w 0x26f2556c0f50fa1 0x26f25dbc861097e 0x2f043968bb7130a 0x2ffc211886310ba)) (q (w 0x16402b87b1109a 0x1cc503807f0126 0x1fcc3fa8853047a 0x21225dbc3a7137b) (w 0x2fec5ddc32d025e 0x21845ff84230bfa 0x1ec44318bf110ba 0x26f404c884d010a))) (q (q (w 0x1cc42987f30fea 0x52c08d47f3976e 0x132c2b582f10672 0x21642ab8b0b074a) (w 0x12842398bb70fe6 0xa4010802b0946 0x8f442789bd004e 0x25c09589c68fe7)) (q (w 0xc5a3fac7f31056 0x1fd40b149bd8406 0x1fd604b89c701fe 0x8f442787f31056) (w 0x1fce0988850847b 0x1745dbc02d02f1 0x2ffc415824d049e 0x12fc5564bbf84a6)))) (q (q (q (w 0x1632430c8611422 0x99c1274a118a46 0x251c20b884c955b 0x21440d984ef0756) (w 0x169c5d0871d0262 0x2fc427e8aad1056 0x214c430899910ba 0xb4092823d10c6)) (q (w 0x281c082884f005e 0x2f0606587b1025a 0x8f45568bbb1055 0x105c21883d49777) (w 0xb45dd8bc08863 0x32c3d8812d140e 0x128423989669777 0x59a5e0cb2906f6))) (q (q (w 0x1fca5ddc23d1776 0x15945dc47f389de 0x168458d4bfb8ac6 0x213422888589637) (w 0xbc5d885a50b46 0x281c5df8105005a 0xeac096812b02ce 0x2754098885109b2)) (q (w 0x49411e85130e4e 0x2eec42e842f17e2 0x2f02228c8630fe6 0x4fc0a18a07020a) (w 0x13ec27e8851109e 0x8f442b8451158e 0x4b45da445190a6 0x2ec60b588528fe7))))) (q (q (q (q (w 0x2ec43e880f10fe5 0x8f45dd845102ce 0x2c463158b1088a3 0x8f611e845102c9) (w 0x942228c0950825 0x2ec60de85590b06 0x135628989d709a9 0x24ca4ebc60317f1)) (q (w 0xa8c18b49338782 0x2c5034bb5862a 0x2e125ddc857001a 0x1c5dd4bbf88b6) (w 0x2f0628c8c389777 0x2fc623e84730bc5 0x18a5fcc087049d 0x80c18a4bff840a))) (q (q (w 0x301e2918bf0980b 0x942606c095082d 0x143a60acaf7038a 0x2d9260cc66109de) (w 0x1e6c1284c1b8ba2 0x34c26f479b849e 0x24d430f4c2389ca 0x30b604e84149853)) (q (w 0x17da617c9ff1529 0xe5439545f78ec6 0xd601a816b0a2a 0x1df21cac8571775) (w 0x253c2a547638c66 0x31c0ae477d8c4a 0xea45c1494f82b2 0x25025ddc0b503c6)))) (q (q (q (w 0x15fc395863d126a 0x157432b86550a1e 0x1cc42918b709867 0x30e630c864a96e3) (w 0x59c629c02b0941 0x1e863d08b7a98ab 0xc4262ec1b10495 0x1c2631c31501a2)) (q (w 0x8b60aa8157045a 0x236a05fc605017d 0x18bc314886d0516 0x319e13d85d898cb) (w 0x1522379c68b0de5 0x2eb425049ab9356 0x66455e4c69893a 0x31ae2a885590ab6))) (q (q (w 0x31b6066802702f5 0x25ea637c6b1047d 0x138a4bdcb1b03da 0x2a72638c35508f6) (w 0x2742948afd1536 0x14a61198091012e 0x14a4573cae702c9 0x4c4294816498e7)) (q (w 0x31de21c84a098eb 0x263c63cc1051015 0x5940a289ed0282 0x5ea4f6c86d02ce) (w 0x14a44f64c7b819a 0x139423a8c4293db 0x50c0b24c4389ce 0x31fe294880b18fb)))))) (q (q (q (q (q (w 0xb459b8ae30f35 0x2b8e0018105005e 0x714640c18b0419 0x31fa641c79b182a) (w 0x27b417a8ae31302 0xa424c0c52918e6 0x31fe2f585e3054e 0x2606294898102cd)) (q (w 0x320e60a805d1905 0x29fe59b8a7f0829 0x1282642c05d0f35 0x2cdc4d7c415135e) (w 0x59a1bdc37b1652 0x164c3264b298a52 0x2cdc1bc8c14990f 0x32260b2805f00ba))) (q (q (w 0x2b8c08380ff1016 0xbd44c0898f1652 0x14a62948c7313da 0x17aa4c0c3990705) (w 0xa9c2f549ed88ae 0x17aa153c4570bc6 0xa9e22b82a70522 0x2a740a1813f15f9)) (q (w 0x31c65b08c7095c7 0xb5228bc4bf0a2d 0x10bc39b4c8b8376 0x5dc1284c8d8bde) (w 0x4141bd4c8f82f2 0x3224403437b813a 0xdec594810701fe 0x27463a88c31156)))) (q (q (q (w 0x14a427e84fb18e6 0x131e04984c68a53 0x2ca608280ff100d 0x15442ac81d90381) (w 0x27a404c8b3a98e7 0x14a4083816702c6 0x2a4259dc98f153a 0x2a7404989e91652)) (q (w 0x2d045944c75931e 0x31d64c78c7502ce 0x322607f86db02c5 0x32244f48acf1015) (w 0x263c54e8379098e 0x2cec644cc7509f6 0x9041ab892a9677 0x23406989150946))) (q (q (w 0x3fc4c1816300e6 0x2a7432e86610cca 0x14a441b81a3131e 0x2cec42988d9125a) (w 0x322463a84fb1582 0xb7c1ab86749257 0x3d440587dd098e 0x27a40b380e3020a)) (q (w 0x236446e892d1256 0x2b0459d88530346 0x197433086651912 0x13ec41b898f153a) (w 0x2aea33ac52918ea 0x14642be492b8286 0x9ec16b8ac6931f 0xfbc2cf49e984de))))) (q (q (q (q (w 0x2aee48a88d8953b 0x41457e807f0a52 0x2b840b180ff15ce 0x1af463988d49583) (w 0x20dc5a6852103da 0x2b1435f80e30a52 0x21b456084e70936 0x16c02c8b1917c2)) (q (w 0x2b1c08280ff15fa 0x2b9c5708163020e 0x17bc4a246bd8cea 0x14645658ac913ee) (w 0x1afc07186bd0b1a 0x16c58c8ac7158a 0x2b9c0828afd00b2 0x2b840b1810701fe))) (q (q (w 0x1b2c11f46bd8cea 0x161235fc6610cca 0x1af21b5c58d06d6 0x2b7a35ec6750262) (w 0x24c04c880b1256 0x1b2e35e86750792 0x59c20b802f1255 0x19d41e486cb02ca)) (q (w 0x29f433a46cb8d7a 0x8fc3a6857a928b 0x7b446c89150b22 0x139c10583ab10da) (w 0x20dc32b86610cca 0x1cc36588d70a52 0x58c06780cd011a 0x264049880b1256)))) (q (q (q (w 0x19d446f86bd128a 0x299c57288a28d7b 0x17742ab87750ab6 0x2d342c685190a4e) (w 0x195c32e81e503da 0x2b1427f85291062 0x1afc12d88a28caf 0x27a4612823d0cae)) (q (w 0x10ec26e8457158a 0xa401587b50946 0x57c5718867010a 0x19d40928145027e) (w 0x20c427e889500e6 0x195e35e84ff0a52 0x58a35fc3a50aad 0x323456446cb8cae))) (q (q (w 0x13a45628acb1146 0x1ed42728b1902d6 0x1ffc3eb807f00b6 0x41c07f80f5047a) (w 0x225432b86cb004e 0x1af427f84fd0cea 0x2a8c4ad82c08caf 0x277c38485ef05be)) (q (w 0x1eda32ec65d0cca 0x13a42f78737085e 0x264c45b88bd1176 0x1fe2365c0ff019e) (w 0x1b2c5f0865d04f6 0x8f407184fd0ba2 0x5f415386f48cbb 0x17b439b46cb93e2))))))) (q (q (q (q (q (q (w 0x22e4274842f0bce 0x264c3db88b71176 0xc5c36580ff019e 0x57c32e823d09fa) (w 0x195c049808d0132 0x5ac32ec6750d7a 0x23435e800f02f2 0x195c049809918f6)) (q (w 0x1974105820e8d97 0x1edc273816b0792 0x14a436580ff019e 0x31ec04686bd09fa) (w 0x24c04c867502be 0x3fc3e6420b8cae 0x2ac44f8420f8fb2 0x1562294c15f020e))) (q (q (w 0x14a4105465d86f2 0x83a105c6570132 0x1af427e820b13ea 0x2cd432b80990126) (w 0x310a105c9450cea 0x14a620b8413072e 0x163232bc37918e5 0xa5416946758792)) (q (w 0x30940e1818d03ae 0x1b2e12d87b28d7b 0x145a39bc27b0bb5 0x1a3c1b4451785be) (w 0x1dc42ed468f8676 0x1dd6358823a8e9b 0x2382495c27b057d 0x251629a853718ae)))) (q (q (q (w 0xde458f89af1709 0x26be1bc85569327 0x18a4f4c0790481 0xc0a031c2270462) (w 0xac4c049f18c8a 0x30924c0c4a3093e 0x15624fac6bd0052 0x18824fbc0290056)) (q (w 0xdcc6384ac18bde 0x1282562c4a3093e 0x10bc4834ac786e6 0x40c07e89c09593) (w 0x2b7e01785589597 0x274c230847509c9 0xc004810a95c3 0x2b960f28aea95c7))) (q (q (w 0x8ec181819912bd 0x31ea4afc6b10cf2 0x2b9e16a82d10206 0x118254cca990c99) (w 0x68c46a4aeb88ea 0x2cee06785e695fb 0xc0a5a6c1990475 0x310e19582710636)) (q (w 0x31c607580f1100d 0x1afa63ac09914f1 0xa9416946bf86e2 0x24c5a04c8981fa) (w 0x324628d85d8991b 0x324e2c383e70b19 0x1dea64ac4250b99 0x2bf4429477b8842))))) (q (q (q (q (w 0x1dee2d2877a95fb 0x101a64bc4210805 0x326645188f706c2 0x245a582cb050d21) (w 0x161c1d5858f182e 0x1f1260bc4210b1a 0x1c37a4c9b84ce 0x1a64ec8ed0016)) (q (w 0x1e9a64fc26504c6 0x1fe2650c26504c6 0x328e438800b000e 0x271c652c32b0ff1) (w 0x58c0b280f10122 0x25c0b349c78466 0x281a654c0f1194f 0xcac4284ca5994a))) (q (q (w 0x4fc5124cab90d6 0x2e7e1978b9e995b 0x1c0bc81770495 0x15c5c34caf8016) (w 0x328a5c3c24d0496 0x3c46054cb1801a 0x9340fb8cae9967 0x32d60a0815f1022)) (q (w 0x32d418a820102f1 0x295c0fe8376996b 0x32cc6058cb51606 0x7e45c34377944e) (w 0x32a465189c7194a 0x271e0758a9083f3 0xcac1bb8b9f03f2 0x2e1a0fcc23d065e)))) (q (q (q (w 0x34657437798c6 0xdde1bb8314995f 0xbc419b833303f1 0x100a0fcc2eb05de) (w 0x10941d88b1b12d2 0x2aae55586209967 0x197c32c8a990c41 0x19943318cb29533)) (q (w 0x16442ae8a989967 0x179450082aa9533 0x24404b81888557 0x32de04b8178996b) (w 0xe0249dc93b0c45 0x148c2ac4cb98736 0x32f629185529977 0x92a154c2a90621))) (q (q (w 0x94265fc1db03ae 0x34416b4c85990a 0x7dc11483149983 0xaa615082a89987) (w 0x3316211842f1145 0x21b40a0813d1015 0x332659c8980998f 0x28c2665c02902cd)) (q (w 0x2bc2666c1070256 0x333e332866304b6 0x334646684bf0fb5 0x1d7a666c12d1999) (w 0x33340b14cd3885e 0x17842ac4ccd820e 0x6fc59c837f05ae 0x33560028107184e)))))) (q (q (q (q (q (w 0x2104669c16b19a5 0x1f3c3d7883d106e 0x334c43b4cd7908a 0x21ec43987b310da) (w 0x199466b832d0fa6 0x25c04281f905b2 0x41c6668cd502ce 0x25c0488ca499ab)) (q (w 0x328c195839499b3 0xe5419588709947 0x4143f94395801a 0xcac66a816702ca) (w 0x3354196882b0fea 0xc7c32847f38656 0x60c36982b109e6 0x2fec578825d0d1a))) (q (q (w 0x2e2c2fa85f30ac6 0x285449a8aa30c4a 0x21f44c287290e56 0x197c32c84bf10ee) (w 0x219416c86650cc6 0x7e43e987f710de 0x33543f9884910f6 0x19c439d8196863f)) (q (w 0x1b4e1d884008d1b 0xc7e3f9831f10d9 0x21b23fac12b02a5 0x7e43e9831f02d6) (w 0x174126431f8fe6 0x59407f81050ff2 0x1ecc133808b02ce 0x1fcc4248b9f063e)))) (q (q (q (w 0x4f4554431f99aa 0x41404b81688fe7 0x33560838a309553 0x32da66dc1b905ad) (w 0xc7c3c882010fe6 0x337e3c8831e99bb 0xc5a670c12f063d 0x244670816318f6)) (q (w 0xc7c66e8cdf012e 0x1fc0428a3099bb 0x1e2c2034cdf820e 0x1e2e33286630cb2) (w 0x338641a832f10a1 0x295e52b832f140d 0x1f12671cb0d1149 0x295a672c7c90bde))) (q (q (w 0x16418a4a5799aa 0x302a66ac14102ca 0x3352673c31f020a 0x33746738a57064a) (w 0x1e8a18fc31f0fe6 0x1e8e25986650cbe 0x295e427832f1065 0x33540b28c6d0625)) (q (w 0x339e02d8b1898db 0x4bc0b1832518d9 0xecc1d689ac99d3 0x26b60bd83168767) (w 0x1c2675c3250671 0x1c60a9815707e2 0x2a02676c02d12e5 0x198c32c83b1084a))))) (q (q (q (q (w 0x245688a849503 0x12fc0b58af095a3 0x33c60de824e99df 0x93a679cafb16f5) (w 0x250a67ac027005a 0xf7c3d64cf78bfa 0x171c10c81cd053a 0x1eb62e4864d0c96)) (q (w 0x33e62c380610b09 0x10da67dc5a70b99 0x144a21ac4350692 0x16410644378842) (w 0x75c0c58cbf049e 0x15742e441d783b6 0x123c5068400997f 0x33fe500835499fb))) (q (q (w 0x15e2680c7730bb9 0x1362681cba115f6 0x16445e24d058762 0x7841d2856a978b) (w 0x34260f685789a0f 0xe961d283991271 0x199a685c9cf0481 0x12cc49e4d0d8c5e)) (q (w 0x343e1e48412927b 0xb54168808718f5 0x255c3334d11849e 0x47a4abc6310a36) (w 0x12cc3e94d1383f2 0xe842b54d1590f6 0x345e195823c8743 0x2b9a68cc12b1561)))) (q (q (q (w 0x12cc3ee4d1b82ee 0x12bc46e4d1d895a 0x1f6268fcd1d0fd6 0x2ac2690c8ad097e) (w 0x22ea660c0fd1982 0x2412691cd1f1a42 0x1d842e34d258762 0x34a6069849e9a4f)) (q (w 0x1f92695c9c90c99 0x236a696c8d7095e 0x348a697c7e9095e 0x3545184cdd99ba) (w 0x2aa424f82d30122 0x92a554c107134a 0x1bcc1dd4d3180b2 0x5dc04881668777))) (q (q (w 0x127c16a80d30372 0x337469181071552 0x2112554cd17094a 0x2aa43e78837097e) (w 0xa404f4aa9865a 0x31c3ca805719be 0x58c0b382d50a86 0x129441580f31a26)) (q (w 0x2440bb482b83f2 0x6e468981670192 0x8f407982d505a6 0x2aa441581f9094a) (w 0x93a415c32d0656 0x7641274aa99a62 0xa141894cdd83ba 0x5045d94285827a)))))))) (q (q (q (q (q (q (q (w 0xcec1ac8c129767 0x80c5c04c138a5e 0x168c67b877e9a27 0x31641044cf79282) (w 0x34ce06e81229a63 0xfa24cfc5ad133d 0x41c56543e980aa 0x347668e8d209597)) (q (w 0x1e9a5cdc5a51735 0x18bc62147a7801a 0x2fe28080be9887 0x336a690c0f11745) (w 0xe546514cdb8212 0x2e4e2d18b92872b 0x30c2371c5030dc5 0x169420e4c3189fa))) (q (q (w 0x2df63068b7c883b 0x4d25bfc50316fd 0x169464b41358c0a 0x1dee27f877a992f) (w 0x342264ac5a51929 0x296c5d44ca38c72 0xaf633182bc9753 0x2fb24b0c33f12c1)) (q (w 0x146134bed8c62 0x317e19e8c5e984f 0x145a52fc50314bd 0x183449e451782d6) (w 0x33260138cc8927b 0x304a568c13f15a1 0xd244d44c1386c2 0x2db631b8b6c9353)))) (q (q (q (w 0x2ee261fc4ff187d 0x13ec26a4bb98a62 0x2fee2978bfa89ab 0xd25aac53116a9) (w 0x82c66b40358856 0x2f162d08bc48857 0x33f24abc5a912ad 0x16b44bd4cd78a0a)) (q (w 0x198633086e692f7 0x31aa373c32d12bd 0x168c1f0495f8c02 0x2e627d80b887c3) (w 0x4d227ec4fd16f9 0x13fc64b41358a02 0x10de27f843696fb 0x311a635c5ad1945))) (q (q (w 0x18a45b44c478b56 0x251e27f894696d3 0x30fa5b6c50316d9 0x27453f4c3f8b56) (w 0xd625e8034992f 0x255a5e2c62b1789 0x14043b149578c06 0x1d8e4388cb08a03)) (q (w 0x328e50085f90bc9 0x25ba5e5c0271795 0x151a4b7c1350bde 0x4ac03845478aba) (w 0x1c6004832701b6 0x2ad206dc4e909c5 0x152255ac9390a46 0xf242944cb18a36))))) (q (q (q (q (w 0x7600e81a899fb 0x342645484230f91 0x34d617482e7195d 0x2d9a69bc3610a95) (w 0xb9c5814d3981fa 0xd8447e4d3b85d2 0xa3416b4d3d9152 0x197c5244d3f81fa)) (q (w 0x15aa524c6650cc6 0x32da6a0c5530736 0x34d40fd8521051a 0xb5c1748d410a6a) (w 0x2aa41258d1705aa 0xd5c5274d43849e 0x3f40bc4a4f8ab6 0x2aa46a180271a8b))) (q (q (w 0x350e68b824f0496 0x92c1278d3f196d 0xa5265bcd171552 0xb9c17a82c9054a) (w 0xd843ff42959a2e 0x38c07e8acb0926 0x1dfc4ff829505ae 0x199432f855d0c4a)) (q (w 0xa5616c8d171056 0x345c14a8cc10ddd 0x1c9c4c288dc852b 0x10941b084051482) (w 0x229c47d88bb0f8e 0x199433182950fd6 0xc7c0fc80731056 0xa546608704852b)))) (q (q (q (w 0x345c0458097013a 0x32dc1278aa91a86 0x2bcc1518338852b 0xbd465b829505a2) (w 0x30bc24942959a2e 0x199432f83610aba 0x2d7c14f8c4e8547 0xa9639589351282)) (q (w 0x24425afcd390019 0x2d0265bc8fd0aba 0x32bc4088d398122 0x2c8a408c3270652) (w 0x32244084b238122 0xa540dc81af0672 0x15c0bb48119a2e 0xb2c548816302ce))) (q (q (w 0x345c14a81b91022 0x20460458982852b 0x26941c24d438f86 0x18402e84171242) (w 0x351e2f085269243 0x2340b38347169d 0x108421788310f5e 0x20ac332850f0832)) (q (w 0xcb414a88411a2e 0x20c420c84869a93 0x13bc5cd85c7106a 0x198c6a484e90c86) (w 0x121e19682951082 0x13a427789871069 0xeac17c857a930f 0x1ebc4c384130ca2)))))) (q (q (q (q (q (w 0xa3420c842f0f2a 0x311c2f285c71062 0x121c41f85250b22 0x19642f685ef1086) (w 0x21144208d170cc6 0x1e4a243c32d052a 0x196432585c7130e 0x3cc0b147938cc6)) (q (w 0x261c41a842b0262 0x164441f8d4909de 0x272c41b84870f26 0x1e245398a1514ce) (w 0x18943bf87810f0e 0x20ac32f853d0aba 0xa5442288411a2e 0x2cbc53e442b865a))) (q (q (w 0x13a427788350262 0x17941638338890f 0x194429183190aa6 0x17b42f78b551086) (w 0x188c2ad85650ac6 0x1cac50a89350c4a 0x197c32c8d490e52 0x20bc3f788411056)) (q (w 0x121c215883d108a 0xcb468b8295106e 0x15e45c5868c8f27 0x1c9c3958a73126a) (w 0x2c2597c6630cb2 0x10840358831011a 0x261428787af0832 0x7e469d87cf165e)))) (q (q (q (w 0xc6417c831d0672 0x19945f68b110f3a 0x20e43f78d171056 0xcb44208591108a) (w 0x1c6c62842f9852a 0x20c43d78c75011a 0x1c6e20c8421085e 0xbe43cc89cb0a1e)) (q (w 0x20f4420882b0cca 0xcb468b8295090e 0x10ac41b8793107e 0xa544238295065a) (w 0x18410442f9865a 0x6a2215c5870b0a 0x13242a4835f0d32 0x197c5aa82a50cfe))) (q (q (w 0x1fbc195882b0cc6 0x21142ae882f1072 0xa7c39389270b2e 0x35243948a150c9e) (w 0xc644208591107e 0x121c32c883d0672 0xa5442382d9106e 0x6a617c832d1a2e)) (q (w 0x7342a48b8f1891 0x193c2f981a90396 0x249c5338a1509ee 0x3524393872d0e52) (w 0x19642ca8591107e 0x20bc41c86630cbe 0x345c4238837090e 0xc6442088450aba))))) (q (q (q (q (w 0xa54196883d0672 0x2c20d4c2f905b2 0x1ebc0468165029a 0x1064210842f1062) (w 0x157419c81a90afe 0x20ac3328663107a 0x20dc24388451082 0xa5442382f905b2)) (q (w 0x20da0d4c32d1a2e 0xd5c01a42a58e36 0x1b145cb826105ca 0x19fc42183870d66) (w 0x73414f85ef16aa 0x165c41f85cd0c3e 0x198c32f857f0b22 0x20e43f7883b0656))) (q (q (w 0x1cb45338845105e 0xa94287872b126a 0x211c24388410352 0xbe441b86651a2e) (w 0xd64158295065a 0x193c130c3190671 0x1ca450a80350c36 0x121c0d482a50a1e)) (q (w 0xbe416c8847106e 0x196414a8841108a 0x345c415832d0cca 0x1841108208806b) (w 0x210c0d4ca3b0e62 0x19f4349851d0bb2 0x193c41f82f7053a 0x197c32c8b1b0b2e)))) (q (q (q (w 0xcb441c87ef05ea 0x198c2e5858f0a7a 0x211a14ac03504a6 0x2a0c50a8295065a) (w 0x1cb453385650c36 0x199428787290e4e 0x2d5442342959056 0x15942b182950c46)) (q (w 0xcb441787ef0cbe 0x299c2e5872b126a 0x20ac332850f0e5a 0xa5601a82530cc6) (w 0x211214fc7490acd 0x211a14ac32d052a 0xd5c2ab42f7930e 0x1f3c0b5898905f3))) (q (q (w 0x38c3c680f31066 0x34ec13681d505aa 0xbd4152882b0cbe 0xcb43d78d17006a) (w 0x6442438a1a8657 0xa9414a82f70656 0x156c19680351a2e 0xcb4420832d106e)) (q (w 0x198c15285cc852b 0xa54196803504a6 0x210424382a50932 0x20ac3328837108e) (w 0x2b4a14ac32d1a2e 0x94c41586650cc6 0x211c41b8487006a 0x20f4422855d1a2e))))))) (q (q (q (q (q (q (w 0xa561968841052a 0x5940b3805f169d 0x108441887950826 0x20dc42082950832) (w 0x345c19683371912 0x40c68d4295806a 0x5940b3805f05ef 0x2b9c0dc81768657)) (q (w 0x28d416582508933 0xb2e5938b8900c2 0x132607e8103191d 0x2d7c195457f82ce) (w 0x1ef413282631a2e 0xd413387b5013a 0xb2c2bf432b852a 0x1ed404e8b270656))) (q (q (w 0x345c217842104ce 0xb2e20c8295006a 0x1eec21289f90afd 0xb2c14a8d17065a) (w 0xcae14a803504ce 0x23540cc892d1491 0x294412880e3115a 0xd5c0308a35134a)) (q (w 0x22646168b271712 0x24413387bb084a 0xd468b882b0656 0xb2e1658419052a) (w 0xcae3dd84251131 0x59a167c2e7059d 0x26c55b457f8116 0x1ace14185208cff)))) (q (q (q (w 0x1d92362c28305a1 0x324c2cf471b9852 0x157448647498b0e 0x34647478d91f2) (w 0x98c1328c9f0016 0x197c38d85cc8f27 0xd4129882b0cc6 0x34377471b8596)) (q (w 0x9941318c9f0016 0x198c32f8a748f33 0xb2c01a82531056 0x2c00687088f5f) (w 0xb9c41dc8f1000e 0x15620edc1db04c6 0x76c68b49879972 0x25c20edc295006a))) (q (q (w 0x2bc24fcc003079a 0x24463e4a498b22 0x23c45af849894a3 0x99413181db1a2e) (w 0x22b20edc035052a 0x29d646d88bf017e 0x76e14a8d3903b5 0x2b4e16a824702cd)) (q (w 0xa5401a8d17066e 0x17a426388a495cf 0x15240bb85190ba6 0x40c07e866306c2) (w 0x249c68b82cd0332 0x124c1ab84910876 0x38c32f876113fe 0x17b4415866515ce))))) (q (q (q (q (w 0x23522e9c1db0e36 0x174c3df87e3130a 0xd40dd826701e6 0x1dac4e58d17052a) (w 0x174e415866515ce 0x1f8c2f4c9851259 0x272c2e9855d0f7e 0x76c41586650ed6)) (q (w 0xd40dd826701e6 0x174e68b8ae7052a 0x10f42c583cf1189 0x163c58d8bfb11ea) (w 0x32dc2ae88131112 0x1c9c2f44af1852e 0x1e4c578849113fe 0x1efc3f186ef11c2))) (q (q (w 0x174c2e685cb0aba 0x20ac33286630cbe 0x38c0ed82cb04a6 0x99c08180fd01e6) (w 0xd412281bb048e 0x174e5738d17052a 0x1dac4e589851159 0x1f64459855d0b9a)) (q (w 0x198c0dd85d30f6e 0xb2c129882b0cca 0x2b9c08380f303b6 0xd414a82671a2e) (w 0x17a62f788bc8ba7 0x2484452476b9172 0x23e4048836104a2 0x24841284af18dea)))) (q (q (q (w 0x17bc4ef89c51a7a 0x197c3b5849315e2 0xa54415832d0cca 0x41c08180fd01c6) (w 0x1c6c2e98d1715ce 0x17343b089ff03b6 0x198c165803504a6 0x1ebc16c82d10506)) (q (w 0xcb62e98d1703b6 0xd8412889211139 0x126447084930122 0x197c19687a71006) (w 0x3f4071882b0cca 0x98c57381070206 0x1d844ff829504ca 0xb2c01a82530b9a))) (q (q (w 0x1ebc16c82d10cc6 0xb2e2e98d1703b6 0x14d43f886b30015 0x3f41658d410932) (w 0xa54132826315ce 0x1ebc16c82d1006a 0xb2e2e98d1703b6 0x1bbc0488b2104a1)) (q (w 0x2b9c08180fd052a 0xb2c2ae85d31a2e 0x1b1429041db83b6 0x5f400587f105ce) (w 0x174c0ed8d410a6a 0x3f4081826304ca 0xa5401a8d1715ce 0xb2e1d8857c83b7)))))) (q (q (q (q (q (w 0xb3a196ca230529 0x3f4140c00d0502 0x59404b82470e0a 0x9941318d17065a) (w 0x76c01a829511d2 0x57c1408704859f 0x9941318097048e 0x4ac382428191d2)) (q (w 0x1262196c1db059e 0x1e4c173832d000a 0xa544748d170502 0x4b416781db006a) (w 0xc846574035859e 0x32c18941db8646 0x298440783128503 0xaaa14ac3210322))) (q (q (w 0x6d429242cf8516 0xa2c607832d9946 0x175e22085d68ba7 0x34d2216c42d1771) (w 0x17bc47946b38a6a 0x327238dc8f111da 0x3438489df0bde 0x1ebe38d80070016)) (q (w 0x1c005800d02f9 0x9fc3d3480f8a6a 0x1f1421288a49057 0x242c2f789069243) (w 0x176454585c895cf 0x197c32c851b0aba 0x15743104a8b8cc6 0x2c86101837695e3)))) (q (q (q (w 0x2c9e537854f0821 0x1632597c0310829 0xf3c4e94b4f879a 0x9a4135882a96bf) (w 0x30a61458310971f 0x30b64158c45179d 0xa2c607802d05a5 0x197c32c8aaa988b)) (q (w 0x128c1cc8b249557 0xdfc2ab4b25893e 0x9c16a4cb98a4a 0x15c1144d178052) (w 0x2a2a114c311062e 0x8ac2c34d3b8b22 0x4041694d498e92 0x36e21d80da9a97))) (q (q (w 0x13da6a6c1bf1a81 0x2e9427b49c99392 0x31725d2c5fb0c52 0x51c5c34c5d84ca) (w 0x2f61b080bc828f 0x12ec5cd8b550c9d 0x250c4a387610f1e 0x31761018c5c9a9f)) (q (w 0x2ee45fd84b10c3d 0x12cc0728abc9aa3 0x9ec1604abd85be 0x18a469585d89aa7) (w 0x2fbc38084069a57 0x1740308b1897df 0xd467487d29aab 0x1aee35d84e69aaf))))) (q (q (q (q (w 0x83a6acc05b09cd 0x28f2107c489020a 0x1f3251ec5a70b4a 0x1c3f0800b001a) (w 0x20742f347e18fc2 0x2c00387249ab7 0x5e26aec8e5001a 0x328a6afc00d000e)) (q (w 0x358e1748d61901e 0x359644f81a31099 0x359e2d885ad11e9 0x35a602980351059) (w 0x22fa2b4c7470ad1 0x21223a3c8990762 0x127a6b5c035065e 0x12fc5b54d6d81c6))) (q (q (w 0x82c43687d31adf 0x236c6b787e89ae3 0x1c4054d6f8416 0x24aa6b9c00b001a) (w 0x16ac369492b806a 0x35d625f850e8da7 0x1bba6b9c8d31ae5 0x2384005800d000e)) (q (w 0x32760068c9c9aef 0x273e11f89cf0805 0x1a426bcc3ab0af5 0x2c9427147758eea) (w 0x3432592c45716c2 0xb6419c4b61806a 0x121601a84849a1b 0xc5a6bdcc7b093d)))) (q (q (q (w 0x524103858d1a8e 0x7fc6144d4793a6 0xccc1738d631afb 0x36060f2823a9aff) (w 0xb5a6c1c3a702c9 0xb12665c1031996 0x165c326427984f2 0x179439d85ed0ce2)) (q (w 0x7ca6c2c5190a3e 0xd418183050096 0xa3459d82d283e7 0x2cee63d8b3a860b) (w 0x1cda1f9c3f30b3d 0x16b445047378882 0x16446354d878b66 0xc44163824a9b13))) (q (q (w 0xc8c0fe8c289b17 0xd4674886683fb 0xd842d784049b1b 0x18ec4a584d89b1f) (w 0x252e0cc8d4089b3 0x794104823b0316 0x148c3988a3b00c2 0x3646119865b0cbe)) (q (w 0x31326c9c0b10f6d 0xb3c14582950ba6 0x8cc01a8a5710d2 0x365e10589429b2b) (w 0x213a6ccc53d1316 0x2ea42a588150346 0x20c1a583571382 0x2f642078413177a))))))))) (q (q (q (q (q (q (q (q (w 0x96c20c88950f6e 0x15742e485c71736 0x22b429e898b0466 0xaac3cf8ca2902b) (w 0x255440a88b68f3f 0x36643b0820b0cce 0x18ac2b6898b1b2a 0x15cc28c83ab117a)) (q (w 0x15ce28d88b90a7a 0x163c2b785851169 0x22d22b7c3ab0a32 0x14640f285750b1a) (w 0x26a45bc45758756 0x22dc20c8421112a 0xb742cb867c902b 0x6c16188bd05b6))) (q (q (w 0x200445783f706d2 0x225421088ac86d3 0x172467d838906d2 0x274458e87610a96) (w 0x16c411d86ab0d4e 0x182c0d1823314ae 0xda645d855d109e 0x328c2fa826f12b9)) (q (w 0x19c414b82db117a 0x15741b4825904ae 0x8cc52b8801115e 0x22ec427860b0346) (w 0x18a44ac862086d3 0x1fc59e8a308713 0x25660798d2102ce 0x22e4434828b0f3d)))) (q (q (q (w 0x1e7e45e86290c5e 0x4c403f8acb02c5 0x322424c495d94fa 0x344c2ef498b9646) (w 0x18a431788b910d2 0x17bc2fa8c4e8bbf 0x193c328821b1353 0x2f6601489c0967b)) (q (w 0x1634125824d079e 0x21a46518203051e 0x18bc2ef88b91156 0x177e45e86290c5a) (w 0x22aa627c4f10561 0x13bc2c28d138792 0x80c6a44d958b1e 0x177e31785df10d2))) (q (q (w 0x59a636cc6d02c5 0x3cc66a82d517b2 0x3dc6164bd994c6 0x161c67c81ff1382) (w 0x2582531ca631162 0x25865d2864f0be6 0x72c133823b1065 0xa7425a8bb90672)) (q (w 0x19143108cf705b2 0x79406089610632 0x161c27789510366 0x163c2b788ab0f6e) (w 0x10a42138815085e 0x22bc44085cd0b92 0x157445a85191002 0x299c45e88ad1176))))) (q (q (q (q (w 0x25f4391866713d6 0x279c49a8ba1142a 0x168c105853d1322 0x109c5f440c1916e) (w 0x12ec2f78c488adf 0x19163128621096a 0xa64192830310d1 0x79425d8bb90672)) (q (w 0x163c321858719ee 0x13c445588150b8e 0x14644008b3d09de 0x28543488679116a) (w 0x73416c82531742 0x199c533856f0c8a 0x168c10589e7126a 0x22dc2ae88ad117a))) (q (q (w 0x22bc29e89911176 0xac24b0c0c11102 0x26a467b84b50976 0x258414e82190306) (w 0x3042b78645039a 0x199c4f38a67126a 0x264440088af1102 0x22dc2ae85a30a7a)) (q (w 0x22f4456820b1176 0x177e2ef88bc8183 0x1d840238a4116f9 0x84444a85c703ea) (w 0x161c3a483c90b1e 0xda40f285750b1a 0x1a8c2ef88330f3e 0x1cec34988150dbe)))) (q (q (q (w 0x22e428f88ab0e72 0x304314862d0c5e 0x14f428c88ad117a 0x22dc2ae85a3116a) (w 0x8bc1bb40c19176 0x80c2c387491a92 0x2345658166845f 0x163c44a87b719f2)) (q (w 0x17342e48421085e 0x2e443b54369915a 0xc345ec46df8bda 0x348c07982d302c6) (w 0x2644310894105b2 0xc3645d855d0a7a 0x2576277895d1155 0x34744ae8b090c95))) (q (q (w 0xda412d87b712b2 0x1e2450a8a671396 0x1b7c18687810f0e 0x8bc4198a57115a) (w 0x15742d1853d117a 0x21a433286591176 0x22d445b80c1006a 0xa2c43440c18a32)) (q (w 0x1e0615f884e861b 0xce40c182eb0392 0x179418c821904de 0x17b42fa82b11622) (w 0x188469184b50a0e 0x200445788810c4a 0x2f1421384291176 0x256612988ad0416)))))) (q (q (q (q (q (w 0x93420981e51af1 0x20742f5495d811e 0x20c04489c11346 0x152c4348357082a) (w 0x15cc2bd823503da 0x1724129895d1066 0x25543a888950f6e 0x1064210842f14ce)) (q (w 0x82c4568bc50cce 0x146445e862b0b22 0x16a42b6853d1322 0x1574060851b1172) (w 0xa3c61e40c19176 0x30606088b68a97 0x15ce01a8ce910d1 0x207644a895d0f6d))) (q (q (w 0x7d2060c5730181 0x6cc6894047808e 0x13cc27886e483eb 0x8440f2874892c3) (w 0x7ce0f9830314af 0x902584c3cf0b19 0xb42023c23b008e 0x81c5c04bd98556)) (q (w 0x25dc6078ca3175a 0xb3c5c8828b16c6 0x2fa627788aa9703 0x313a5cec4bb1739) (w 0x36543264c2d89e6 0x200a27bc5ef09ee 0x163c67c4c3d8506 0x7940c887489893)))) (q (q (q (w 0x9bc06a83030522 0x22e2627c5e50bc6 0x22ec4cc85fb1702 0x27041468bd899ab) (w 0x1564554824f0056 0x30445985190376 0x11c42f78c4097b3 0x19342e4838f07be)) (q (w 0x16842c88b1b1622 0x17d4346438f8c56 0x6f45ef4c418bde 0x92c5548c8097bf) (w 0x5c0d64c819a82 0x2d3a00bc23b047e 0x35418189c103ca 0x6b62f285e304de))) (q (q (w 0x1daa5a7cbe50475 0x3504310826517b2 0x14644d881bb0ab6 0x344e45d80c11166) (w 0x35e632284270b9d 0x36562a98cdd1a81 0x213c3b3c7670585 0x2746ca81990376)) (q (w 0x1ae406088b30a32 0x169444a85a71066 0x82c45e862f1286 0x2746ca4d99916e) (w 0x366e28c80c11166 0xce445c82af0359 0x200c0f9824504f6 0x19c4108831d0e92))))) (q (q (q (q (w 0x6ec42782dd05b6 0x366416c8d9b0362 0x225439d8bdf0d46 0x169445a851d1066) (w 0x1b244a185a10b4e 0x22cc28c8801115e 0x22ec45b820b0182 0x19120d6c8bd0c5e)) (q (w 0x143a6bccd790b2a 0x36666168c399872 0x35e42b185bb0b6a 0x16d62d0851d0e72) (w 0x22e46c2831d0ce1 0xafc495826f04e2 0x156c2b285530332 0x200428e8d790e76))) (q (q (w 0x1a4436188b30a32 0x1d843bf878f0b6a 0x22dc45d81ad0e4e 0x220445780c1115a) (w 0x16ee10588bd0c5e 0x1edc4aec26712b9 0x10846cec42f112a 0x16ec2c88b1b0832)) (q (w 0x2d843a88d13109e 0x1d843bf878f0b6a 0x22ec31781ad0e4e 0x220445780c1115a) (w 0x367e45e820b116e 0x161c620858f174d 0x1a7400b81e503ce 0x1cec2b18565185a)))) (q (q (q (w 0x14746bc85bb0e72 0x27ac28c8801116a 0x1dfc3c785b516c2 0x18bc0d687270ec2) (w 0x22bc06088ad1176 0x22f410588b71102 0x17222ddcd9f1066 0x16ec2c881ed169e)) (q (w 0x2d844f58d9f1066 0x146445788810b6a 0x22b410580c11166 0x22f431788bb116e) (w 0x1e3c3bf87610e4e 0x366c41945b5835a 0x22dc2d288950b4e 0x186c21485ce8b77))) (q (q (w 0x165c328864d185a 0x19c22e7c62f063a 0x20ca5a7c2dd05b6 0x22cc2d385bb0376) (w 0x31ea2ddc8b70182 0x3654168802f15ba 0x366e0dd8c8b0ab2 0x156c63d8c490b91)) (q (w 0x154c16a82d1005e 0x14ec3384c498ab2 0x7942c3858f0f3a 0x20cc62481990476) (w 0x16ec5b089eb1b36 0x1cec2e78b4f109e 0x220445a851d0e72 0x22cc28c8801115e))))))) (q (q (q (q (q (q (w 0x22f4456820b0182 0x1e3c3b088bb116e 0x16ee2da82d9035a 0x60c2e7cc2d174d) (w 0x10a418e85650c36 0x2c6c1c7879d0b92 0x16d42dd85a10b22 0x18bc0d687610f1e)) (q (w 0x30440088af1102 0x22dc45e88ad0416 0xbc0b445b59176 0x1d245e1830f13ee) (w 0x35040c6818b1946 0x146406088b30ab2 0x60405d827c8b77 0x66402382bf0586))) (q (q (w 0x22e45c0884f0b76 0x1a9c35c89430c52 0x1adc35188bd0416 0x169c060851d0e76) (w 0x21a445a822f1066 0x9f645b85190b6a 0x12d45d385950561 0x1b7c45c86230c52)) (q (w 0x22f461688bb1702 0x22e235bc881115e 0xafc314826f1946 0x1aac4f589d10cce) (w 0x62c3a481e50476 0x1adc4278c21031a 0x156c2b185530332 0x9f43b0877f1af2)))) (q (q (q (w 0x8bc39c88330b4e 0x22bc44088b50a3a 0x82c06088b30a32 0x22ec45b88bd115a) (w 0x270213ec5b510d2 0xc54631841300be 0x8ec12081e500e6 0xdf40cc895d1066)) (q (w 0x22543db85530aa2 0x108421783190ab6 0x2c6c1c785c90832 0x1d843c786b10ea2) (w 0x16444a186910cce 0x22bc440862b0b42 0x82c06088b30a32 0x22ec45b88bd115a))) (q (q (w 0x8ea1c7c5b510d2 0x213c0cc8b4f14ae 0x18a445c8b810b76 0x200445786a71286) (w 0x9f445d88bd0416 0x169c060851d0e76 0xe3c45a822f1066 0x22dc28c85b510d2)) (q (w 0x17242cb8b4e8b77 0x154c624855b109e 0x22cc28c8801115e 0x22ec45b88bd0182) (w 0x295c02346b785b2 0xc42a840478476 0x1724103855b1382 0x2d3c10885970e92))))) (q (q (q (q (w 0x22ac5c0854b109e 0x199c314862d1172 0x1adc0cc804713d6 0x1a8c2d385bb0ec2) (w 0x9f4117873b1066 0x21a41c788b50a3a 0x146440088af0b6a 0x22f410580c11166)) (q (w 0x20ca13ec8bb116e 0x1d245ec81e5002e 0x35040c581c703ba 0x196c45985190aa6) (w 0x1a7445c86011332 0x9f42fd81970e76 0x5a21c7c0c11176 0xb341468a3100be))) (q (q (w 0x16343a481911946 0x8ec12081e500e6 0x6640dd81bf1066 0x3044598519071e) (w 0x17ec45c89990cb6 0x31221c7c8bb04fa 0x16d62a98d4103c2 0xac425a85f30c4d)) (q (w 0x16ee67d856f0852 0x30b428785bf0c95 0x16ec2b186150c1e 0x1d842da81bb1066) (w 0x1a9c50a89351396 0xe3c35486ab0d5e 0x22cc28c88af1102 0x22dc45e88ad0416)))) (q (q (q (w 0x1ce44cc86530cb6 0x22ec13e85fb032e 0x7b400b45bb8182 0x174c5ec88691066) (w 0x6340e381dd03c2 0x22cc28c85531a82 0x22e430089990cb6 0x17ec0cb873b0d3a)) (q (w 0x22d406088bb04fa 0x298423b85f88c2b 0x21a423bcb9116c6 0x20cc11d81e503da) (w 0x146430a81990376 0x266432d80c11166 0x22ec13e85fb1172 0x30b43254615916a))) (q (q (w 0x2c6c2e484290c1e 0x1aa43538a150ec2 0x220445a85910c2a 0x22dc45e88ad115e) (w 0x65c39c86530cb6 0x30445d827d0bf6 0x185c3b083688c2b 0x18541c785bb0d4e)) (q (w 0x146413e865b1332 0x270213ec8bb116e 0x178c5b880d5079a 0x17b43b583d70bca) (w 0x22bc44086210c8a 0x22b406088b30a32 0xda645a88bb117a 0x13bc4998b791155)))))) (q (q (q (q (q (w 0x86412e8b3d0f6e 0x1e741b481cd0ce2 0x21a40d6877f0f1e 0x225439d822f17be) (w 0x169445a851d1066 0x16842dc85bd0b4e 0x200445786550cb6 0x22b406088b30a32)) (q (w 0x9f445d88b7117a 0x15bc1de889484bb 0x1e1c5e18a6706fa 0x156c0c586210e92) (w 0x15642a98d4106ae 0x328c13782bf0332 0x95c33889a9052e 0x20cc370884f04b2))) (q (q (w 0x8bc39c873b1702 0x21a445a851d1172 0x6b431586290c5a 0x146440088af1286) (w 0x22b410580c11166 0x9f445d88b7117a 0xda652086b904ba 0xf340c58d4d1381)) (q (w 0x22d444a858d0e92 0x15d40f6823716fa 0x21a418d830303ca 0x328c137828b051a) (w 0x96412b8671052e 0x65c5ec873b1066 0x194c4cc85fb1172 0x22cc28c8801115e)))) (q (q (q (w 0x22dc45e88ad0182 0x1b2413e82531176 0x95c5a742379482 0x2e0439d8833109e) (w 0x22d428e88b9045e 0xda4315862910d2 0x22bc11b8943035a 0x82c06085191002)) (q (w 0x9f445d88b7117a 0x15bc32241ad84ba 0x152c1e789c0846f 0x22e4455886916e2) (w 0xf5c314862d0c5e 0x12d430c82b1174e 0x1544616850f0062 0x158c2e085c50aa6))) (q (q (w 0x147439c82370ab6 0x14644578881116a 0x22b410580c11166 0x9f445d88b7117a) (w 0x1dfc3b0872704ba 0x17b42e74237835a 0x256439c85e50ac6 0xafc45c819704de)) (q (w 0x21a464081991256 0x22cc28c88af1102 0x94c45d88ad0182 0x16442b6878f04fa) (w 0x18ac34886c3116e 0x82c12e88bd046e 0x6b43bf8d13109e 0x25643b5862086d3))))) (q (q (q (q (w 0xe3e45d88b7117a 0x7dc4e082851005 0x76c13783771456 0xda40d881bd057e) (w 0x94c4588d13109e 0xe3c2ad85530332 0x22f431586910d86 0x1e3c11b820b04ba)) (q (w 0x146413e81ad0efe 0x1e02142c0c11166 0x60c19c829b05d6 0x19346918c2d0632) (w 0x95c6208949174e 0x154c0cc82851066 0xe3c2ad85630aca 0x18ac2c886910d86))) (q (q (w 0x20044578881046e 0x82c06088b30a32 0x22ec45b88bd115a 0x1dfc12e827d04a6) (w 0x30b211bc1ad0f1e 0x170432786270976 0xa2c434879d0636 0x310433882971946)) (q (w 0x1cec419825904ae 0x22e40cb8bd90e72 0x8dc32989990bf6 0x146440088af1102) (w 0x22dc45e88ad0182 0x1dfc13e82531176 0x1daa11bc1ad0f1e 0x1934137827b1b0a)))) (q (q (q (w 0x2d3c10c859703e6 0x1a44427867905b6 0x8bc2ef8d9b10d2 0x146440088af0466) (w 0x22dc45e820b1166 0x6b43c7825d1176 0x9f411b81cd05b2 0x147439d86a3116a)) (q (w 0x12ec30f41f38182 0x1e7459e85c1185a 0x18a432642858c5e 0x2e0453188b90b1e) (w 0xb843ec828510d2 0x3104338884f053a 0x7cc4198257169e 0x22d428e87390e76))) (q (q (w 0x146440088af1102 0x22dc45e88ad0182 0x6b43c7877f1176 0x9f411b81cd05b2) (w 0x311c20c8d9c83e7 0x22dc2c888ad178a 0x22f431586670ea2 0x8644e142858416)) (q (w 0x186c5d3864d185a 0x187a1b4c1cd0ac6 0x95c6208ba70a0e 0xda45e282851066) (w 0x22040f9862b0b22 0x82c0608801115e 0x22ec45b88bd115a 0x1e3c3bf876104ba)))))))) (q (q (q (q (q (q (w 0x9f411b81cd035a 0x161c67c830a83e7 0x163c2c888b50672 0xa5c14e8ca30c9a) (w 0x1cec41982570ce2 0x184c45c819717b2 0x7cc32989990bf6 0x1e3c11b82d9039a)) (q (w 0x22ec13e8253035a 0x200445788bd116e 0x3062b980c10a32 0x8a20d6c12f18a1) (w 0xac63d41f38402 0x33745548c8b05a2 0x15646a081dd03c2 0x1daa114c9b10376))) (q (q (w 0x8de43485ed189e 0x156c2a085531165 0x36043a4425d8332 0x30842a9818b0332) (w 0xe3e09d8b9484fb 0x15e443481e508ed 0x18ac2d380c11b12 0x81434a43bd8b22)) (q (w 0x13bc1c788aa88ef 0x23c3db438f89d2 0x106421784150a0f 0x22e43b58c668a83) (w 0x343a2bac8bd0c5e 0x10bc44a87b7011e 0x5f22ddc4190842 0x1edc68780890106)))) (q (q (q (w 0x1064210842f112a 0x162c57284128b7b 0xc5409281f48b9f 0x6ca0fac3ab0b06) (w 0x148c45c45e3824a 0x184e45d89910bf6 0x153c12080730829 0x22453c46158332)) (q (w 0x185e039899c8113 0x1882313c54f0cd5 0x279c33c8935046e 0x22f4434862f0d22) (w 0x19160458164846f 0x15742a3801d0a91 0x93c04389c0803b 0x1a5c0d540879552))) (q (q (w 0x1a56102824c8cd7 0x23c1c0469795ba 0x93c1cd855913ee 0x13bc4bf88aa8d4f) (w 0x19c5ff46ab89d2 0x270409c83cf0102 0x1abe27786ab1156 0x270235bc74b0efd)) (q (w 0x3442043c087037a 0x1d2e0dd86e19552 0x22d444a826109ed 0x24ac2d085a505b2) (w 0x1dc4361878f1742 0x22e42ba87791506 0x22ec456820b0182 0x314227bc8bd0c5e))))) (q (q (q (q (w 0x22ac26c8781824a 0x2dc45bc81e50756 0x82c0478933049a 0x22f435381bd0d5e) (w 0x186459f44d9915a 0x16944a38ba1046e 0x22ec10584d9112a 0x6f4357862f05ea)) (q (w 0x213c27b88ad117a 0x8de35381990452 0x3440648c611005 0xc6419c82ab0542) (w 0x251c30e8d4e8193 0x8dc44a82dd0b4a 0x1abc04380c909b2 0x82c40088810d2e))) (q (q (w 0x6c40de88bb115a 0x213c27b88bd0c5e 0x21e35381990452 0x1064210895d1129) (w 0x2d8453387511636 0x21c45a85a10b22 0x22f4456820b0c5e 0x3263a88578810f)) (q (w 0x18ac2c881e51a05 0x76c45a83770b42 0x6c40438869045e 0x82c06088b10d4e) (w 0x150444a4087917a 0x17342a3842106ae 0x168c0608a6712aa 0x177c45a42378aba)))) (q (q (q (w 0x199a26cc8bd0c56 0x22b410585a3046e 0x2744c144f79176 0x177e27785128a83) (w 0x1a9e5ef85411381 0x22cc357c5a5112a 0x24ce34b84d909ee 0x270448b85411129)) (q (w 0x16141ab80310756 0x156c2c785510aa6 0x299c37f85cd0b96 0x82c34b89330cce) (w 0x22cc04387b7085e 0x24ce45684d909ee 0x22d2410c5a11041 0x1edc21788211266))) (q (q (w 0x22f4456820b010e 0x21e26c84f71166 0x10bc6a488211169 0x99c6a087b7048a) (w 0x13dc459808704ca 0x22f4456820b09b2 0x2ab4313824c810f 0x12d45044627811e)) (q (w 0x9d45dc874b1267 0x20044408575109e 0x2e843b885d9115a 0x18a445d876b0416) (w 0x1d2e06088b9117a 0x80c62e81db06ed 0x2fdc2b1874a83b7 0x299c49a85cd0b96)))))) (q (q (q (q (w 0x1694210866713ce 0x22b41058627112a 0x22e431488bb0ed6 0x21a445e80870a46) (w 0x93a313c8b103b6 0x254126474b813a 0x15040be4959840a 0x1d2c0de895912bb)) (q (w 0x6ec49982d0933b 0x213c13782751772 0x2fdc2ba85d90ac6 0x1dc449a85cd0b96) (w 0x199c5d089e714ce 0x10bc4ce88950b4a 0x76c43486270f6e 0x148c45c876b0c52))) (q (q (w 0x30440088b11102 0x22ec45e88ad0416 0x1d4440e4627810e 0x199c20c8421085e) (w 0x168431585911042 0x22b41058627116a 0x2ec420b4627917a 0x257240ec09b06fa)) (q (w 0x11de2d2889508ee 0xfa427c894f02f9 0x105c1f18a71079a 0x153c123841515b6) (w 0x99c131833508ee 0xfa62d28895103a 0x2fec25a84f10a1d 0x299c4e585cd0b96)))) (q (q (q (w 0x18a41f4866712fa 0x200444085231172 0x21c45d88bd0416 0x22b413387b7085e) (w 0x9941318803052e 0x18ac41043e98c4e 0x10bc1f488b508ef 0x82c31382670f6e)) (q (w 0x200a1f4c8bd115a 0x9941318311050e 0x15240cc824b066a 0x16ec2e68761124e) (w 0x18b443488ab0406 0x157411b84f716c2 0x22cc29285270b46 0x82c060808707d2))) (q (w 0x21e45d88bd115a 0x108421785071129 0x15e453987611636 0x304125824f03ca) (w 0x2378b22 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,556757449782777159774275282973507859963922),(11,50184320141681686332046676450519367720),(14,487333201014092725385218275528382580375592),(15,130868802688602808906743815),(18,109412682498185),(25,693282995252667918627511648273),(26,516155),(31,977373487780929670),(35,411110617750262490985292762503424583786534),(41,95663820357678),(49,8744666513181148037259),(56,99517346242704),(67,64683988241295343398404144),(68,1040445877024596103),(92,1282437145588709876344517400990511179273355296),(94,2096703839156378508813537338576752552196184090852178018338),(95,12618090910408166268950),(96,14362107990),(100,128452869835063674763231274),(107,127006881923177),(109,120406858768467),(123,100616656593031),(135,12550815898),(154,12618090910408166268998),(163,8080516174183870578843),(173,1728659),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(203,194621209362531),(212,73450951463264431780536494),(213,10847144907794660253702),(214,13893066897),(217,12765709902292852490266),(224,819750800968704134),(225,1035923583082487942),(226,1035927981128999046),(235,1053944579802652841),(237,8671010171514288210095),(247,896305464738879200474060775435),(248,10994520702001000833034),(249,842270998598623371),(250,470989846495591896272221724942174348124246),(252,12416393279),(254,1094477526070567051),(260,837765199746654346),(261,95),(262,1053944578930204810),(263,968357492902936600),(271,128452353101016640017219596),(276,127008761110703),(278,8117486211428514922634),(279,129207784399023),(283,2386419324109318614133727196261091695668150320),(286,1490998),(302,8338892157064963604519),(304,12349472829),(316,767558489956276409755230191635),(318,411100150018960870423884665908928539131951),(320,846779546229465235),(322,7464456625375487393966457008865342),(328,837769598330101906),(329,1089971177462849682),(330,8633918500243850543278),(335,2434149150677748454006948261855266),(337,2454451367623817491130021256298518),(338,1040427179018166318),(339,73450582456316567458594962),(340,102816753819818),(341,133605830893746),(344,14942313105852063088706),(348,8486475169637231820950),(350,874016801191291753827765051447),(357,896305464738879200475201789994),(359,1094498966815842487),(374,309520677191744295699076333600),(379,828762946884747402),(380,127558852329543),(381,1040456873416392902),(386,1099011912090706067),(389,851278747542053002),(390,8966081490760426504250),(399,14429921343),(405,927820695659610193),(406,73450877442072918235619495),(408,1842006886103564334),(419,1058460275534053515),(436,156329210795198338357310312270147564588201739098114916410703880226),(437,8670987639222433071242),(438,12027736550504451858438),(439,1094493471136465043),(443,846779546095444138),(445,1026938926433427591),(452,20771641897890264729608442149666799672),(455,581896503633272400235494875222),(458,6863008549519725232191),(461,127008761258150),(464,15638077608),(466,1094503917571219657),(467,10335936647),(473,2028466291749516073564784185065478),(476,12175256455500821782538),(477,17614299378252118969355661541422415882),(478,60152495994414712645222898635704549423),(481,133602609111139),(483,114852565098913881226182741),(493,100949364644907249755070534),(496,4103505916690493054526937070523963172245274690),(498,73450951463264434129682638),(501,13624262795),(505,15906209933),(526,13577366650333038239821),(533,8707921672960638042284),(534,20771479616320842147974504603294384145),(536,579421832554398342737652990090),(537,1026937277300465809),(538,14027440272),(539,12987016787981905813536),(540,1089990971155439762),(545,1532082),(547,12470404365078758055954),(548,12470512451469814947858),(549,12470512453668838203410),(552,936862535503962251),(554,819750800968704143),(561,1040450275608486035),(563,12550750362),(571,309520677302469797786337919024),(576,16443482301),(578,302093036956018486206422990874),(579,6752292026038845415470),(582,1058466873409495179),(588,828762948495360138),(611,13893157003),(612,824254949210833034),(618,240188176272891670371462545434),(620,1017931175274963030),(638,12618009843415447429145),(640,8377150211930747717907568852140119),(651,299615645461932318729022152721),(654,194620672491619),(655,194621209395299),(656,16242262243),(658,15705358563),(659,16242229475),(660,8412701699742960402574),(669,13577348635934796931113),(672,13892968595),(673,117659421843502),(675,886401642488316187993707397190),(677,1094498968963342483),(687,14020628946655629901916),(691,13282196222757367775272),(692,2434166482744992868098160277864488),(693,15638003880),(695,111225787599531549473382477),(697,14362001471),(698,7505090781012128173840670581547063),(703,11745280145),(704,13614246630430757077054),(708,8670987641972487217325),(716,2454463750953809599534918059819040),(717,13429788193594314162220),(719,15906472108),(730,7464508635786083680057941476360240),(734,4766928347832562600224577771192401),(743,50183144071441726240949292114343493679),(745,73450877460089516103991465),(747,916112505662633731795905634391),(751,106390084249006641771053088),(753,12765845025675239186506),(756,963836848563445846),(763,4192708897484716978948441061965146411800002626),(764,16443408564),(776,1040450275608043655),(777,1058470721364090966),(778,50183042639586667353873461992743108655),(779,114363101437967),(802,11745312913),(811,69823804979453883109982342),(814,1040455773166624934),(816,20771662187727206311753767545383616574),(819,15643388478538807754814),(820,14351864145614343323654),(821,14352026281799475060742),(822,14942159955973048975366),(823,129659876868988179732037639),(824,15089887040847405711394),(825,127243796441494256620191782),(826,1058470171944542378),(827,2474746158743814272607990684565536),(828,3547451),(829,2535581007247571375893920432644156),(830,14315123789751604543522),(831,936862533691826311),(832,3350797),(834,3547417),(837,14647165183078376472610),(838,282281160255261575416230772770),(839,247614002861602096447494873094),(840,15938536383718160580670),(841,3187043),(842,1058442681200525451),(843,1058470169058599051),(846,3350823),(847,2028384577127457100133599765872650),(849,3350827),(850,3219811),(851,69823804974950283012554838),(853,73450139410150141262012502),(854,11179276412701096263742),(855,571996610354648582908130746454),(856,3547439),(857,8375655076012326510764),(858,1094495119531794579),(859,113945759999688124666757162),(860,3383607),(861,120410617364619),(862,599232499111764944048062873734),(863,1040450824827379878),(865,3547447),(866,1094475876803190950),(868,3383611),(869,6862837375892594237487),(871,113643491687329513744031769),(872,8929282601847367581903),(873,100949253964441708053258310),(874,3219795),(875,80273610948675),(876,3252551),(877,1040449725315375251),(878,14647165200672710262850),(879,68312204856963839812345942),(880,6789226074625692450961),(881,100949254004974105169363023),(882,15052993570294320398402),(883,71948197688348574202777934867376496682),(884,3318099),(885,80273610948709),(887,1035908187906162790),(888,1094493471136735379),(889,12212194965348715659298),(890,1089951383434608754),(891,262466865186225991416331452422),(892,108205022599515166275854434),(895,3481935),(896,3514703),(897,851282596369686674),(898,80273610948720),(899,1040456873416532166),(900,80273610948728),(901,14765744330),(902,292183169117072673797571133462),(904,3449175),(906,3514711),(909,16242221173),(910,3416411),(913,3514715),(914,1053922586415644778),(919,100949475365906288218857546),(920,1094504467595583690),(922,34156139369260888311283782),(923,7504793646388295530868210397569079),(926,1228939),(927,2454458798286921186300601679102022),(928,1040450275608510671),(929,6774859662701926677460795519533135),(931,981897975645864011),(932,129207784276138),(933,113811266068646),(934,126035018231867612016033842),(936,3481963),(942,13466573562360965169186),(943,2454451367624149564049094705676313),(945,837768498281513018),(947,93696990426909539201114150),(948,122408203798455938494070850),(949,1089988765688963158),(951,8597223195222067519686),(952,3416435),(953,3449203),(954,2474746158743703448004168880832550),(957,34156139369260888915304480),(958,2454463749140420897131272318943270),(960,13892722715),(961,837771247731761298),(962,8965964399367460831366),(965,227808473316528056540720521230),(966,1089997561312190569),(968,1532046),(969,1026919682966675598),(970,113809252540462),(972,8486529193589360418918),(973,8633913992245169733770),(974,14020088512500382261301),(975,69521573520033431512113238),(976,896342341883292443312474710090),(977,309521584070549423609587621913),(978,871547570905799729630734385232),(979,1026919683100868776),(982,2329668603827992449123508991316224334333540157312899424290),(983,1089970077414260853),(998,684627416971264024),(1008,810742502202212376),(1016,129204361674891),(1017,14429937811),(1018,103364026327180),(1020,837749804301860922),(1021,7896026202252887867535),(1023,927821796849270862),(1025,963869287847886934),(1027,981864992377716826),(1029,80273610948704),(1031,124806650757288),(1032,11745255569),(1034,581901340037671297669499895889),(1036,8633918497494601515146),(1042,7342534367140935344304050072412187),(1044,98967590600828),(1045,8412557571359201657000),(1053,98967590600824),(1066,1062978718233125003),(1072,819738151819616310),(1161,3039575),(1162,783705507583754289),(1163,12322934001327489499206),(1164,126457662546031),(1165,13208400242012188368963),(1166,13208400242012188368931),(1167,125359158403281),(1168,8929151952371149840465),(1169,108203325463028289376108614),(1170,15436464239),(1171,3383655),(1172,128657491705979),(1173,93696104969681552993083430),(1174,126451421356128),(1175,126454038577241),(1176,10201464921),(1178,3449209),(1179,2474746158743703448008567464280086),(1180,1094503917638443206),(1181,2454463750953551331605987732160544),(1182,36574286111353832382849049),(1183,2454463750953551331603788172034080),(1184,13872496542763753201752),(1185,15237560108917197619262),(1186,125908511481958),(1187,302093037066712479041694851134),(1188,2474753588802602672452393478111288),(1189,127008760987687),(1190,2474746158743814272605791661309984),(1192,309520677191744295698673778750),(1193,1035907085978312785),(1194,3481959),(1195,34760565381074805980643366),(1196,1058459723698135179),(1197,3088695),(1199,4685796227187585439156907138277398),(1200,123315045737123898500644930),(1201,972895730972352647),(1202,1026940026280878283),(1203,8412692695292820635790),(1204,3023183),(1205,108203325476542386793103430),(1206,1094475876802961555),(1207,2535600817613520704664396290900024),(1208,8486466158039661658246),(1209,1058448728514674830),(1210,747749032988717620942231429162),(1211,1094477526137757846),(1212,828762948495417479),(1213,2535581007247054731934273276076046),(1214,15790962431128484167742),(1215,133605428519059),(1216,8486470663288824971407),(1217,1204366),(1218,106389641527148872540037137),(1219,8523413693231168536710),(1220,292183168969494213759305252886),(1221,101167352119471),(1222,15435948139),(1223,109416162046433039307325482),(1224,15436791927),(1225,8523422700980246069390),(1226,117659422089262),(1227,12214788183),(1228,14362787959),(1229,15436529783),(1231,91277847263391892245962766),(1232,1044962120431952007),(1233,1094477525801844870),(1234,118209782169742),(1235,2028466290842674116885172300431366),(1237,111527760786504077349240870),(1238,6899847980176219652230),(1239,1044962121573064870),(1240,1044962122311065775),(1241,15200554017583746711632),(1242,12550815914),(1243,14429667481),(1244,14429659278),(1245,114363102445713),(1246,1058448728716075162),(1247,13892968602),(1248,963850593868234838),(1250,657604169671082030),(1251,1253523),(1252,13688047119174080364604),(1253,3514721),(1254,6287839149721816348717595582750742),(1255,18278791686639621810442803507880083470),(1256,3449143),(1257,986403780672577675),(1258,3383643),(1259,124825834121800005653610555),(1260,119859250683962),(1261,2842939),(1262,2580791),(1263,80273610948732),(1264,302086689431369227345535959066),(1265,2028448957264014187371642338213922),(1266,1040449725382910154),(1267,15495814525949131341886),(1268,747749032103273901555815071761),(1269,3481903),(1270,1094498968963571890),(1271,2393564522011669832017055712542742),(1272,6368986137433000385474047752159274),(1273,1040450275608019079),(1274,599232499111764944048062873743),(1275,127008760782983),(1276,8671005660219421343883),(1277,133605831188693),(1278,2810167),(1279,3383639),(1280,133605831123122),(1281,14362312823),(1282,113261912449102),(1283,819735405792378934),(1285,2474746158743703448004168880799758),(1286,2810191),(1287,1040432131183337622),(1288,1094503917571096746),(1289,2892119),(1290,3416445),(1291,14362271840),(1292,13892796555),(1293,98967925784622),(1294,113811266068650),(1295,2292184663456931943283922103959569),(1296,14315123807345938333762),(1297,11745312907),(1298,10336018579),(1299,12550611091),(1300,16309330098),(1301,103366643826827),(1302,986407080079573139),(1303,78624410157102),(1304,824241204979908742),(1305,96217603424395),(1306,113811198787734),(1307,12214788192),(1308,8486475169637500305608),(1309,1094504467595583658),(1310,684625766025912344),(1311,14698070163),(1312,3383631),(1313,2892111),(1314,2842967),(1315,1094503917571162290),(1316,20771479618803674140429980210865373201),(1317,936862535235526795),(1318,990912328639307915),(1319,1040432130981437511),(1320,14698274955),(1321,8486484121853924925523),(1322,886401642488316187993707167782),(1324,1053905541636317280),(1325,16309330130),(1326,15704383591),(1327,34760417753075723381891134),(1330,2474753586383939272883506078171161),(1331,3481969),(1332,15704899695),(1333,2974031),(1334,128654538301536),(1335,15906513068),(1336,14295900304),(1337,3383659),(1338,103372086783084842814472214),(1339,221199),(1341,101717040799896),(1342,1794190),(1343,70730204160225930346872970),(1344,2292179712603247737977171568050193),(1345,3383667),(1346,8634062630277010899082),(1347,120409074057386),(1348,3121515),(1349,20106926480521241346459497879342301232),(1350,130870721258093759498108954),(1351,16617114724944771795730637837180223498),(1352,1228947),(1353,1761427),(1354,15200662117169748443192),(1355,14765162635),(1356,2535600817008984079946625629782072),(1357,14698602643),(1358,15906611372),(1359,2028448957264014187361744988487686),(1360,16616688732438838669006218255830958086),(1361,13872496542762679066649),(1362,12013748371),(1363,1089975025887764634),(1364,96768768655499),(1365,299616552599050415966396022834),(1366,96218408689806),(1367,747749033136291575730863915022),(1368,12282183827),(1369,14698340499),(1370,73450914556265487358607560),(1371,936862532081139847),(1372,916113412504594915006008148018),(1373,95667176079409),(1374,299617156656055272673961623577),(1375,990908476590063756),(1376,113643639274794003626524728),(1377,837765196256469035),(1378,69823878784448976383066262),(1379,1040450275608436886),(1380,1089933788496666641),(1381,100615448510550),(1382,8966176068551893532811),(1383,14429569159),(1384,128657558978707),(1385,828762948629815446),(1386,886400735498758529246915125295),(1387,13892763783),(1388,129207784136843),(1389,1058466322848465038),(1390,129207784038539),(1391,1040455769877831815),(1392,599229175598864247485581377675),(1393,963870386017198219),(1395,133049028092016),(1396,111225344864159682556985361),(1397,1089992620221554834),(1398,916112505662629218849355423799),(1399,1400971),(1400,113643491687329515422146616),(1401,8929061902373466046630),(1402,12507342870528068485154),(1403,96218677321870),(1404,896305464738883709021490470959),(1405,3416427),(1406,1035927976296177703),(1407,11208343687),(1408,14765744211),(1409,810743601982406702),(1410,2474746158743703448010766755971114),(1411,1228827),(1412,1058470171944239243),(1413,15638143153),(1414,927808051544481870),(1415,133603012305043),(1416,14020088508102268911676),(1417,100617260703910),(1418,120960977133715),(1419,1089975025887764626),(1420,1094495120404332698),(1421,13577366650333239574576),(1422,3449191),(1423,1040449725315760270),(1424,1058449279075877039),(1425,11812593803),(1426,8966144560948835467414),(1427,586853402463107160786244788366),(1428,981902926401323098),(1429,968389382498762887),(1430,113643491687329513676931097),(1431,936862533154881671),(1432,128452869835063674763034666),(1433,1094492920239800467),(1434,1794198),(1435,113813011087535),(1436,1040449725516931207),(1437,9003105565702706249862),(1440,1163403),(1441,10335953035),(1442,1094477526070509718),(1443,20771641895409547508742027653908070434),(1444,846817485871646436140503457862),(1445,38094512531769952951723853362240288182028896788562),(1446,91280061088855168773382186),(1447,123617129618052973334986786),(1448,106389641527148872540094481),(1449,13892763787),(1450,2535600817311215543840439949131810),(1451,8412683683694915035271),(1452,129207783759947),(1453,1094498968963555482),(1454,118211594494102),(1455,1058466323049701515),(1456,15643401989337689866299),(1458,133056142303399),(1459,828762948898046099),(1460,309521584070634995852476137528),(1461,2474746158743814272607991221436448),(1462,35667259696244533498601534),(1463,129207784677578),(1464,1094503917571113162),(1465,127007620407462),(1466,8634067138824709456076),(1467,120409141239986),(1468,1058470171944542412),(1469,13356005721448725102666),(1470,12322934001327489499150),(1471,103367400792108542938767439),(1472,1094503917235429559),(1473,62871522110316104501043340),(1474,1040449725517127830),(1475,792729753094414482),(1476,114363102093451),(1477,113643491664796120766554137),(1478,13892763793),(1479,8412557571359201697937),(1481,13577312604388663763017),(1483,8966176092744169619654),(1484,84672462856331),(1485,13577312604388730871887),(1486,106389936675054051289276448),(1487,102266258841655),(1488,15348240573359454928958),(1489,10067517575),(1490,309521584070634995852744572988),(1491,2535603293493636254492482014511166),(1492,133605831114962),(1493,20273181399469107113560641739396685846),(1494,116009685147786),(1495,14429905038),(1496,71032915212461105579409543),(1497,103366643802251),(1498,102816485294234),(1499,770207355635908746),(1500,2535581007851665260734022372622370),(1501,8597119583838369095820),(1502,114363102478471),(1503,8966158069548157419667),(1504,127006881423459),(1506,309520677302469803284835729470),(1507,111225787599531549674766416),(1508,2474746158743703448010216396111898),(1509,118211594018951),(1510,118761685926023),(1511,8486331036855090659496),(1512,129207382007947),(1513,63145794036039534116643755205295996973),(1514,8966176092744169717970),(1515,8560329705974331457736),(1517,8523413693231168815209),(1518,896317493198766215),(1519,1040455772629491847),(1520,8929066404872709161106),(1521,127558852821031),(1522,127008760471591),(1523,118761685926041),(1524,8043744255183608848470),(1525,8929264583050610270409),(1526,114852565094406983399596124),(1527,20106906185726494276976686456380047374),(1528,133605831155925),(1529,7505368051775523558423482646446162),(1530,70730278001249820706291850),(1531,7627097171416302116710106792591401),(1532,792729752825897095),(1533,2535600816102142132265419658395682),(1534,562182363670296690680491524056165521154122),(1536,104579868472155366803333146),(1537,104579868620789547803574363),(1538,1058449279075868826),(1539,1094503917571219669),(1540,1026924630433398923),(1541,1532054),(1542,932356186829086859),(1543,1094477526137757862),(1544,127008090284167),(1545,297137346941367964621597106216),(1546,8486322025257252274310),(1547,4766925857139416334743547366916144),(1548,106390084312058685821747280),(1549,124807925784691),(1550,8117517736626174992524),(1551,1261583),(1552,8560329705972183711912),(1553,120960977551507),(1554,8929061901822569136274),(1555,1089998115900416135),(1556,1094478076094898346),(1557,6774859662702074282938582587539535),(1558,122408351372412926619615298),(1559,12655011434997830320184),(1560,12987070831177098764368),(1561,2535605770280298477968316596682832),(1562,8929070911221921120426),(1563,2474746160557867156877481502982206),(1564,517287686287244295162772619581169108484176),(1565,1058449279075893421),(1566,73450139572309419695079510),(1567,309519165923820841466545766479),(1569,11585118260682304167978),(1570,1094477526137757831),(1571,111225787599529900205940815),(1573,792728651904958600),(1574,73450729886136926427529384),(1576,13892796561),(1577,972895727079514247),(1578,118761685434503),(1579,1044962122311327951),(1580,1058470171206344843),(1581,14698537105),(1582,1058472918575866025),(1583,262473514573395310948597170186),(1585,103366643761299),(1586,824257146489102432),(1588,972895730300936330),(1589,13355929156955920621615),(1590,12617998490),(1591,130870278536229392593797134),(1592,981868841540862042),(1593,8523413684433464967302),(1594,127007553347719),(1595,73148055835491134084399250),(1596,968356942811578464),(1597,98416425255046),(1598,14698004619),(1599,8966135548799832473746),(1601,579425458483194356600140841094),(1602,8633913992245169840270),(1603,114852565098911132379742253),(1604,12349530259),(1605,1040432681274695830),(1606,1695883),(1607,788210208669253766),(1608,916112505662633731796509712434),(1609,129207784546474),(1610,13577312602188029493265),(1611,8634058125027579388042),(1612,6774894322301541472798390859939854),(1613,1089968428347703312),(1614,8929251051358054056050),(1615,1026919682966675591),(1616,8412526043962652614802),(1617,133605830852786),(1618,6863008530825745580095),(1619,11745280135),(1620,11745304711),(1621,981886985562701887),(1622,14698094739),(1623,8412526042313250930856),(1624,886400735683257500131486654502),(1625,2535581007247460636867287574519822),(1626,99517547561103),(1627,126452159619177),(1628,8634121186418619629703),(1629,1094503917571063974),(1630,1094503917638443174),(1631,111225640025578960065454128),(1632,12282282131),(1633,842269349196808334),(1634,113256207884305),(1635,85221144526906),(1636,7933045820878834753671),(1637,12282380423),(1638,14429905030),(1639,279807093454690238819551412241),(1640,981868288160776281),(1641,299615645461932319828600889361),(1642,8670987645819569496150),(1643,2393596706639118028016075976294470),(1644,6863008546769201127487),(1645,968374537145409671),(1647,968374534997680271),(1648,981884786002575423),(1649,1089984367642452046),(1650,1089950282781990928),(1651,8966104026349072146571),(1652,187),(1653,12550865072),(1654,8670811983991209574535),(1655,2454451369740175590262812298125329),(1656,1040428282691043463),(1657,15385147569556775780426),(1658,96768768532615),(1659,302093943871829718097587798078),(1660,129758144512139),(1661,13577312602188096602159),(1662,8670996655768945770638),(1663,8966144564796388343986),(1664,127243944051481690294075442),(1666,856691383371008017142481805338),(1667,15638143161),(1668,927820696397815889),(1669,101251595955670977813463054),(1670,12617908281),(1671,1058466322915647630),(1674,837753099548024890),(1675,101167351849095),(1676,1499283),(1677,828762946549137542),(1678,117657945710681),(1679,10201276503),(1680,10268844167),(1681,14362542169),(1682,1053910488633172043),(1683,15200626083974951534672),(1684,972895727415115923),(1685,309520677413186298723403530290),(1686,1053925882802675799),(1687,1089954680358510679),(1688,581900130447714837803258183851),(1689,972878686729740424),(1690,8412548564159745613996),(1691,886400735498763035596462612518),(1692,1433739),(1693,20771641892938202267211529747220021296),(1694,1035941172315086919),(1695,133602945056915),(1696,127008760987814),(1697,96217133350928),(1698,824252750187544710),(1699,8671005662967865237643),(1700,129207784317098),(1701,968375087236792467),(1704,34346682438567400797444304795534294061758384767010),(1705,767558491911644794567556259862),(1706,1094495120404078731),(1707,10201063448),(1708,986403777450991755),(1709,73753441168057331587858579),(1710,1053941280395296874),(1711,8412526040113959207050),(1712,1094473677444317352),(1713,8965950886371300622508),(1714,8486430115490425069607),(1715,128658296397871),(1716,102266259095598),(1717,102266795712559),(1718,118761685925911),(1719,40212230100847404154865805395885539360),(1720,30907634130352993044521131677795696672),(1721,98967590600800),(1722,106389936675054052161749017),(1723,1035926881885814886),(1725,7969961829223145488518),(1726,8966176069101918019757),(1727,8966176068552027988146),(1729,1261703),(1731,128656685785135),(1732,109412398870107956040917039),(1733,56826413437437686773571754),(1734,13825065023),(1735,100949106390486919353589774),(1736,6125889410497191530257212149989423),(1737,64685205987628933158977552),(1738,1040455770481934478),(1739,1860053724233056318),(1740,303091694105923954461054941277638954064492778576478274)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404417 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9941318c3d05a1 0x184c45a8237066e 0x17ec0dd82291172 0x196c32989991322) (w 0x22ec45e88ad010e 0x94c34b86ae810f 0xfa64fb8986846f 0x271c69144f79b2a)) (q (w 0x6f44e086ab128e 0x15d4353889509ee 0x213c11b8ba10ee2 0x82c06082290d2e) (w 0x21a431788bb115a 0x22c4043825303b6 0xb644954237917a 0x34ac36183190672))) (q (q (w 0x213c2ba827b0ef2 0x22543a581990376 0x22f406085b90b4a 0x22c412981db10d2) (w 0x22ec291876b1172 0x92c0fd8d3489ef 0x213c13781bb05a2 0x2e843b885750bb2)) (q (w 0x148c45c876b09ee 0x76c434862f046e 0x22f410580c11162 0x76e04382531176) (w 0x6c00086ed06d9 0x2ec04e8895080a 0x1cc42782bf0586 0x92c12681990376)))) (q (q (q (w 0xda42b1804f03ca 0xa145bd85790b8a 0x299c37f8751142a 0x1a443338ba10d86) (w 0x22d42d0862b0b22 0x2004457888103b6 0x22f4456820b0182 0x14f404382531176)) (q (w 0x311c527840483b7 0x1d8404e88950842 0x15e43a98a730e02 0x79403988b50b22) (w 0x8a4125824f0c26 0x196c32989990376 0x22b410580c103b6 0x76e0438253117a))) (q (q (w 0x25542a481990e95 0x22ec2ae820b0cce 0x22cc2d189910182 0x8de043825303b6) (w 0x22545cd8b5916f9 0x6641278073046e 0x299c37f89550a92 0x82c06084d90cce)) (q (w 0x26440438253115a 0x76c459855d0b46 0x1a7400e43699176 0x12d45dc86e505b6) (w 0xd6c5aa8cf70c42 0x72411b88951736 0x24d42b785470a92 0x199c4f38a6712aa))))) (q (q (q (q (w 0x30440088af1102 0x8cc45e88ad0416 0x15742d18991010e 0x7645d81db1166) (w 0xa42f08b5f1345 0x51c125824d062e 0x18bc45588690406 0xda4293801d0c5a)) (q (w 0x76c0438253117a 0x18ac2c08284803b 0x168c2ae801d116a 0x82c0ed88b31322) (w 0x2ee200ec8bb117a 0x187c16d8087896a 0x17242148b550c42 0x213c2ad81c719f6))) (q (q (w 0x22042da85531a82 0x51e2d388bb1002 0x172c20c842f1b25 0x161c3a4858f0462) (w 0x8ec12081e500e6 0x22f445681470332 0x199c53386910d62 0x20cc2d389e7126a)) (q (w 0x188a0edc20b003a 0xb4416c82eb1a3a 0x2ee425a850e846f 0x33ec2e58bf70ac6) (w 0x7d42e742858b4e 0x192c18c84190b1e 0x22041c7864f050a 0x1ac445e88ad1002)))) (q (q (q (w 0x1c743338a670d22 0x272c4f38935142a 0x1dac2ec827312fa 0x1dc42ba88691172) (w 0x20cc2d3820b1742 0x7d606088bb003a 0x172c14284f117f5 0x7d444a842119f6)) (q (w 0x22b4400888104e6 0x24d43338a67117a 0x17644be89cb13ce 0x82c5d087711172) (w 0x1dac00e88330b4e 0xa120fac0c11176 0x22ac277864f0536 0x220430a8adb0832))) (q (q (w 0x299c45e88ad1002 0x25f44e58a150cce 0x66412080730a9e 0x9bc0fa884f046e) (w 0x2e843b888b90bb2 0x24d4291876b0182 0x1a4435888bb13ce 0x7441985a70416)) (q (w 0xa1602f8aca84e7 0x163c0b281670b16 0x9cc44a84210b96 0x8ec12081e500e6) (w 0x7d442782370332 0x22e43b585d904de 0x22b406081db0a46 0x299c34886b11176)))))) (q (q (q (q (q (w 0x24d45d087710cce 0x7441985a713ce 0x102405941db8416 0x2d21b4c585081a) (w 0x15641b48a6f07e6 0x35040c5855303c6 0x2e6c5ac891683c7 0x156c1ab81e3112a)) (q (w 0x78e45685530ab2 0x22ac1218a770365 0x161c1d583c903ca 0x1ac445e88ad0b0a) (w 0x82c5d0871d0d22 0xda600e88330b4e 0x1dac3688be9174d 0x1e7433843f3917a))) (q (q (w 0x30e41c7896110d2 0xda42c785c70ac6 0x22b440088af1102 0x199c53388bb117a) (w 0x25f44e58ba1142a 0x7441985a70416 0x1aac5a3864a86d3 0x316404483f31382)) (q (w 0x10642e184270852 0x2004457888106d2 0x285445d88bd115a 0x9642d3820b1742) (w 0x20cc12d87b704ae 0xea40594369803a 0xd5c2a882fb0ede 0x22c45be891700e6)))) (q (q (q (w 0xd245ed438f915a 0x89c2c7859f0b8e 0xe3c1d5858d0b0a 0x6641b488950842) (w 0x1bfc53388ad03c6 0x1edc2d3820b0cce 0x7441981db04b6 0x12d425d8bb883c7)) (q (w 0x1704310861f0532 0xa6c57a84468533 0x2e9c32684ef09e2 0x30dc2ec80c30532) (w 0x78c29188b90ed6 0x24d40ed825904ae 0x2e844f38771142a 0x30440088af1102))) (q (q (w 0x22ec45e88ad0416 0x30e00e88330b4e 0xfb42468bbd1381 0xf245bc8b6f0b0a) (w 0x1d24187816883b7 0x62c4fb802f1946 0x35042ac8987031a 0x27dc57f41e38a46)) (q (w 0xdb21b4ccf91382 0x1a841c38c170db2 0x7642b581e500fa 0x9f411d8241008e) (w 0x163c2e5876d0d62 0x169c0f1819906d2 0x14f42b6801d1066 0x108429188691702))))) (q (q (q (q (w 0xce2023c8ad112a 0xc65187490616 0x261c0c6818b03c2 0x152c0ed85531a82) (w 0x21a4291862d1156 0x30c31786291172 0x187a03ec01d117a 0x24d414b8387010e)) (q (w 0xc437e880305f6 0x7fc4e0838f036e 0x16142c38cf90756 0x22042c785c10c7a) (w 0x22ec45688011162 0x148c2a581db112a 0x18bc43486291172 0x96445e862d1156))) (q (q (w 0x33e2043c25b0f6e 0xd240c589c10b3e 0x154455a8c210062 0xeac1c741b78a46) (w 0xd243b08b711482 0x156c0ec856b1736 0x1edc03e8087036e 0x76c44a804704b6)) (q (w 0x21a4291854b1702 0x18b431788b91156 0x22f445680c30c52 0x33da03ec01d1066) (w 0x10a45aa868f096a 0x15742b78cfb0b92 0x12ec34740878b4e 0x27c45c940c3896a)))) (q (q (q (w 0x1794347886904de 0x17b43b585f30dbe 0x21c11a80c319ee 0x82c40088af1102) (w 0x22f445d855d0ade 0x6740d285a7115a 0x7441981a3109e 0x78e1d58b7c836f)) (q (w 0x33ec2c782390b0a 0x15240db84211736 0x299c37f89550a8e 0x30434886670cf2) (w 0x20cc2d388ad0416 0x6de45d855d003a 0x12ec0ffcb4f0dc9 0x18f46198621096a))) (q (q (w 0x33ec2e382570c82 0x249c3b0877f0ade 0x213c40a81a30a92 0x6dc316879f1156) (w 0x30440088af1102 0x20cc2d388bd115a 0x22ec459855d003a 0x33ec2108086836f)) (q (w 0x1e945c940878aba 0x33dc2f9868f0852 0xa7418142398186 0x12d41458bb910d2) (w 0x33dc31082370532 0x8e45cd835b16aa 0x6744278087046a 0x15240cc81a3034a))))))) (q (q (q (q (q (q (w 0x24d44e5856f0a8e 0x25f433c8a6712aa 0x2204348866713ce 0x82c0608801115e) (w 0x20cc2d388bd115a 0x21e45d855d003a 0x1d8406189271245 0x270467d8c330022)) (q (w 0xf2435a8d470b7a 0x169c06088af07ee 0x22ac29388b30aba 0x165431788690c5a) (w 0x303c42740118c82 0x18840cc81a305b2 0x1d9449389350a92 0x22542108cfb0ec2))) (q (q (w 0x169c060863d0022 0x21a429388b30aba 0x35fc60740118c5e 0x6640d1884f0516) (w 0x169c00885c88187 0x33aa008c8b30aba 0x157431e862105b2 0x22f431788691176)) (q (w 0x16f41e486b4833b 0x6745cd85c7112a 0x152449387610efe 0x18bc45588690186) (w 0x6dc29380870c5a 0x30403e88b30aba 0x169c45d88bd115a 0x270203ec01d1066)))) (q (q (q (w 0x108444a8bbd1712 0x4ec455419d8832 0x6745e28c3909de 0x7941928c63062a) (w 0x2dec2bc88690756 0x1d4450a89cb1b12 0x16443338ba112fa 0x22b410580c10c56)) (q (w 0x20cc2d388bb117a 0xa04169419d803a 0x8244e081c1171e 0x9ac0448d49028e) (w 0x1edc1398c5904d2 0x1064210842f112a 0x94c45e88ad1162 0x22d403e8337066a))) (q (q (w 0x24d43338a67033a 0x7441985a713ce 0x7945a641a58416 0x22f44568d49028e) (w 0x67445a807d04a6 0x199c53386910d62 0x20cc2d389e7126a 0x5920a3c20b003a)) (q (w 0x1cc0f2858b050a 0xb4c0cc82410476 0x1764427826f046e 0x51c29188b903ea) (w 0x15942b1858f16aa 0x22040d28cfb0b96 0x22ec45e80c11002 0x22d403e833704a6))))) (q (q (q (q (w 0x299c34886b1033a 0x24d45d087710cce 0x7441985a713ce 0x21c29341478416) (w 0x22d40a388b3036e 0x76c0234087833a 0x1f412985230a96 0x18a445c819d116a)) (q (w 0x18bc434862d1156 0x42023c8bd010e 0x6dc2ae80c31356 0x22e443480471166) (w 0x94c04386290c5e 0x3040ce88b500fa 0x169c45d88bd115a 0x328a008c01d1066))) (q (q (w 0x2704104828d0322 0x33fa023ca3b19f2 0xdac4e083e7051a 0x225449c8c5906e2) (w 0x172420c84210ab6 0x6fc023858f0b96 0x20cc2d388b10b6a 0x1d245378d3080fb)) (q (w 0x6fc1e68a30810f 0x35045b8828d059a 0x6440c5859d1946 0x7845ee4087810e) (w 0x154c6a08559130e 0xeac6a4838e8187 0x1e40f287b70b1a 0x30c0cc82410476)))) (q (q (q (w 0x29046c88087112a 0x1f43b687610d62 0x7441985a7115a 0x17ec45c89911332) (w 0x443098cd51176 0xdf43b7855080fb 0x22c404380470112 0x167c11880b4810f)) (q (w 0x2ad41a48397073a 0x2f5a0a3c55b1272 0xeac5b883490ad6 0x2e6c3b08a41071e) (w 0x6d4023858f028e 0x21c44a80c3037e 0x1f4129825b0f6e 0x20cc456861319aa))) (q (q (w 0x22e44c88999003a 0x11e45d80110bf6 0x7940f68c2910d1 0x974326823b0632) (w 0x194c2d385c90c1e 0x1d843aa86b10b22 0x22d41de8a730f1e 0x17ec45c8999008e)) (q (w 0x7441988bb0022 0x30b41e3407d917a 0x171c2b784290562 0x3662043c78f0ec2) (w 0x1e3c04385c50ac6 0x1e741868ca2810f 0x95c0438183052e 0x1d843c7853b00fa)))))) (q (q (q (q (q (w 0xef43a98a731396 0x82c40088af1102 0x7441985a7115a 0x17ec45c89990ca6) (w 0x22d42c888bb0022 0x1a6a03ec8bd008e 0x1e3c00b864b185a 0x7b43aa8a730d62)) (q (w 0x5e2c885a71b12 0xdc461482251705 0xccc17583371ac6 0xa2c60785571626) (w 0x1aa41d58cf28187 0x30c2a78615081e 0x5c434828b052a 0x156c30788950f6e))) (q (q (w 0x10642148421085e 0x220429d8b1b0b92 0x169c45680c1115e 0x2664329801d1066) (w 0x22e42fe86011322 0x164445d80110bf6 0x1f445e8047116a 0x7941928c28802f)) (q (w 0x29cc6c4857910d2 0x16442d380c10ec2 0x1e740c14147917a 0x29cc4e5878f010e) (w 0x16442d38d890ea6 0x8945dd408784ae 0xccc1758d631852 0x30e1458c0f0186)))) (q (q (q (w 0x356c355878f0abd 0x20c5bd89c114e6 0x153c20784150756 0x225420c80890186) (w 0x22b40608c470b8e 0x51c45e85910b4e 0xa2c14a8833116a 0x28ac06589c08107)) (q (w 0x155c199802f0626 0x30e1458c0f168a 0x1aac2bc8a890c95 0x7f461489c103ca) (w 0x6fc0da88030646 0x20c2ad860f0186 0x21c434828b052a 0x5c129825b0f6e))) (q (q (w 0x164403e81470a76 0x17ec45c8047116a 0x4432989991322 0x22ec00e88330b4e) (w 0x220410588ad117a 0x460608801115e 0x5e68b81b9049d 0x2eb200ec12d1685)) (q (w 0xf245de40478796 0x15cc00888b680fb 0x16440648b608023 0x1a42041c62f0b42) (w 0x4ac0b04087951a 0x280422f40c181d6 0x30b40c140c38bd6 0x2d820a3c5610193))))) (q (q (q (q (w 0x10bc2ef416194ce 0x69638e8c00833b 0x6de1058d231291 0x14a20edc42f0b95) (w 0xdac0fac14315ba 0x66c15f42318792 0xf0c326423785ba 0x2a8211cc62f18d6)) (q (w 0x79c0f581a10336 0x97625d850e8477 0x2c12139c9d50365 0x9f601a85ad03da) (w 0x2c6a12cc25916a9 0x17c42ec428184b6 0xa1639c81830a3a 0x261a14cc0d50521))) (q (q (w 0x8ac2c542bf8a46 0x33d463d430b8442 0x6ec64582d11552 0xda628d8082861b) (w 0x166a1b6c5fb1171 0xec457c43718eba 0x2bca1c3c5b30c76 0x454057438f835e)) (q (w 0xe5e02d830a822b 0xe764c68a5d11e9 0xea648085ab1149 0xef6315862d118d) (w 0x24321e1c6291195 0x23321e3c5ff0c0a 0x176a1f9c91109de 0x255c48144098882)))) (q (q (q (w 0xcfc24a440f86c2 0x26c67844478676 0x1366217890a891b 0x13de277862d0c9d) (w 0x24021e1c62d0785 0x2b52283c62b0c52 0x26c128454786c2 0x16ac2d088a28a97)) (q (w 0x1ed421087c28abf 0x18cc4874561998a 0x227a1e1c3c3119e 0x235a2b9c5b30b62) (w 0x182442c45758c56 0x108c44b45b58c1a 0x16e6288851509de 0x33ea2ddc00b1abd))) (q (q (w 0x68c50545818b02 0x23b22dec60b0b62 0x23b464e45c394b6 0x16cc2d388a28b9f) (w 0x177e1e7858a8bb7 0x103e486840f11f5 0x20c44218b7f1079 0xec426a45f1906a)) (q (w 0x23f446288f509de 0x1f2427787b889ab 0x68c6858d8e8c1f 0x196c32a84088c27) (w 0x185631788ce8813 0x187a313c1b515e5 0x29a2320c5330a5e 0x242a325c9250a46)))))))) (q (q (q (q (q (q (q (w 0x18bc43b468f89de 0x37c0aa469b9216 0x18ec30a44f589ea 0x1a7656189028c2b) (w 0x1216303827b0909 0x22ea350c0f10ffd 0x9721b6c3c706da 0x27fc05e425d883e)) (q (w 0x68c69b40bd9482 0x242c31588fe883f 0x233c31b89048d4f 0xd842a643bd877a) (w 0x151e30685468a9b 0x1aa645085911145 0x16d4459860b109d 0x1aae0968b988b6b))) (q (q (w 0x2c003800d0e09 0x9ec22085dc8d5f 0x239c44689e28db3 0x4b439246df9036) (w 0x241427788c68ddb 0x49c094866c8e97 0x181c30188588cdb 0x103e20788a68eab)) (q (w 0x2522318c6311209 0x18e4450475d895a 0x2bc443d476590ce 0x21423b5c87310ee) (w 0x35023b7c8cd0c02 0x1e9c06147798382 0x1e9631788748f3f 0x200631c862b10f9)))) (q (q (q (w 0x205643b81ed11fd 0x207643186011221 0x20860c6819104d9 0x1ed2365c6cb10ed) (w 0x35a2418c8a304b6 0x1212419cce91ad6 0x18544ec44858c6a 0x1d2429c85ba8c2b)) (q (w 0x214629c842a909f 0x21663b1862f1051 0x225631a862f121d 0x225443e862910f1) (w 0x22c631688c49157 0x1c12491c51b18d5 0x18ec43c49338b4e 0x18d4465494f8c66))) (q (q (w 0x1f4a4a7c94f10d6 0x24224abc7db0c76 0x1e7a4aec85d0c02 0x1aba006c00d101e) (w 0xd8447b46af91d2 0x1f5c25f88a68f3f 0x267631b8d04931b 0x1ea24d4c4bf10f5)) (q (w 0x263421187c7097e 0x1eda4d5c5110a26 0x1cc23dbc7d902d6 0x24423ecca11044e) (w 0x1f4a4e0c7ed097e 0x13bc68449a99352 0x27024e1c5150a22 0x22f24ecc9ab09de))))) (q (q (q (q (w 0x270a4f1c7ed095e 0x108449849c393b2 0x26362888513131a 0x35024ecc4af0fc5) (w 0x13bc3f642c7858e 0x27c6307816b0fb6 0x17fc3f5816b0f8d 0x282628787271286)) (q (w 0x348c3db856113e2 0x282e5b485ce8f6f 0x1ed44518cd3113d 0x38251dc7d7114e) (w 0x3860a981590906 0x1e92241c2690671 0x29a45b547a59002 0x16fc30f4a4f8f4a))) (q (q (w 0x295e4f38935174e 0x1d2c464825b1491 0x17da524c4ef0c1e 0x148c5c0447188e2) (w 0x141c318890e8bef 0x20043d289048a0f 0x63431385268c63 0x29765f88ba88f4b)) (q (w 0x16e2530c4211299 0x270c30788cf19a2 0x1e9c6b145b99356 0xca424149c385ce) (w 0x183c52484d88907 0x1f1a531c5150a22 0x12fc6688931033a 0x128253cc10d1382)))) (q (q (q (w 0x17f443d4a898e0e 0xcb45894a8d90e6 0xb9c6b1432d831a 0x404084817c956b) (w 0x20a4505883a8213 0x17ec2fe88f89417 0x2b2e1948c089587 0xda2572c6031219)) (q (w 0x4e427043698c06 0x229421187c495eb 0x242c5b4890695f3 0x22945b488a8960b) (w 0xde44a28a88967b 0x2cfe1d084149513 0x1d045f5804713c9 0x315c38382fb0742))) (q (q (w 0x350429e8379128a 0x1a741b48908808f 0x244448688fb1206 0x14f454442fb90f6) (w 0x27d459786bc86d3 0x634313469d984a 0x1ecc2c889228c4f 0x1f043e187c50f92)) (q (w 0x2b0c57288fa8d7b 0x2a2613f82949247 0x1542561cb3d114d 0x2c144844ae58a6e) (w 0x23843148cf6960b 0x20ac2e788290f5e 0x2cbe13f86af1076 0x1282537ca6f0b15)))))) (q (q (q (q (q (w 0x81c2c64b3d86f2 0x2a564a18a94840f 0x127c25183990995 0x2d0e2ae8a948733) (w 0x21cc43b8cd30f65 0xde44b34b4790f6 0x250c3218d26969b 0x17f42ae8cf7128e)) (q (w 0xb1c1554b598842 0x272c52b850e858f 0x10a42384a5792fa 0x2dac67b877f084e) (w 0x15742fe8943129a 0x35f429282ce88e3 0x2b2e5658338859f 0x20c3ba85191295))) (q (q (w 0x9bc11c494b83da 0x2e8413e878f15f6 0x164414242399286 0xb940c0879d04ea) (w 0x158c2b28c2d0d8e 0x1dfc3c787710c3e 0x2da44a18ba114ae 0x1fac2d385fb0bde)) (q (w 0x1f4c3f687e70fd2 0x22ac3ef87cb0faa 0x203c427842a8303 0x2d9a13ac3270652) (w 0x163c2c540ed81da 0x9042a28404850b 0x1d843588a411286 0x96c2d88c950eda)))) (q (q (q (w 0x10bc12d8cfa85cb 0xc2c3d3442b8aba 0x2f3c13a82830672 0x9b41108d488a8b) (w 0x1e9a363c2750672 0x2f3c141880f10a2 0x17f42ae85808edb 0x23fc5738c908b03)) (q (w 0x96c50f47d5920e 0x185e20c86168fbf 0x203a427c591174d 0xa540bb8ca303fa) (w 0xa2c2fb8c0f065a 0x21464a98b1a852b 0x76e3e381db1211 0x346a52bc3cd1a35))) (q (q (w 0x24c68d4b638796 0x40c5b1cb630826 0x1644677469d8d3a 0x1f9c25788b696cf) (w 0x2e0669688b496e3 0x2e0e2b087b71299 0x2e3e3e984af10d1 0x21dc43d825b16cd)) (q (w 0x2d9e3e987b310ea 0x21f2104caef0411 0x242a577c03516ce 0x1d225c8c7c90fbe) (w 0x1b1e363818b0412 0x4b45cacd171a35 0x2afa5ccc16302ce 0x62c2cf834f07de))))) (q (q (q (q (w 0x14d429185450b16 0x16402d80510d8e 0x40c68d812d02ca 0xa022a2cb0f1732) (w 0x1f1c484890314ce 0x145450185ff0e5a 0x13a45044281929a 0x18c414087b709ca)) (q (w 0x16c2b085450bb6 0x348c09681650126 0x40c0838d1b0022 0x151658782331732) (w 0x26943d3805f0fb1 0x346c67c8add0a72 0xb5414181bf036a 0x148c587810705a6))) (q (q (w 0x242c65b8b908b3f 0x346a396c233124a 0x24e467c85530062 0x156c2ae88730a46) (w 0x5ac66787df0b1e 0x21dc43d89a916ce 0x198c3e9887d0f66 0x15165878545006a)) (q (w 0x4b4136839702c9 0x1b1c13a817d0672 0x15845b18a48872f 0xdb41408a4f0832) (w 0x8cc53488ab0022 0x34640838b988fb3 0xa0426c87c89273 0x8cc53488ab0fb2)))) (q (q (q (w 0x307c12144d98022 0x1f0400781ed025a 0x5ac26c47d98f66 0x27ac3ec8d230302) (w 0x66449c836d0cce 0xe5c2908a691a82 0x22ac11982b51a32 0x15143138c270a7a)) (q (w 0x106434e856089b3 0x8cc492851514c6 0x60421587e68d3b 0x1af43df418182d6) (w 0xbec691869d0302 0xad468c86c71272 0x199c3a88a670a4e 0x249449189430e4e))) (q (q (w 0x1514455823309b2 0x1e9461383968303 0x157468c86c710e6 0x26a45b3816b0fbe) (w 0x21f43d9887710f6 0x60401a86630fa6 0x2e620c0c2330a8a 0xbde00e8b0f05ee)) (q (w 0x59416681430185 0x6fc0bb807f02ce 0x2c3c291859f1a82 0x136603f8c7c85f7) (w 0x346a2a2c1031745 0x167e68c8545003a 0x60234ec5ef19ed 0x337c5d741818b3e))))))) (q (q (q (q (q (q (w 0x15c5878b948b3f 0x1af6079816302ce 0x1b1e68c80f31731 0xb2415541818302) (w 0x6043d2ca3102fa 0xca455a47d99a32 0x594164805101c2 0xbac173812d02c6)) (q (w 0x1edc14042c99a32 0x2bbc69185610bb6 0xb1a140c5db0c2a 0x2d1c3e942c78a46) (w 0x26445c180350f6f 0x348c0088281058e 0xa062ed861505b2 0x27843efc5fd1199))) (q (q (w 0x13563968a4909aa 0x275426b87df1189 0x13544f8850f0e4e 0x250c4f889b289ab) (w 0xf441b584d5129a 0x15442658a3b0692 0x341c21d844f0bc2 0xc7c2508bcb094a)) (q (w 0xb5c2ed85610502 0x4c4014802b0c2a 0x2b5c0b18167024a 0x8cc16487d90206) (w 0x60417482eb05b2 0xb2604989928503 0x21ec43985fd1ae1 0x50c52d8b2489ab)))) (q (q (q (w 0x17842aa472d88ae 0x27c36d8a308aab 0x70c66047d980ae 0x743d241c3800a) (w 0x1023efc5451a32 0x10605680b10746 0xa060c087df0501 0x1fe44ef803516d1)) (q (w 0x59a1d1c6f50e12 0x1f7e08381630fb2 0x282a499c9330745 0x176c1948763006a) (w 0x594028809301c2 0x24ce68c8933025a 0x8cc61387df1a46 0xba417582e705b2))) (q (q (w 0x59a3efc2810302 0x26ce08381c313ea 0x2b5c0b181311705 0x1edc01a89330206) (w 0x248c4d98d23124a 0xb9c16c82330fbe 0x22ac0c082e905d6 0x167c69147df8502)) (q (w 0x1f7c2a28d191266 0xb9c17582e90502 0x83a0c0c18105b2 0xd4183420f81ea) (w 0xc1e01a83088503 0xcc2181c0350605 0xd44cf4309806a 0x1e6647087988663))))) (q (q (q (q (w 0x363a3efc6071255 0x140c369492b8a0a 0x24ce01a89d68da7 0x2cb2038c19100e1) (w 0x181c6a9499f8bfe 0x275e27f8b9c9367 0x8da4f0c0051675 0x13ec0ce42378c02)) (q (w 0x13ee2d78546833b 0x1a7a14fc52f053d 0xd44bd454782e2 0x25ee3008abc8d3f) (w 0x35fa39bc6330e6d 0x18e413e49f58516 0x8ee0b9823a84fb 0x107a2dec32f0b79))) (q (q (w 0x18cc36c441f8b5e 0xdc629883708db3 0x1982501c0351791 0x17fc4b746618cc6) (w 0x273e2d989ce92df 0x21a0b9c1731541 0x17f43be4087806a 0x140630285008efb)) (q (w 0x2fba2e9c18d0ba5 0x16bc3094a098a06 0x1f562fe87d48c27 0x2f2505c5ff1aa1) (w 0x199441940bd8a0a 0x19962d1896a8a0b 0x8da419c0351365 0x168c65f4237865e)))) (q (q (q (w 0x97627f825c92d7 0x1cda27fc5031339 0x182420f45038c1a 0x1b6630686d8883f) (w 0x184a330c6550cc1 0x1a9c3ea4613865e 0x2f630480bc8d4f 0x2b8239bc4230805)) (q (w 0x40c6a247d580b6 0x242435388f6933b 0x11d41a78bf48d4f 0x267a4d9ca8508c2) (w 0x1f9c48488b715ce 0x1f544ce89ac9477 0x5940b18ab1004e 0x33a40c047d5828a))) (q (q (w 0x504566832c8303 0xa2c14a8d1b189a 0x31da14acb0f188a 0x16ea4cecbcb0056) (w 0x157450f4227844e 0x1ecc0b587d2935b 0x49460f8330943f 0x233421588c89493)) (q (w 0x235a527c8c50f72 0xb8c2164a5b8b22 0x17242e685f50be6 0x2d2a216c61f0c4a) (w 0x298e314871d0ee2 0x219a550c5a711b1 0x96c3e04abd86c2 0x331a55fc1ed102a)))))) (q (q (q (q (q (w 0x29d4071816315ae 0x1dfc1b089ff1132 0x22fc22089410e7e 0x331a39fc8db115a) (w 0xbac0b181671a2e 0x1f5439f8d2301e6 0x1cfe46c88dd05ea 0x348c363c2eb0d8d)) (q (w 0x1cfc436803519ee 0x236c46f85ef0c52 0x235a39fc8d911ba 0x322431383971296) (w 0x18a41b681b705b2 0x237446d88df0bde 0x309c46c89150b4e 0xd4119873f11aa))) (q (q (w 0x1b1c0c08ce910da 0xe5e00e880a836f 0x6040db85451a32 0x140620c8500836f) (w 0x25222a2cd1510d1 0x20ec40180350966 0xdb43b187e10f5e 0x2da465b46279156)) (q (w 0xba431346c7952a 0xc842e7462785b2 0xbe4496473f8646 0x348c3ee842d0926) (w 0x285c40488dd110a 0x299c3bf87110d7a 0xd45b0894313ce 0xb544368c6501c6)))) (q (q (q (w 0x2a843dd8c0f1626 0x75450b88df11b2 0x44129826b03ba 0x6dc0c082e90672) (w 0xbe62c8896a83ab 0x14ec3ce852d0d19 0x24aa216c5911b12 0x109434f46bd884a)) (q (w 0xc4c6658cc68fc3 0x22b60c082f50516 0x16444a5896b11a9 0x299c317803511ba) (w 0x1db24a5c8d916c2 0x9b619b826d05f6 0x106452b8d170829 0x32542e683571132))) (q (q (w 0x24b428c8665051a 0x6a46a488d5179e 0x8ac110830b0f76 0x252c46b826d04d2) (w 0x23741198253066e 0x21b45b0895514ce 0x23640db8aa111be 0x235a0d4c181142e)) (q (w 0x24b42ae82c7085a 0x270c6918211152a 0x6a419c82d905d6 0x250c53387510f1e) (w 0x21b401a862f16c2 0x237c46c8aa1115a 0x23744698809142e 0x7540db85d10302))))) (q (q (q (q (w 0x75622388808353 0x264468e892d1529 0xc842e98d728457 0x8e2136c3330646) (w 0x1644136886d006a 0x237c18c88d70c56 0x8cc14a42398302 0x295c07b8d2284db)) (q (w 0x2d5444c828d19ee 0xd741b0858b1626 0x1524332858f0332 0x148c46a892d12d6) (w 0x1b9c0f287490a32 0xd440488dd110a 0x2d844aa8a670c5e 0x62c50b88df11b2))) (q (q (w 0xbdc48a40f7838e 0x4418c823301ee 0xd446f862f0d22 0x2a8411c826d10da) (w 0x6dc0d4833311b2 0x9b413a8181142e 0x285c46c8aa10472 0x6dc0c082330666)) (q (w 0x34ec47040f78352 0x1c6c47988ed11d2 0x1e320d4c26f1056 0x24d43128cb70bde) (w 0x2d44217872b127e 0x20ac0d488e4836f 0x71e0dd8d408353 0x21cc3d989ad10d9)))) (q (q (q (w 0x8e601a866310ee 0x236c46c869d11a9 0x12b4436426d91be 0x16bc451427590d2) (w 0x1ada163c91911ee 0x1e3217bc5910a36 0x1d2217dca950d8e 0x2c0a185c3230406)) (q (w 0xd766b483210646 0x2262207c40f1175 0x1aba223c8d50b5e 0x238465745d38b46) (w 0xbec582469d8b46 0x189c34e86ae85f7 0x2d0a313c2e905d6 0x12b445e469d8b46))) (q (q (w 0x13bc28846b791be 0x1be416846c79192 0x1b9e3b0826f124e 0xe2237cc6291215) (w 0x237446f85ef125a 0xe2649188db11b2 0xa2c2928a891945 0x23dc12d87be8e57)) (q (w 0x357417c86ae8edb 0x98c13282530f32 0x18842ae8d7685f3 0x21a649186af0f5e) (w 0x1d8c50d816105f1 0x98c1328233073a 0x2a2c373896a82c3 0x17bc28d855d0b22))))))))) (q (q (q (q (q (q (q (q (w 0x21e443b887510e6 0xbe61ce803510fa 0x25ac0e4804f0a8d 0x299c2a485770af2) (w 0x1e1c14d892714e6 0x8443b58aab0efe 0x15742c8851b1532 0x21d443987630bde)) (q (w 0x21f443c887710de 0x248c318839d006a 0xa6e217860e809f 0x188467d82590b8d) (w 0x9662ae891b123a 0x1eb21c7c18d071d 0xb8426084b91772 0x76402342e185c6))) (q (q (w 0x11e62b865d06d2 0x137a0ecc25b0fc1 0x10e44f942e388ae 0x167c0a287d91992) (w 0x41c3f9816302ce 0x10e66138ccc86d3 0xb5a260c6b10661 0x6fc1bf8d070aaa)) (q (w 0x59c5188bcb13e6 0x24e468c8163025a 0x60446f4547820e 0x12946294555908e) (w 0x1dae2d5889e8dcf 0x21ca1c7c2e9071d 0x35ca3c3c8770b46 0x1f66401883b095a)))) (q (q (q (w 0x1f86436863511b5 0x2362423c63510ed 0x22b648488b7095a 0x8e213ac27510f5) (w 0x235a11cc25304ce 0x295245dc86d0c72 0x128416a83570332 0x1f7207dc0fb05d6)) (q (w 0x140441a42d585c2 0x121c3ea850f0be2 0x1e244e589ff1086 0x4441e89410efe) (w 0x17bc41b88410a86 0x155407b88451086 0x2a0c5318bf285c3 0x1cec39387290882))) (q (q (w 0x1f54184850f106a 0x155415a8487054a 0x20dc42188410022 0xb8429e80530cb2) (w 0x150c42288430bde 0xa962aa80f706da 0xb8616c831f0711 0x24e207dc0fb05a9)) (q (w 0x24e216ac18105c2 0xc2602982e1863e 0xdb6152892505aa 0x11c1648ad702f9) (w 0x234c08383690fe6 0xc241b682a50302 0x27d414a4047854a 0x109c61c42958e56))))) (q (q (q (q (w 0x158c0c18c2d0562 0x188c31285f30bea 0x272c3c787cf1716 0x29cc16c82eb126a) (w 0x15e419c874f0ea6 0x146410881e50442 0x328c58185911852 0xcb4544883f06ba)) (q (w 0x196433182950bee 0x1fbc4178841106e 0x150c42280531072 0xa2c2aa80f7132a) (w 0x27d449c4295808e 0xa9614a80470e56 0x6fc2a78b3302ed 0x203c0fe8109168a))) (q (q (w 0x17dc1968a891946 0x11c1458295054a 0x169c16a80f6808f 0x11c6b4818111b2) (w 0x11c6b480f70872 0x70c3738a30837f 0xb6417480570d3a 0x41c49c816702c6)) (q (w 0x237407b88d50bfa 0x21b4317803511b2 0x15540238d690302 0x35a407b81bf0a8e) (w 0x6a44784047808e 0x352419c40f79056 0x6fe18582030353 0x70e16882450621)))) (q (q (q (w 0x9fc07b87d9165d 0x94c13182650386 0x149c0df83250672 0xbdc43440f7808e) (w 0x1abc6ae8d771052 0x7940fb85cf1076 0x2c84283839d1b16 0xb9c19b82e90666)) (q (w 0x11c07b81bf85b2 0x28ac0658d1a81ef 0xc8c6b041c38626 0x31140d781c30642) (w 0x6be1458977181e 0x6bc19982cf1569 0x24e407b41af8516 0x6fa07bc047035e))) (q (q (w 0x3de02380f7035e 0xc34144827f1941 0x362a0d7c1bb05a2 0xcdc19986b303ee) (w 0x3dc1148535035e 0x32d45a040f7808e 0xd417c887a835f 0x16440ed41bf9246)) (q (w 0x12620e1c9111206 0x3345798047035e 0x11a0edc0f7059a 0x24220edc1db15a6) (w 0x6bc26441c38386 0x299c0e181611912 0x1d241ce81bf0cce 0xb4c1688247048a)))))) (q (q (q (q (q (w 0x99c131825303b6 0x149c07b88ab008e 0x299c57441619246 0x15742d18b610f7a) (w 0x1e6441d86af0f4e 0x8cc14187631436 0x994133826304a6 0x11c5a084c8835f)) (q (w 0x6bc168824705a6 0x11c07b81611322 0xf34537834682c3 0x58649c8160835f) (w 0x6fe1ce8959058d 0xce20e1c0610499 0xcd44c5416182c2 0x352a0b0c04702c2))) (q (q (w 0x2e1c67341db851a 0x1a520fecd55049a 0x25e440542458102 0x161c0fd85bb01da) (w 0x163c2c888d719f2 0x17bc69184a90f5a 0x149c46d826d0712 0x221446888d3071e)) (q (w 0x1e3c3b0892d1012 0x21b431780351286 0x17f446c85a311be 0x3b600888dd11aa) (w 0x2544b88a5711ad 0x17344b5832b0b22 0x9fe40588d50b46 0x226404a81c312e1)))) (q (q (q (w 0x2aa40cc8a5506c2 0x17f4405827f04a6 0x33da0e1c8d50b46 0xc144b685ed1a46) (w 0x25c41b0889884ff 0x9340cc806114aa 0x70c04082670dc2 0x168c2fe88df1016)) (q (w 0x70e00888d911aa 0x5c0dc86c5193d 0x11c076827f0386 0x250c3b0892d11a6) (w 0x168c01a89e7163a 0x237446a85fd11b2 0x237c07b886d0c5e 0x129407d40ed82c2))) (q (q (w 0x236c13683890bde 0x24b4404888511a2 0x2c744a1878f0ec2 0x23642d1803513ce) (w 0x18bc46e88d50bfa 0x3ee46f80f710da 0x164404a834711ad 0x17344b584190656)) (q (w 0x292c19541c38b46 0x1a5c46b8bc50832 0x29542a483570a32 0x70c1298aa90332) (w 0x1d1a0e1c5a30bfa 0x18420c857b08a2 0x9342c88bc503ca 0x91404081fd11ae))))) (q (q (q (q (w 0x237c40581c304ce 0x2e8457d89430ec2 0x23642d189e7163a 0xa0c64f40818bfa) (w 0x76c0408cdb002e 0xd431780ed01f6 0x21b446e88d5125a 0x58446f88d911a6)) (q (w 0x346a00bc0f7008e 0x328414185210fe2 0xc3464580cd0a6a 0x11c0dd822905a2) (w 0xa0c07b8c27002e 0x322c06685351942 0x6ec11482d1061a 0x61a00bc017008e))) (q (q (w 0x1a5c02740ed837e 0x8cc07683a305f6 0x189c68c85271156 0xb9c16c80f7008e) (w 0x348c4c882e9066e 0x1e92027c01705d6 0x3ee19b80ed9646 0x15740478abd0ef9)) (q (w 0x198c43b88730f6e 0x34c5584161806a 0xb643ae85ed0bce 0x6fe14680170022) (w 0x1fb20e1c09d058d 0x242c47e87c919a6 0x1edc0e181bf0c5e 0x92c0cc81611322)))) (q (q (q (w 0xaac29281fb049a 0x348c19b828d156a 0x5c16c82eb0022 0x934045804701ee) (w 0xaac55a852503f6 0x11c02780fb051a 0x2b02027c017066e 0x24c43bf87e90aba)) (q (w 0x250c25f892f1382 0x1d220b0c92305f6 0x5ac0db41bf82f2 0x248c34e87e30f7e) (w 0x2de44e586c6836f 0x188c2c4816b0f12 0x2b9c3e186af0fce 0x248c29381b71216))) (q (q (w 0x24bc2d18930836f 0x7ec2e98d768387 0x70c0db808f049a 0xb840b0839d058e) (w 0xb6407b80471156 0xba4175833705ce 0x11a0b0c04f002e 0x58400b833701da)) (q (w 0x179c23e839881db 0x116c378828d0202 0x13c0b080ed036f 0x103a027c01705d6) (w 0x92c1268199011e 0x240c28d808303ca 0x2434491803511f6 0xeac3978ac281db))))))) (q (q (q (q (q (q (w 0x7ec126858d011e 0x348c4c287c701da 0x1c9c29387eb0022 0x248c4be87011286) (w 0x168c01a89110c5e 0x4e407040ed91f6 0x28b2034c18700d2 0x129453c80690202)) (q (w 0xccc3e3898502d6 0xba4173883b1212 0x1c9c00b82eb0fd6 0x21ec31780351286) (w 0x102034c91101ee 0x22c020c24d044a 0x11c49180ed00d2 0xb9c41d833705b2))) (q (q (w 0x168c00b82eb05d2 0x3dc43d890911f6 0x10844954069809e 0x104039808f114e) (w 0x1c9c38089850f8e 0x2644691894312fa 0x23ec2d187eb0022 0x1040db80fa8083)) (q (w 0x20ec01a862f00d2 0x13c488890910f6 0xcdc17380f7008e 0x10600b82e905d6) (w 0x1040dc8097049d 0x10600b8337008e 0x11c02081bb1981 0x13c04b87a4809f)))) (q (q (q (w 0x7ec290824f1552 0xcdc0dd824b0d66 0xba40238041038e 0x314c1274041802e) (w 0x6dc04081b919ea 0x1a741c4822b094a 0x235449685fd0b46 0xbac19b82d9008e)) (q (w 0x18bc46e88d9002e 0x104436803511be 0x178459c404f81ee 0x6dc08487a505ae) (w 0x148446b8083142e 0x92c28c81e503f6 0x13c0dd81c71552 0x237c46c886d1ae6))) (q (q (w 0xcdc17582e90082 0x11c07b801705ce 0x1c142d186ee802f 0x11e06989808083) (w 0x308a027c29d1771 0x27ba034c3c916de 0x139c272843b09d2 0x1fe431d88068103)) (q (w 0x3de06c811a81db 0x46a07dc2051611 0x232201fc11f007e 0x35b2080c8770c76) (w 0x5043844109894a 0x743844161827a 0x1bbc2d48724836f 0x8146a486968387))))) (q (q (q (q (w 0x76e3b588f4838f 0x76c2d485af1141 0x34406985ea83b7 0x7f631788a883f7) (w 0x2672114c9fb09f1 0x50c50c422b800a 0x9b604e8c8e8497 0x1c1a13fc3c509bd)) (q (w 0x5f432e428995ca 0xa2e1bc846318d2 0x20ca13fc27f16e9 0x1e40ec428d92b6) (w 0xa560a28c6c83b3 0x155a152c1051745 0x3d42bf42ab8052 0xb3625987d68593))) (q (q (w 0x6fa167c0ff06dd 0x3c456b41bf830e 0x5dc0c28d4085a3 0x31d40be8c7505a7) (w 0x6fe0be81be85ab 0x3152170c1990fbd 0x23a41aa42e7820a 0x28e42918c7e85d3)) (q (w 0xbde56e816485d7 0x216a17cc10515ad 0x169447f43058c02 0xb7c3f243098abe) (w 0xac01384a08617 0x26942508383061b 0x20c434f4321820e 0x2d042b08d6900e6)))) (q (q (q (w 0x1ffc096801d1446 0x82c44c88a11146 0x13fc17f8b10865b 0x1d44391878f0af6) (w 0xd45b0897d1286 0x240a17fc20b0b22 0x209427f4305860a 0xd1e53989d50762)) (q (w 0x257a1aec10518f5 0x263c63f436985be 0xdb65d0843b15f6 0xdbe1a4834b09f1) (w 0x25421c4c30d013d 0x82c17a803506da 0x59c0828c8e86db 0x59c0968388871f))) (q (q (w 0xbaa1c4c0f502c6 0x1ab412142eb859e 0xe6610581a30c16 0xf9429183ef0451) (w 0xbfe1d882fe8453 0x22821d1c20b0cf5 0x1b4a184c55f0612 0x1e3c24e8a4106ae)) (q (w 0x10841d18b110876 0xe8e51b895d060a 0xbd416782e70659 0x1f9c0718baa85cf) (w 0xdb45f3849f0602 0x2364484885d0876 0xec417f8b6d09fe 0xb3c01a8ba10e3a)))))) (q (q (q (q (q (w 0x3d43a1432d8416 0x10846ba87e51372 0xcb446b88ff1206 0x25f44e58701002e) (w 0x1854173820b006a 0x2812173c30905ea 0xa7a196c20b002e 0xe4c0e78c391046)) (q (w 0x1e3c28785c71636 0x16441a387270ec2 0xc6c18e84210a7a 0x28dc4cd895d060a) (w 0xcb410580170746 0xbd430a84e905ce 0x18645e2429f8612 0x82c2108947109e))) (q (q (w 0xb9c00b876e85cf 0x232446688c7117e 0x13a4184829f112e 0x82c17a8615006a) (w 0xcb63fe83ba853f 0x2354409825d16a9 0x214c0d38a54868f 0x60c12e835b0cda)) (q (w 0xd1c2ae891d16aa 0x10ec269833d065a 0x4a409283211472 0x16542cb85f50a62) (w 0x158428743218416 0x23643828931003a 0x69c337432d8416 0x21343eb803706be)))) (q (q (q (w 0x5fc44f8c5f0dee 0x23544978946806f 0xb740cf82c282ff 0x214c4308b58833f) (w 0x17cc01b817f033e 0x194432785310642 0x285438e86910d86 0x2c744be89cb1742)) (q (w 0x49c094803513ce 0xde10580f501c6 0x64465a82090b15 0xcb401b831901c2) (w 0x58c039802701ea 0x272c2b682f502ca 0x135c092801712fa 0x28e421d84d30756))) (q (q (w 0xd41638ba10e3a 0xf5c1f783f10416 0x28e422d847509f2 0xa7c114836f09d2) (w 0x269a01bc2f50c2a 0x101425b84bd06ca 0x59407a80730fd6 0x134c09281271856)) (q (w 0x208c51c843b09ae 0x82c47d88a711de 0x229c4848421128e 0x1c74380803711ba) (w 0xd42748ba112fa 0xb1c1b782f50c2a 0xde105829f0452 0x8a401b80171335))))) (q (q (q (q (w 0x188201bc20b053e 0x2d545dc864f053a 0x1a4c28f85490392 0x9742e684b51442) (w 0x22fc2108b591736 0x1d843bf8b1d083a 0x250c4f38a151396 0x17442748ba112fa)) (q (w 0x15b417a8615006a 0x169440288c11106 0x8a4462855d112e 0xdc46688c9053e) (w 0x8a446285fd0416 0xde14f8037119a 0x1c92070c07f0e49 0xd5c5e04127803a))) (q (q (w 0x299c3698577188e 0x1e3c3cb8a4114e6 0xec458885910842 0x41e08382b882ff) (w 0x1fb20c8c20b17f9 0x288c3e4838902d6 0x30444ef812d003a 0x6443938437059e)) (q (w 0x237c11489050762 0x233c17a861509d2 0x64601b88a91216 0x38c1cc81a31399) (w 0x58c039830d138a 0x1b0c26b812502ca 0x182c5d086910e3a 0xd4274810710c6)))) (q (q (q (w 0x10ec22d820b11fa 0x18540c8836f1472 0x242c2d288cf05ea 0x236201bc0371152) (w 0x260c1c7410794b6 0x13fa0c8c08b003a 0x58c5d081250e3a 0x132c00b80f5146e)) (q (w 0x226401a820b0b56 0x22fc23d84e911ae 0x67e1b782f50c2a 0x1ffc5d081a51795) (w 0x2f2a0d2c20b140a 0x13fc26b87250876 0x10844ae41a78416 0x1c743938ba10a1e))) (q (q (w 0x5c0d281a713aa 0x108c28741a58416 0x25f404289cb0f72 0x69444b876f100e) (w 0x494096812b0612 0x5c4dc80f502c6 0xd427484cb0416 0x11ec1b784a50c2a)) (q (w 0x67e17a8037033e 0x58a0d2c591070d 0x26e407a89811806 0x2e8438e81a78416) (w 0x185401a88bf088e 0x82c00b899b05ea 0x225c21088c88393 0x272c0d3850f053f)))))))) (q (q (q (q (q (q (w 0xb1c5d0897d0e3a 0x5c4cd81c90416 0xbd430a80350996 0xdbc114820b094a) (w 0x67c274803708f6 0x67e1d88b7a806f 0x17aa0d3c37516ad 0x72624f8c7f019a)) (q (w 0x2db457d85ed0f41 0x82c1d88ba1109e 0x1efc0d187b08573 0xcb65d987848643) (w 0x26da1a3c1bd17f1 0x30e4623435b825e 0x29cc4e587610f1e 0x82c21085910ea6))) (q (q (w 0xd96099817c86bf 0x15e21b6c37f1341 0xc2445488a10d52 0xdfc0de855886eb) (w 0x4cc0bc83108713 0x4ce5d9832d1346 0x237a09bc13706c9 0x1dbc173432d820e)) (q (w 0x35ac30082b886cb 0x21dc43d8d691092 0xc24433887510fa 0x10c0f842b98416) (w 0x1cec22d86a30ff2 0x8544fd8ba90712 0x2dec2bd8519032e 0xec42c8817f06be)))) (q (q (q (w 0x21f443b887b10da 0x1744274886710ea 0x7c6119853d0612 0x15ac13281e10671) (w 0x4cc1bf81bd0aae 0xae20f0c1f1064a 0x82c4368d690302 0xef41b781e119d2)) (q (w 0xdda0f0c4e9006e 0x15ac2bc826503ca 0x6f41c48cb90a32 0xd92099c3250266) (w 0x4cc41a818119c2 0x16441b788bf06be 0x21ac46388c9119a 0x13a40f08897119e))) (q (q (w 0x82c18483bd006e 0x299c623886c8267 0xec42ae84d30e42 0x21f443b887b10e6) (w 0x82c274886710ea 0x10ec1de803719d2 0x4cc29289fb1752 0x30fc1ad8cd083c3)) (q (w 0x2334462855d117e 0x233c43588c71192 0xdc27481e1112e 0x82c00b41338266) (w 0x271c09681be802f 0x145c3e98ca9136e 0x21b443b81910f66 0x8a443980171092))))) (q (q (q (q (w 0xdc43d813309d2 0x11d423d82ea83c3 0x12d412b81fe83e3 0x10844a3858104b2) (w 0x7c427c83d710ee 0x1d843bf8b1d04ba 0x25f44a189e71396 0x2a340c088491ad6)) (q (w 0xdbc114886d10e6 0x21ec0f08d690b66 0x21bc432887d0c2a 0xdc27487f710ce) (w 0xde674820b0266 0x4ce47b81a310b9 0x60607a898102cd 0x24320f0cce3114d))) (q (q (w 0x24120f8c6010c0e 0x24ea0ffc8a90b56 0x82c24742158416 0x95e10585148453) (w 0x261212cc20b0a21 0x82c26b425d8416 0xbae10584d28573 0x143a1b2c20b0a25)) (q (w 0x82c249436f8416 0xe8e1058494871f 0x136a1ddc20b0921 0x82c20143c58416) (w 0xf96105840487af 0x101a1f7c20b0801 0x82c5b543f18416 0x100e1058b508803)))) (q (q (q (w 0x1d7a202c20b16d1 0x82c49b44078416 0x10e61058a64881f 0x1a42223c20b1291) (w 0x82c4f344518416 0x121e1058ba088c7 0x199a247c20b12f9 0x82c49e44918416)) (q (w 0x5610580148927 0xf6a24ac20b1405 0x82c5a443db8416 0x12de10589328933) (w 0x3262029c20b00a5 0x82c4a644bd8416 0x134e1058c368997 0x24fa26bc20b0b31))) (q (q (w 0x82c66944db8416 0x13e6105867689bf 0x273a280c20b19ed 0x82c5d3450f8416) (w 0x144e1058d688a23 0x35d228ac20b1749 0x82c5b045178416 0x20e10580828a87)) (q (w 0x11da13ec20b04f9 0x82c61c44778416 0x153e10587748a8f 0x184a2aac20b0b79) (w 0x82c04345818416 0x161e10589aa810f 0x12122c4c20b1319 0x82c23844858416)))))) (q (q (q (q (w 0xbee10582fa88e3 0x213a2c5c20b0d39 0x82c5ac458f8416 0xb9610582e48b2b) (w 0x16e22cbc20b0e6d 0x82c54a45998416 0x75610581d48b53 0x2022dcc20b14c1)) (q (w 0x82c11c40818416 0x8e638a838e8417 0xa2a115c0270455 0x3fc37a45bb861a) (w 0x16f65a08167020a 0x174e2778a7d1195 0x7c42f8c01710bd 0x17de22c8b8483e3))) (q (q (w 0x34840b1812b0de9 0x1fc37a46138d56 0x13d42304619810a 0x189e4e5836e89eb) (w 0x2434327c4ad091e 0x33a4455465983e2 0x13bc57a88ca8ccf 0x2a5c06f890f08c2)) (q (w 0x22e4333865909d2 0x16cc07980f50a0a 0x210c4528af90fd2 0x244049805b02d6) (w 0x2400e8b410f8a 0x3c407586f481e7 0x174e2e9890e8cb3 0x145c1d582730e4d)))) (q (q (q (w 0x23e40448419082e 0x251c45282df0b16 0x241c487890d03e2 0x217c09288cb0fd2) (w 0x22e46978a7d129e 0x4bc43c80350b7a 0x40c01785d302ca 0x5ac3e286190dea)) (q (w 0x40e07986590fd2 0x241c4a383131155 0x9ce62888a503e2 0xc944558947120d) (w 0x210c19781f104e6 0x9ce62888a50116 0x243c27784e31195 0x594697827309d2))) (w 0x3f406588b910be 0x40c07f80cd019e 0x19643f4816b0f8a 0xf381e6))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(5,1026919682631073931),(6,73450656238788712510881960),(7,657604719695413264),(8,1753174),(10,67963555881682433734205539306254295058),(11,183),(14,1187979),(15,130868802688602808906743815),(18,109412682498185),(25,693282995252667918627511648273),(26,516155),(27,1094496220117393614),(31,55616786497414924738887814),(32,1035908187906162799),(35,69521167655619618109808783),(39,20771479616320841815933116225465679906),(41,11677450286),(49,8744666513181148037259),(52,1058470171944542355),(56,12147908752),(62,1058466322915647623),(64,4442347877523585040137674163486742),(65,37783285803524145505853482),(67,36876591425276533602074650),(68,1040445877024596103),(92,1282437145588709876344517400990511179273355296),(94,4605259070534863879754041146115675686640828450),(95,12618090910408166268950),(96,10268860558),(97,8966135553199758000274),(100,20771215915288153484462606280588328994),(107,127006881923177),(109,120406858768467),(112,8633733831765856927850),(118,8043618165941666365563),(121,1089954130602762273),(123,828746454143230088),(125,1058470171944280203),(128,119859250684016),(131,128651249950816),(132,118211593576471),(135,12550815898),(138,65591900248762061748813964),(147,1053922586885406826),(153,1035927977369919527),(154,12618090910408166268998),(155,124807120380038),(163,1393950399986218991014992530899618894249820194),(173,1728659),(176,102814740168824),(185,2028404386284037923462673126735878),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(191,314441678697115058894462626449786212573244),(192,1035946125889749145),(193,14905419600110310195234),(194,92918531571846),(195,95117554827398),(196,99515601338502),(200,14429839505),(203,194621209362531),(206,106390084321065885076029457),(207,109412398870107956041179215),(210,896306371543924372040243961903),(211,8412683683695116361863),(212,1058470169863979178),(213,10847144907794660253702),(214,13893066897),(215,8670902054335764611211),(217,12765709902292852490266),(219,80274080710776),(223,129202415288454),(224,819750800968704134),(225,8634112134683976319087),(226,1035927981128999046),(227,129207784300683),(228,73450582442805770187129014),(234,1540348728224276502),(235,1053944579802652841),(236,37783101309046414865981457),(237,128658297176175),(240,133054732345422),(241,12323339334091253866510),(247,896305464738879200474060775435),(248,16241320050),(249,842270998598623371),(250,71032804635591001771688075),(252,12416393279),(253,133605830647955),(254,113257952690235),(255,128656685891695),(259,1058470170803527819),(260,102266259734699),(261,569508639652822605264551665696),(262,1053944578930204810),(263,118207634554904),(266,299617157098822182934153723936),(271,128452353101016640017219596),(275,1067478468093370536),(276,12618104419557713788998),(277,1089990971020664967),(278,8117486211428514922634),(279,129207784399023),(280,71032804635591001771557038),(283,11437526291494759424041),(284,15827837888383175671830),(285,247607957310063223079140941863),(286,1490998),(290,1058442681200550027),(293,14698537099),(299,1585320401054597152),(300,1585320401323098144),(302,12987016787981636935697),(304,12349472829),(310,932341339932147846),(314,117660227149882),(316,767558489956276409755230191635),(318,4353913519544891490351),(319,8634067138824709456011),(320,11585104750433446215706),(322,129206173646957),(324,127008761389254),(325,8523368657784717525126),(326,13909362977973501091862),(328,837769598330101906),(329,1089971177462849682),(330,14698381499),(332,950361788171845811),(333,8043428996612623147089),(335,981897974974726225),(337,2454451367623817491130021256298518),(338,14429593735),(339,73450582456316567458594962),(340,102816753819818),(341,1044962120431689863),(344,14942313105852063088706),(348,12765696388745191374874),(350,874016801191291753827765051447),(351,73450914551752541345202310),(355,15436726383),(356,118209245290641),(357,896305464738879200475201789994),(358,7600743172038122463310),(359,133605160050835),(360,13892788359),(361,1040455768535548038),(362,1040445877024604298),(368,11437733490063571353655),(369,1094495670428688586),(370,20273019105527840663590007841042341902),(371,170161456641868701746085727564029883965502),(372,116561924391024),(373,12765696388745191374922),(374,309520677191744295699076333600),(379,129207784128651),(380,14430101639),(381,4908912613378477659318951023722552),(383,20771662180298961502433196991788474427),(385,11585104750433446281258),(386,128655075237994),(387,11585104749883086422042),(388,15705161839),(389,8633760840166997958711),(390,118761685377159),(399,14429921343),(400,8486322008206566809616),(405,927820695659610193),(406,15704367200),(408,11142315338119512449038),(419,1040428282691068039),(429,14429937817),(430,118209513709706),(431,7362824208012079828239192813174863),(434,1585320401323032608),(436,4685796227187585439156907070922774),(437,8670987639222433071242),(438,1044962121572802695),(439,1585320401323098192),(440,307042983687456028022492430370),(442,109416420679159036405989418),(443,846779546095444138),(445,1026938926433427591),(451,109411771653779054783848495),(452,1040455773166362759),(455,12618104419557713690646),(458,6863008549519725232191),(459,80274080710752),(460,302090618845980721978479558670),(461,127008761258150),(462,15705358447),(464,15638077608),(465,12618104419007622332438),(466,1094503917571219657),(467,10335936647),(468,1089999766509469807),(473,2028466291749516073564784185065478),(476,12175256455500821782538),(477,12618104419557713788950),(478,15705260155),(481,16242131067),(482,12765696388194831515674),(483,16241320023),(491,12322920481182758551566),(493,12322920488329584156742),(496,4103505916690493054526937070523963172245274690),(498,12322920481182758518798),(500,8523413693231168536719),(501,13624262795),(503,12322920481182758551622),(504,12322920480632667160590),(505,119854821285981),(512,302093036956032014599437402144),(513,12987016787981636993041),(514,37783396492997435614281784),(515,299615645461932312132019552281),(516,111829918476953285426864178),(519,302093036955874368819055443990),(526,13577366650333038239821),(527,108202698242195238399959087),(533,111225640025575111036100625),(534,34714767716475112885402438281566097306805923577890),(536,579421832554398342737652990090),(537,1026937277300465809),(538,14027440272),(539,12987016787981905813536),(540,302093943650351673080155619353),(545,1532082),(547,302093943945630209039195947064),(548,12470512451469814947858),(549,12470512453668838203410),(552,1945622117153095742),(554,819750800968704143),(561,1891578921624649790),(563,12550750362),(568,11327998199487217364949005654639196555477309177888),(571,37783285803524144297918512),(576,16443482301),(577,12349448337),(578,4243246565901516333082),(579,1873564523115167806),(582,1040445325188653191),(583,1927607718643613758),(584,1909593320134131774),(585,4464634531228745654297),(586,36876591425275983242280986),(588,103371275130816215349125190),(603,1860049875405430843),(606,827013467077824886815739953166),(608,15975362285431414972430),(611,13893157003),(612,824254949210833034),(613,302093036956032012399877275680),(617,302093037177474018173520592958),(618,4665414768478181005326564746280992),(619,299617157098853710880324583456),(620,14698029195),(621,299617157098822180734593597472),(623,36574175471427282584936465),(634,599229175598904761740218744972),(635,14020088509750865256508),(636,302093036956032014598900531232),(637,108202661326189092844003375),(638,12618009843415447429145),(639,12765628834750780792858),(640,36876702132791713634910270),(641,111829918476942290041921591),(642,12215238719),(643,16242262139),(647,198094285300995605387404460046),(648,309521886412797394347226791998),(649,12483674158),(650,37783396492997435882717244),(654,194620672491619),(655,194621209395299),(656,16242262243),(658,15705358563),(659,16242229475),(660,8412701699742960402574),(669,13577348635934796931113),(672,13892968595),(673,1909594969401573435),(674,963872585039945786),(675,63145469517485875874361892038716915792),(677,932341341542989959),(678,886400735498758529248056172582),(679,302093036955874364420471996454),(682,4501469454986541129742),(687,13825335403),(688,113259362132049),(691,13282196222757367775272),(692,2434166482744992868098160277864488),(693,15638003880),(695,111225787599531549473382477),(697,126457662529583),(698,128651250065504),(703,11745280145),(704,255041945181199821217651351566),(707,106393072869272050417238048),(708,12987435652984156684320),(709,302093943945616694392023138360),(711,2535603293493636268004381280665662),(714,20771662187726601738127466991251480638),(715,100949364658410351719751694),(716,106393515834328600525152288),(717,13429788193594314162220),(719,118209782104209),(724,302093943945603184142896840760),(730,126458199982199),(732,2474746159650988266173478805684256),(733,8523368657784717566090),(737,15369650290),(743,1089970077414260850),(747,916112505662633731795905634391),(749,13825335343),(751,1062978719373934731),(753,12765845025675239186506),(756,963836848563445846),(760,16241279030),(763,8523382168583599734931),(764,16443408564),(775,981863890114289680),(776,1040450275608043655),(777,1089955232530702450),(778,14631256187),(779,113804889907215),(780,1089951383904444530),(787,1932097572630626384),(792,15704998011),(800,1693419988264460376),(802,11745312913),(805,133605897912431),(807,2474753588802381252975614229086270),(811,69823804979453883109982342),(812,1089955232597753970),(814,1040455773166624934),(816,309521584070648515997811310680),(818,13208413754460270772294),(820,14351864145614343323654),(821,14352026281799475060742),(824,15089887040847405711394),(825,127243796441494256620191782),(826,1058470171944542378),(828,3547451),(830,14315123789751604543522),(831,936862533691826311),(832,3350797),(834,3547417),(837,14647165183078376472610),(838,282281160255261575416230772770),(839,61579161477211),(841,3187043),(845,12483256432),(848,7600747692134249873486),(850,3219811),(851,13651680614313188261938),(856,3547439),(858,1094495119531794579),(859,117656066662489),(860,3383607),(861,120410617364619),(862,100949475365900790123339790),(863,1040450824827379878),(865,3547447),(868,3383611),(869,837748699420827695),(871,113643491687329513744031769),(872,8929282601847367581903),(873,12322906976431257542726),(874,3219795),(875,80273610948675),(876,111829881506892948957519927),(877,1040449725315375251),(878,14647165200672710262850),(879,33853022344527157685223464),(881,100949254004974105169363023),(882,15052993570294320398402),(884,3318099),(885,80273610948709),(886,1053927534754840682),(887,1035908187906162790),(889,12212194965348715659298),(890,1089951383434608754),(891,262466865186225991416331452422),(892,8255332464),(895,3481935),(896,3514703),(897,851282596369686674),(898,80273610948720),(900,80273610948728),(901,14765744330),(902,292183169117072673797571133462),(904,3449175),(906,3514711),(909,16242221173),(910,3416411),(913,3514715),(914,1053922586415644778),(918,1094495120403906699),(920,1094504467595583690),(922,34156139369260888311283782),(926,1228939),(927,1089975026223218802),(928,1040450275608510671),(931,981897975645864011),(933,1053962166686457949),(934,126035018231867612016033842),(936,3481963),(938,126456051982451),(945,837768498281513018),(946,1053955574985613390),(947,93696990426909539201114150),(948,122408203798455938494070850),(950,1035907085977919535),(951,119858982215770),(952,3416435),(953,3449203),(956,8523413675636835025030),(957,34156139369260888915304480),(960,13892722715),(961,837771247731761298),(963,126456320352314),(965,227808473316528056540720521230),(966,1089997561312190569),(968,1532046),(969,1026919682966675598),(970,113809252540462),(973,8633913992245169733770),(974,14020088512500382261301),(975,1035889492785487943),(977,309521584070549423609587621913),(982,2329668603827992449123508991316224334333540157312899424290),(983,1089970077414260853),(998,684627416971264024),(1004,963869287847886937),(1007,11437499272096421175334),(1008,133053390217312),(1016,129204361674891),(1017,14429937811),(1018,103364026327180),(1020,837749804301860922),(1021,7896026202252887867535),(1023,927821796849270862),(1024,12483256427),(1025,963869287847886934),(1027,981864992377716826),(1029,80273610948704),(1031,124806650757288),(1032,11745255569),(1034,1053944574902657067),(1036,8633918497494601515146),(1038,12214829175),(1040,99517682008208),(1044,98967590600828),(1048,927820693310414895),(1049,11437499272096421175318),(1059,102262836715632),(1064,7464496230087827692049708358574128),(1066,1062978718233125003),(1068,837768498281513083),(1098,16241352763),(1109,16241868923),(1110,14362214489),(1112,1035947769452257382),(1117,128655343706208),(1161,3039575),(1162,783705507583754289),(1163,12322934001327489499206),(1167,125359158403281),(1168,8929151952371149840465),(1170,15436464239),(1172,128657491705979),(1173,12322888959833724805134),(1174,126451421356128),(1175,126454038577241),(1176,10201464921),(1178,3449209),(1186,125908511481958),(1187,302093037066712479041694851134),(1191,133055538217083),(1192,309520677191744295698673778750),(1193,1035907085978312785),(1194,3481959),(1195,981886983549706264),(1198,12214788208),(1200,123315045737123898500644930),(1201,972895730972352647),(1202,1026940026280878283),(1203,8412692695292820635790),(1204,3023183),(1205,13577348635934797389872),(1207,309521584070549424160954171448),(1209,1058448728514674830),(1210,747749032988717620942231429162),(1213,36573843357957120254591001),(1215,133605428519059),(1217,1204366),(1219,8523413693231168536710),(1220,292183168969494213759305252886),(1225,8523422700980246069390),(1227,12214788183),(1228,14362787959),(1229,15436529783),(1231,13872496542762007986201),(1232,1044962120431952007),(1233,1094477525801844870),(1235,2028466290842674116885172300431366),(1236,837753100084912186),(1239,1044962121573064870),(1240,1044962122311065775),(1241,599233709255209296722970951818),(1242,12550815914),(1243,14429667481),(1244,14429659278),(1245,114363102445713),(1246,1058448728716075162),(1247,13892968602),(1251,1253523),(1252,13688047119174080364604),(1253,3514721),(1256,3449143),(1257,986403780672577675),(1258,3383643),(1259,12987052816778052313120),(1260,8486186877131357364311),(1261,2842939),(1262,2580791),(1263,80273610948732),(1264,1099011909875818634),(1265,963853891463290969),(1266,1040449725382910154),(1268,747749032103273901555815071761),(1269,3481903),(1270,1094498968963571890),(1272,8043465042452072341537),(1273,1040450275608019079),(1275,127008760782983),(1276,8671005660219421343883),(1278,2810167),(1279,3383639),(1280,133605831123122),(1283,819735405792378934),(1284,2454456321499705461409618837618702),(1285,4192710258614144095408718211193115768867061794),(1286,2810191),(1287,1040432131183337622),(1288,1094503917571096746),(1289,2892119),(1290,3416445),(1292,13892796555),(1294,113811266068650),(1295,6862873421734660751393),(1296,14315123807345938333762),(1297,11745312907),(1298,10336018579),(1299,12550611091),(1300,16309330098),(1303,78624410157102),(1305,96217603424395),(1306,113811198787734),(1307,12214788192),(1309,13873041532197352112184),(1310,684625766025912344),(1311,14698070163),(1312,3383631),(1313,2892111),(1314,2842967),(1315,1094503917571162290),(1316,11142315338119512449051),(1318,990912328639307915),(1319,111229661888683680580976687),(1320,14698274955),(1321,8486484121853924925523),(1322,886401642488316187993707167782),(1324,1053905541636317280),(1326,133605831155922),(1327,34760417753075723381891134),(1331,3481969),(1332,15704899695),(1333,2974031),(1334,128654538301536),(1336,14295900304),(1337,3383659),(1339,221199),(1341,101717040799896),(1342,1794190),(1343,70730204160225930346872970),(1344,2292179712603247737977171568050193),(1345,3383667),(1346,8634062630277010899082),(1347,120409074057386),(1351,16617114724944771795730637837180223498),(1352,1228947),(1353,1761427),(1355,14765162635),(1357,14698602643),(1358,15906611372),(1359,2028448957264014187361744988487686),(1361,13872496542762679066649),(1362,12013748371),(1363,1089975025887764634),(1364,96768768655499),(1366,96218408689806),(1367,747749033136291575730863915022),(1368,12282183827),(1369,14698340499),(1371,936862532081139847),(1372,916113412504594915006008148018),(1373,95667176079409),(1375,70729023284802011896602667),(1378,69823878784448976383066262),(1379,1040450275608436886),(1380,1089933788496666641),(1381,1026921881922764939),(1383,14429569159),(1384,128657558978707),(1386,886400735498758529246915125295),(1387,13892763783),(1388,129207784136843),(1389,1058466322848465038),(1390,129207784038539),(1391,1040455769877831815),(1393,963870386017198219),(1395,133049028092016),(1397,1089992620221554834),(1398,916112505662629218849355423799),(1400,113643491687329515422146616),(1402,990912328639266955),(1403,96218677321870),(1404,8929151952371149709393),(1405,3416427),(1406,1035927976296177703),(1407,11208343687),(1408,14765744211),(1411,1228827),(1413,15638143153),(1414,927808051544481870),(1416,14020088508102268911676),(1418,120960977133715),(1419,1089975025887764626),(1420,1094495120404332698),(1421,13577366650333239574576),(1422,3449191),(1423,1040449725315760270),(1425,11812593803),(1426,8966144560948835467414),(1427,586853402463107160786244788366),(1428,981902926401323098),(1429,968389382498762887),(1432,128452869835063674763034666),(1434,1794198),(1435,113813011087535),(1438,1040450275608486038),(1439,1049452525919731854),(1440,1163403),(1446,69823878775441777262977166),(1447,123617129618052973334986786),(1449,13892763787),(1450,2535600817311215543840439949131810),(1451,8412683683694915035271),(1453,1094498968963555482),(1454,118211594494102),(1455,1058466323049701515),(1458,133056142303399),(1464,963853890657984601),(1465,127007620407462),(1467,120409141239986),(1468,1058470171944542412),(1469,13356005721448725102666),(1470,12322934001327489499150),(1471,103367400792108542938767439),(1472,1053959970750283865),(1474,1040449725517127830),(1476,114363102093451),(1478,13892763793),(1479,7896044216647773003834),(1481,13577312604388663763017),(1483,8966176092744169619654),(1485,13577312604388730871887),(1487,102266258841655),(1492,133605831114962),(1494,116009685147786),(1496,71032915212461105579409543),(1498,102816485294234),(1499,770207355635908746),(1500,2535581007851665260734022372622370),(1503,8966158069548157419667),(1507,111225787599531549674766416),(1509,118211594018951),(1510,118761685926023),(1512,129207382007947),(1513,63145794036039534116643755205295996973),(1514,8966176092744169717970),(1519,1040455772629491847),(1520,8929066404872709161106),(1521,127558852821031),(1522,127008760471591),(1523,118761685926041),(1526,114852565094406983399596124),(1528,133605831155925),(1531,7627097171416302116710106792591401),(1533,2535600816102142132265419658395682),(1538,1058449279075868826),(1539,1094503917571219669),(1541,1532054),(1542,932356186829086859),(1544,127008090284167),(1545,297137346941367964621597106216),(1546,8486322025257252274310),(1548,106390084312058685821747280),(1549,124807925784691),(1550,8117517736626174992524),(1552,8560329705972183711912),(1555,1089998115900416135),(1558,122408351372412926619615298),(1559,12655011434997830320184),(1560,12987070831177098764368),(1562,8929070911221921120426),(1565,1058449279075893421),(1567,309519165923820841466545766479),(1569,11585118260682304167978),(1571,111225787599529900205940815),(1573,792728651904958600),(1576,13892796561),(1579,1044962122311327951),(1581,14698537105),(1582,1058472918575866025),(1588,972895730300936330),(1589,13355929156955920621615),(1590,12617998490),(1591,130870278536229392593797134),(1592,981868841540862042),(1593,8523413684433464967302),(1596,968356942811578464),(1597,98416425255046),(1599,8966135548799832473746),(1601,579425458483194356600140841094),(1602,8633913992245169840270),(1603,114852565098911132379742253),(1606,1695883),(1607,788210208669253766),(1608,916112505662633731796509712434),(1609,129207784546474),(1610,13577312602188029493265),(1611,8634058125027579388042),(1613,1089968428347703312),(1616,8412526043962652614802),(1617,133605830852786),(1618,6863008530825745580095),(1619,11745280135),(1620,11745304711),(1621,981886985562701887),(1622,14698094739),(1623,8412526042313250930856),(1624,886400735683257500131486654502),(1625,2535581007247460636867287574519822),(1626,99517547561103),(1629,1094503917571063974),(1630,1094503917638443174),(1633,842269349196808334),(1640,981868288160776281),(1643,2393596706639118028016075976294470),(1644,6863008546769201127487),(1650,1089950282781990928),(1652,187),(1654,8670811983991209574535),(1658,96768768532615),(1662,8670996655768945770638),(1664,127243944051481690294075442),(1667,15638143161),(1670,12617908281),(1671,1058466322915647630),(1678,117657945710681),(1679,10201276503),(1680,10268844167),(1681,14362542169),(1682,1053910488633172043),(1684,972895727415115923),(1687,1089954680358510679),(1689,972878686729740424),(1692,1433739),(1694,1035941172315086919),(1695,133602945056915),(1696,127008760987814),(1697,96217133350928),(1700,129207784317098),(1707,10201063448),(1708,986403777450991755),(1710,1053941280395296874),(1714,8486430115490425069607),(1715,128658296397871),(1719,40212230100847404154865805395885539360),(1723,1035926881885814886),(1725,7969961829223145488518),(1729,1261703),(1731,128656685785135),(1732,109412398870107956040917039),(1734,13825065023),(1738,1040455770481934478),(1739,1860053724233056318)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404417 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40e17882ef0b9d 0x9ce0aa891f0245 0x240228bc0f302c5 0x172c1d581e5050a) (w 0x1d842cb823f0662 0x365c12d87010d62 0x16cc483848f08a2 0xd442188a515f2)) (q (w 0x253c3e280970132 0x4c430986f510f2 0x1cc0f8812b025e 0x3cc28b816700ae) (w 0x4ac30c8166850b 0x1fa40b587c502c6 0x3ce46d80f3050a 0xa1601a8ce910f1))) (q (q (w 0x125228bc18d0ad5 0x27fc1dd45bd83da 0x2a122e9c77f0876 0x2bdc0054613819e) (w 0xf5a005c2011986 0x290c2cb420192d2 0x199e331842306ca 0x19b64958a0d16fd)) (q (w 0x30d2337c1bb0ab1 0x49451a42a98552 0x87410b82808cef 0x1a4602286688cf7) (w 0x23f234ac4410745 0x148c16346979162 0x1c541d1469d8612 0x1a8e3a684868d3f)))) (q (q (q (w 0x1242354c3c909cd 0x13bc12c46ab9662 0x476013811c8d5b 0x1abe45a860d10b5) (w 0x7dc191826306ed 0xdde3a8849083ef 0x95a06ac0d50525 0x6f42a546b38842)) (q (w 0x1b16380848e8a97 0x16ac31b83b10d55 0x1b1e2d889748d57 0x212209dc13b021d) (w 0x1b2a370c03519d2 0x1b2e1208243157e 0x1b9625384ab0dc9 0x1b8e31b86c50dc5))) (q (q (w 0x12bc12b8a13017d 0x8e611c848e8dcf 0x365a378c5af06c2 0x16e2383c0350c6a) (w 0x25c56745b98b4a 0x24ac0398a7c8e43 0x18a42f785108e53 0x1cae2d0848e8a23)) (q (w 0x12521bbc3770af9 0x20ca24ac60704f6 0x12cc072838f13fa 0x21e407286e68e5f) (w 0x1cde435886d0fa6 0x1d0e1e682050b19 0x172a0fac3c903e9 0x108420342018402))))) (q (q (q (q (w 0x237c5be88a8880f 0x1d3621084768e93 0xeea3a7ca5911a9 0x118c388840101b6) (w 0x1fb431487e88ea7 0x1a561b086948ebb 0x28623afcb7111b1 0xcac46c476b8282)) (q (w 0x18bc47e47758ac2 0x18ec45f477d90e6 0x1e5e21283e48f0b 0x32c0178b41191d) (w 0x2cdc04e89bf02ce 0x1e86072838e8f33 0xb456b47a5895e 0x2ec410547a78ff2))) (q (q (w 0xbc3cd8b8f143e 0x1fe4016837b1952 0x26fc0b3886d00be 0xd4438809d10f6) (w 0x21c43c9807104ce 0x82e01a8267013a 0x18412780350f4d 0x150404e820b049a)) (q (w 0x82e6c6879919d2 0xcbc1058ce91059 0x5c370420b806a 0xf8c20a420b8416) (w 0xf1c11c437b882e 0xf1e25682588473 0x89a1f1c4ad04ad 0x174c4cf42278a72)))) (q (q (q (w 0x14e62f285ed0bd6 0x174e13582f10671 0xef45bb83250c61 0x136439247998c62) (w 0x1ec600489e08f4f 0x1e5a363c32f0d8d 0x18343d247978b4a 0x1e2e3c5820a8f4b)) (q (w 0x2ae23dbc5a314a9 0x293413f47bd8bf6 0xb2e31b82ca84ff 0x82a0d3c349034d) (w 0xb1c25e46678cce 0x1f56540820a897b 0x82a3f7ccb30415 0x17f42c542a38546))) (q (q (w 0xe662d883988b17 0x193a1afc62b06bd 0x17ec288464f8bfe 0x1bc630486f08a23) (w 0x1cba100c5a50401 0x16ac17f472f85be 0x2e0a0800a85ff 0x35ba371c5ab0dc5)) (q (w 0x1094172482383e2 0x2f62d780bc85cb 0x1eda0bfc63702fd 0x18a43de45af8bfa) (w 0xb2e2d582ca8c6f 0xe620d3c34d034d 0x17ec3974399865e 0x163e2d0858e8e5f)))))) (q (q (q (q (q (w 0x2a17fc62d05fd 0x1824371400b8122 0x16562d285948dc7 0xb9a172c07905c9) (w 0x13bc0bf42e78b4a 0xbc4177800682ff 0xc4c24084e28f6f 0x120632986ce8627)) (q (w 0x1aca2bac57511bd 0x18e443246cf895a 0x12b410a47bd9116 0x77404d8b3e904b) (w 0x20ae1be89a1091a 0x128c09f837f02f9 0x1cb622b872d164a 0x20b6608837f0511))) (q (q (w 0xde40018b4d18d1 0x20d632b865d13ee 0x18da41bc31d190d 0x1e43e148398882) (w 0x1eec48a89e89077 0x237c317886c907b 0x278c27787da907f 0x122412b8365095e)) (q (w 0x180416f84469083 0x116c14785ea908b 0x213669288ce851f 0x226446b832d0d55) (w 0x21343a4484f917e 0x24223a4c8a91216 0x272c24748618b72 0x11f42fc48638b12)))) (q (q (q (w 0xf5c5be832a90d3 0x15dc53583d68657 0x22c627788a88aef 0x101a431c99b10c5) (w 0x22c444b440785be 0x22f61b082289163 0x23ce2728aeb09cd 0xf6402683f90ded)) (q (w 0xae431b80bb0036 0x275454183bb05d6 0x11042fd862913fe 0x163200dc4ad09de) (w 0x13da05dc585044e 0x13e25a84bb009e 0x9ec1e289db060d 0x16b42de42278882))) (q (q (w 0x17741378a0e87b3 0xfe62e885190a4e 0xeea27bc79f1145 0x18bc3e945bd8876) (w 0x7f443346f78fda 0x1e7e09f81be83fb 0x1f2248ac42110ed 0x17aa48cc7b30c5e)) (q (w 0x138c63d80cb02fa 0x115c5e683cf093e 0x18ec46642e385c6 0x168c47045eb90f6) (w 0x1e412d85809237 0x24760018a7e8b03 0x248e43b85a110e9 0x21a493c3b107ad))))) (q (q (q (q (w 0x16c145493383da 0x24de4b189e5082a 0x2186453886111b9 0x1ee0f5807b0731) (w 0x1e6213cc0e704f1 0x7ea143c507050e 0x131424f49398a46 0x31a41cd44c5889e)) (q (w 0xdce2918373074a 0x113c5008bf11af5 0x24ee25684ca8737 0x94460a80311239) (w 0x7b43634031813a 0x24f622b8bca923b 0xb0a49fc9a31379 0x1cec5a785a90916))) (q (q (w 0x12444aa85490a3e 0x30324a0c4510d86 0x9ec2044943879a 0xe941aa44098bde) (w 0x13bc32743a5980e 0x5ac26549498c5a 0xe9c53e494b8846 0x1bcc1dc43a78262)) (q (w 0xee629883dd043a 0x230447585d7115d 0x14b61e185330a5a 0x1f222ebc4ad0451) (w 0x1bce3dc87c71072 0x22cc47d83e311a9 0x22be38a83ba9073 0x21b2459c027156d)))) (q (q (q (w 0x18b43f647858f0a 0x19d439248c18fb6 0x3b40be87f90c72 0x21561e688548ceb) (w 0x253606780cb0d51 0xd92395c62b0e55 0x251a2dbc6510b6e 0x2ea24a7c4f1096a)) (q (w 0x25660fd845d16b6 0x2b7a4adca5d1799 0x6f46ca495f805a 0xc3c128496393ee) (w 0x25c0dc816905ae 0xb5e21d86368373 0x25845fd8bd3169d 0xb6c2108947129e))) (q (q (w 0x187c2b1878f0ec2 0x1442187cd970efe 0x365c393836f0b7e 0xae22dfc5fb0c52) (w 0x3fc38442b9948a 0x5141534969820a 0x25b6592872d027e 0x25a40a184570d75)) (q (w 0x266c30088f112da 0x1834008860703e2 0x126c63f46bb856a 0x116c5ea497198e6) (w 0x2b744fb839b0e12 0x1834008860111e2 0x266c30381f10a46 0x7ec0b44975856a))))))) (q (q (q (q (q (q (w 0x71c4b8416981fe 0x18040b3810512d2 0x266c291897502d2 0x1834008860703e2) (w 0x5840b24169856a 0x18340088601020a 0x25d40b3816912ea 0x4b4095870882c3)) (q (w 0x59c5a0896882d3 0x25c6300860d0022 0x24c4b48bbf0e11 0x15c428749758132) (w 0x14c212825b0402 0x197c03f80910f8e 0x4944db450f80e6 0x1464147887a8ae3))) (q (q (w 0x1bec57d8b7b034a 0x116c251835707e2 0x1fc02989690e12 0x196c32f808b010a) (w 0x25d445383b100e6 0x181c0f8899b12e2 0x584481860d0022 0xad440e86bb0ede)) (q (w 0xf1203fc6011212 0xd1405b8449160e 0x2f1c04b85670e12 0x1d8402986e90e8a) (w 0x1ce434989690e3a 0x1bec520825f04b6 0x249c10081970a1e 0x1fc3e384250aee)))) (q (q (q (w 0xec440e89090b22 0x25c40398975114e 0x1aec3b781611206 0x194c32d865f1336) (w 0x1834008860b0c02 0x58630381f1056a 0x414107816b001d 0xdec1aa420181fe)) (q (w 0xa3e15a899a84bf 0x5f422d80ff1709 0x14d45a680990126 0xde44a2825e868b) (w 0x11264ec88d484bf 0x261c01781b9184d 0x1e6a0dcc1bb0cde 0x1fe2287c17d012e))) (q (q (w 0x159e0b28a23012e 0x1b822bbca1316fd 0x5c2824653973e 0xfd61d583f48a0b) (w 0xadc05f89130c6d 0x189a15bc4410576 0x25bc3bf87890036 0x9d42f782b70c46)) (q (w 0x44277865f10f6 0xd400b88490fee 0xade01a88790037 0x56c0b18c7b148d) (w 0x71c4b18ca50256 0x33a443982b70a46 0x14142b68017006a 0x59c0828ca4856f))))) (q (q (q (q (w 0x2a4c2b38cd9025a 0x5c01a82b719d2 0x8143fc42b78a0a 0xd466c8acf182a) (w 0x14f42828a93002e 0x3a41d142bb856e 0x129c2558711134e 0x1e2c495866d0dfa)) (q (w 0x110410583610cbe 0xbac61889a68c4f 0x1bec520871d0e4e 0x30c2336c4ef0c5a) (w 0xeb44d386e50aee 0xd84331866d07de 0xdba2bbc4410416 0x15dc2558b7f1426))) (q (q (w 0x189c03b80750002 0x1d6277820b0846 0x6e15d856d0035 0x147c52080150e75) (w 0xdbc15e870d0e4e 0x82c1b086630cbe 0x1ecc211827500ef 0x15b405b801b1022)) (q (w 0x21943fb84ef0a0a 0xaec00880351092 0x6e10582b7002e 0x1c34073807500ed) (w 0x15b432f842304ea 0x219443787f709de 0x441b080351092 0x5c10582b70576)))) (q (q (q (w 0x329467a816680eb 0x1d43d98267048a 0x5c01a801b19b2 0x21b200dcce90a0a) (w 0xd400d807599d2 0x5942f1886c8037 0x1d843f789d500e6 0x94c13385c90f66)) (q (w 0x82c1d885050cc6 0xd400d88750b22 0x83c25040778ab6 0x9d425f83571646) (w 0x13bc61f8735094a 0x82c1d8850510da 0x6c43a859110f6 0x156c03b8245806a))) (q (q (w 0x21cc130817e80ef 0x198c122886d0aba 0x6c43a887b0416 0xb40e2417f806a) (w 0x5c128855102ce 0x2dec1ab851904ca 0x1d845208a7307de 0x1f5458d807303ca)) (q (w 0x99c3d984250fde 0x164403b817f04a6 0x21d41d885050cc6 0x21dc10580350036) (w 0xd7c0cf4077806a 0x14e4436851909de 0xa843d1887910ea 0x82c43b81d705e6)))))) (q (q (q (q (q (w 0x3942a282d90cbe 0xc7c00888490fa6 0x141400d803510f6 0x6e03b801703f2) (w 0x25ec46e407799d2 0x25820bfc8530fba 0x67e20084cb0852 0xa9400e8a930de9)) (q (w 0x6f404b8250838b 0x1cfc18a813703af 0x8bc293820318ba 0x25c04886f4826f) (w 0x141c35483c283f3 0x5c5538c6c848b 0x5920a2c3c3028a 0x208419c42b78c32))) (q (q (w 0x1fa215bc2b70577 0x348445c890d0872 0x50437a82bb054a 0x2c5c14982a1056e) (w 0x9bc00b885f050a 0x51442189070b4e 0x51409e8aa4828b 0x169c48341458886)) (q (w 0xbb4256890c8527 0xa8646d828503e2 0x232c421890f0526 0x271c37a42b781e6) (w 0x26e41688093057b 0x12fc48642f3914a 0xc54176890e862b 0x1fa4079828503e2)))) (q (q (q (w 0x1fa2179c8b905e6 0xbcc4654315862a 0x236c42182b70526 0x13e4277890e8527) (w 0x16cc1fb81c515f2 0x22e4079828503e2 0x3cc150890e838b 0x236c14985b3038a)) (q (w 0x71642183c31196 0x16c02884f515e9 0xe9c30c809f136e 0x7146568a7d0262) (w 0x13e4265831509d2 0x210c2d980f307ee 0x241a149c28503e2 0x22ac14982a18842))) (q (q (w 0x1bd2149c8db028a 0xade1688cad0496 0x2292179c131136d 0x7160e28293056e) (w 0x21c10f804500c9 0x171433881e7047e 0x67c2d4853b0d02 0x190c323825d0996)) (q (w 0x12fc16f84f30bea 0x7143f488231546 0x299c4f589cb126a 0x169c2a1848f08c6) (w 0x241c486890f1156 0x51443c80f311b6 0x223c40f801710be 0x210c14281f111d6))))) (q (q (q (q (w 0x5160178ada80cb 0x67e1b084ad071d 0x7441c9861d0ad1 0x32a469c82bc838b) (w 0x4f44de41d180ca 0x19437a8c7b043f 0x97404b8cec84bb 0x25c3c8425d80ca)) (q (w 0x26fc032429380ca 0xade14986f5027a 0xea44a586450f89 0x22e469782b7114a) (w 0xa4c37a813d01fe 0x196412e87e90a0e 0x976032828503e2 0x9740a08a2300c9))) (q (q (w 0x9c3cd425d91b6 0xa4e0328003005a 0xade37a80cb0c25 0x217c16182d91595) (w 0x2aa44d881b10332 0x2f1c129855b0f1a 0x19414288ed1636 0x14840f8854314ce)) (q (w 0x108446d41b19202 0x114436180e30362 0x243c4528285112a 0xaf612e81f110f2) (w 0x232c17f84ef11b5 0xaf415b81f1121e 0x97443c88a50526 0x159434642939202)))) (q (q (q (w 0x93412985c912d6 0x15ec5bd81e503d2 0x23ac40f84130756 0x1e742a1875114ce) (w 0x22546cb878f0b22 0x194487828503e2 0xaf604e8064856f 0x8342bc82110d19)) (q (w 0x15942ae824d03ca 0x2c6c5e381b104a6 0xa4c15e82b70832 0x207c48085910f3a) (w 0x2434071806511d6 0x243c2a1875114ce 0x11443618d970f1e 0x7c412e8879112a))) (q (q (w 0x1ab446d41b1850a 0xb0c4a6861d1196 0x8140cc885f0dea 0x33d4126824f0376) (w 0x172c2e382530f1a 0x2434071828503e2 0xb7c161420d80ca 0x13243f4885f0423)) (q (w 0x93c10281990cb2 0x38c14281f1049a 0x13c427c429380ca 0x8342e68bfb11b6) (w 0x2434447881f0832 0x11443618d970e4e 0x83615e828503e2 0x343c465819d11b5)))))))) (q (q (q (q (q (q (q (w 0x326c3c98297041a 0x23b415e829304a6 0x150c533890d01e6 0x1b0c6cb8727121e) (w 0x97443c889508a2 0x1940d8828503e2 0xa4e25c8844841b 0xa4c15bc1d10fd1)) (q (w 0x15942b18bfb16aa 0x109464a82970b96 0x223c40f8c9b0f26 0xa14487806511da) (w 0x236a149c01710be 0x1fa407788b90d9e 0x1bd414bc2c305be 0x93412782050332))) (q (q (w 0x5c42f829319ea 0x150c53380e301e6 0x1b0c6cb8727121e 0x97443c889508a2) (w 0xa4e032828503e2 0x38c14281f1052d 0x8140cc86f50be2 0x94c67a824d049e)) (q (w 0x365c39380f30526 0x21e444a84510d86 0x19414281f104ba 0x112c36a86988527) (w 0xeec2f981ab0766 0xd641b182c30066 0xb7c25986bd133e 0x22e43cb83d710be)))) (q (q (q (w 0x248405b80fd0fd2 0x7e432c80ff0f8a 0xa4c039808b0122 0x1b0c0d8820d114a) (w 0x1bfc341877f0e2a 0x150c6cb848f08a2 0x23ac40f890f112a 0x194119828503e2)) (q (w 0x97443c80e301e6 0xce45285a5121a 0xf0c2c5882b11f1 0x194142803315b6) (w 0xbc3f4890d05be 0x243445c84b3004e 0x6ae082885f0fd2 0x1940d587f10de9))) (q (q (w 0x30541e68b1e8357 0x42c0fc82050066 0x1940d5802d0dea 0x6ae25987a08067) (w 0x241a019c03302cd 0x7c404381b18b4a 0x19c20fcc8a50c5e 0x24d43b0864717ee)) (q (w 0x118c6cb84f912c2 0x16942dc84210976 0x223c40f8907121a 0xc6c14281f111d6) (w 0x18bc45281f9063a 0x74401941f991b6 0x241c00b82bd00e2 0x173c21784771202))))) (q (q (q (q (w 0x9941338c9b120e 0xa140f8825304c6 0x8360fc88db00ca 0x1b244e5878f0b6d) (w 0x18bc14080870d9a 0x77c081802484bb 0xce41268415044a 0x1f1404780b10166)) (q (w 0x960328419085e 0x93410289830de9 0x13e42d08901057a 0x7c412e8319004a) (w 0x123446d862f050a 0x2c603281f9041a 0x13bc46582bd14f9 0x241c0fc88db0162))) (q (q (w 0x2e4c0a385c68163 0x1d8401284f90c92 0x365c18c831d0636 0x23e448385a3010e) (w 0x223c40f820d0162 0x18bc14281f111d6 0x9648781f911b6 0x326a058c4cf07dd)) (q (w 0xada081c0651592 0x7c4265890d097e 0x22920a3c0f3050a 0x15fa0efc1470542) (w 0x12b411c81f981c6 0x16bc47c83791172 0x10540cc8357120e 0x2c74032808f049e)))) (q (q (q (w 0x10640f8828508c6 0x77c0a3890d0206 0x23c56487c4811f 0x4dc032408f828e) (w 0x23e04785071156 0x40e59b8b650b19 0x4de48085a1120d 0x1c40194147811e)) (q (w 0x5c1338793120e 0x51c03288ed013a 0x6c4452403383a2 0xce0478033028f) (w 0x79407981250049 0x19450e820310f2 0x4dc0198065137e 0x236c0478147011e))) (q (q (w 0xce2ff893a804b 0x1b7413b843f0bb9 0xdc43ab87590cd2 0x86c0e785c10b36) (w 0x153c1c580490032 0x11443588cb10486 0x121c3b8849112aa 0x16b428d837707ba)) (q (w 0x16ac36286d28033 0x121426886a28093 0x18042f7827b0a2a 0x32ec01240658c5e) (w 0x4b40958178811f 0x13ac2768a2081e7 0x2c6058836e826f 0x741528a930f99)))))) (q (q (q (q (q (w 0x13b420d836e828f 0x7464f680248363 0x142425a8bfb0a8d 0x17bc20286210a1a) (w 0x365c3c7877f0e4e 0x10ec31b87ea83bf 0x118c13d877309ce 0x1d745f086070fa6)) (q (w 0x2c642d987ed004a 0x288c02d87d70f9e 0x4c43e6809300b2 0x1f441d38a9b14fa) (w 0x5fa0f8c0171aae 0x2bf446a88d90aba 0x39442e417f91ba 0x10942c0420d8fce))) (q (q (w 0x1e644d18506844b 0x1f3211cc009000a 0x6c43e425d82d6 0x359200dc0351956) (w 0x228a131c32100f2 0x277418342659076 0x17b4274821484ef 0xa0622b8024842b)) (q (w 0x92141c2830049 0x179c01242858bca 0xa5e29180248527 0x1482150c9a30049) (w 0x178401242b78ba2 0xbfe2278024857b 0x1182183c4530049 0x174423243158ba2)))) (q (q (q (w 0xd7e22e8024863f 0x149a1b8c45b0049 0x2ea4012438b8ba2 0xea65ea80248727) (w 0x921d9ca010049 0x1ad401243dd8e62 0x10fe5cb80248827 0x92221c5d10da1)) (q (w 0xa9c012444b92fe 0x113e2e88ce4854f 0x1c6a229cca30049 0x174457344578ba2) (w 0x11762e887ae88b7 0x92230cc7f0049 0x1ec40124465964a 0x30e0618024891b))) (q (q (w 0x92250ca110049 0x174451d44ab8c96 0xbee2e882fa8973 0x1a9a264c5d11155) (w 0x17443f044cf8ba2 0x8ae2e8822a89a3 0x920fdc1fb0049 0x7240124037806e)) (q (w 0x13ae2e88b168393 0x782167c2cf0049 0x17444d941e18ba2 0x36006802489db) (w 0x92154c5d10551 0x174439b44f5948e 0x143665e80248a13 0x141a1e1c5d10785))))) (q (q (q (q (w 0x1cb401245078ba2 0x148e51480248a43 0x92293c5d111e5 0xdcc01242e385c6) (w 0x14e64b6802486e7 0x9229dc9390049 0xd1401243a5874a 0x14b62e8852c868b)) (q (w 0x920dcc5d10371 0xe6c0124547927e 0x131626280248737 0x9206ac5d101a9) (w 0x1744122455192b6 0x15964ac8024848b 0x922b4cd3f0049 0x17440814577927a))) (q (q (w 0xafe15f80248207 0xd52012c69d0049 0x2ec1e082e91236 0x1fe2174c39d058e) (w 0x15c121872503da 0xf060b1816700e6 0x1de45f807711bd 0xdb66088b0b06d9)) (q (w 0x4f40a0817d045d 0x31741c585468b03 0x7dc29a880f0016 0x2e1018581176a) (w 0x7de09f84591589 0xc04882051829 0x22fc25688cc88b3 0x198c2d680528a8f)))) (q (q (q (w 0x16de50981348b03 0x17062fd855d1961 0x16e21cbc2a5072d 0x21b442488670c0e) (w 0x9ec20745c590ee 0x173e13d83d88b9b 0xa4c4cc85ed088d 0x2fc38884628ba3)) (q (w 0x16fc30f45e18c0a 0x178e39382568b7f 0xa4a068c0d10525 0xa5c11745e584de) (w 0x13bc31684f8845f 0x17c60cb83768bcf 0x17d63db80390245 0xcc2309c4ad0b15))) (q (q (w 0x287c43646198146 0x59c100880a8c4f 0x3fc63c4647959e 0x103c08885e08c97) (w 0x2fa32cc0e50c0e 0x22f215cc4410572 0x27fc21080bd08da 0x7ec0668464817b)) (q (w 0x17920e8c2a703a2 0x4fc0be41fb8bda 0x214c306884e854f 0x1de03b884e88db) (w 0x1712249c5ef0925 0x25222f2c86d143e 0x1fb43f587e70b4a 0x198e3ee87d70fb6))))))) (q (q (q (q (q (q (w 0x233c46682df0809 0x19b61e180e50bc2 0xdba2c3c4e90b0d 0x1c44393813507fa) (w 0x306209ac71f13aa 0xbac1fd83ff0b6e 0x118a09ac441026a 0x272420443fb8ee6)) (q (w 0x102610182b687ff 0x13bc302813505d9 0xee01d811a8b6f 0x2372302c44109f9) (w 0x10245ef43f387e6 0x50451144098a96 0x19c62a0826c8cdf 0xada204c66f0812))) (q (q (w 0xaa419c400b8016 0x261c1248247002e 0x1e4419280970016 0x1104351400b8812) (w 0x9262828052848f 0x21b450f86670f65 0xeac53e864500e6 0x10ec27184e709d2)) (q (w 0xd443d87d30926 0x102665685668553 0x189c21181310a11 0x21b4424820b0f66) (w 0x3cc1264493806a 0x124c133808b068e 0x50c3fc43478022 0xf0c2f04493827e)))) (q (q (q (w 0x148c14c85c28a13 0xc9414a4299832a 0x215c30088f0852b 0x11742ec4523802e) (w 0xa6413d89450a36 0x118c3b9887110ae 0x23a429188590b42 0x5c0c98ce9072a)) (q (w 0x258222ec18f032a 0x20dc30f8b4f0ac6 0x1f6422b840517da 0x221c406852b11e2) (w 0x21641ca882910ae 0x1dfc0c781950326 0x21c42d087070f1e 0x33a414c88e90a46))) (q (q (w 0x20dc06445c3802e 0x115c173879d0ac6 0x221c406852b11e2 0x1d340e7878f10b2) (w 0x117444e8b9b072a 0x168438387610b86 0x33a414c852310e2 0x63c4148591002e)) (q (w 0x32647481950326 0x1e3c31082dd009d 0x157428085110efe 0x315c4a282e9096e) (w 0x203429b8353069a 0x23a42918857110e 0x23c442c839510e2 0x5c674829908ae))))) (q (q (q (q (w 0x23945bc88c309de 0x20a429a83510192 0xba60ca8193031e 0x1f6422086610d45) (w 0x230c27782e91006 0x20a41a8853516f2 0x21641ca88e90a46 0x9ec0c781950326)) (q (w 0x324472887110ae 0x33a414c845711e2 0xc3c20240c9802e 0x215c443880d0a56) (w 0x21641ca85231052 0x23c40c781950326 0x5c674829908ae 0x23a4064889d0b4a))) (q (q (w 0x18745dc8b9a85d3 0x215c443880d05b6 0xe544148859129e 0x2fdc0c781950326) (w 0x169438387610efe 0x33a414c845710e2 0x32444e8421002e 0xba425d88e90a46)) (q (w 0x2f8c47042e991e2 0x1b0c1748af10fbe 0x169438384510efe 0x23c422b80c9113a) (w 0x21c41ca88590532 0x654474852319d2 0x14dc0c9818f0a6a 0x26e2064c01710ae)))) (q (q (q (w 0x324469418f80e6 0xe6400b8a068193 0x1e54049802700e6 0x65661783ba8327) (w 0xadc5b9830706a9 0x156456d88b306f6 0x55214cc0c9004e 0x123a02ac05500be)) (q (w 0x160439242e98d3e 0xc3e35b8910860f 0x8b61a784750459 0xd3646485a31189) (w 0x2eb42dd8b7304bd 0x126c24b89370a7a 0x118c13d8d0084bf 0x70c37787f90a36))) (q (q (w 0x27fc2f141c38e4a 0x348c45983bb0832 0x10ec07180110216 0x117a1a8c017019e) (w 0x6521a7c34f077e 0x236446e892d05be 0xd4469188530fba 0x16d4008843b01c6)) (q (w 0xf2418f808f002e 0x5c085802f005a 0x29f41ea4195819e 0x2b8c1a78099032a) (w 0x65600b80cf0216 0x281c3aa88190385 0x141c12f835d04da 0xa0422683cb09ba)))))) (q (q (q (q (q (w 0x33c21d83f70416 0x277a1a8c105002e 0x2ca41ce835392a2 0xfdc105864b0516) (w 0x4141d580cf0876 0xfaa1a8c351092e 0x6541a8835d8126 0x281c30586ee86a3)) (q (w 0xd441ae83958516 0x125c0828017019e 0xd741ea4351832a 0x14c2d8835286bb) (w 0x9b459483950dde 0xf241e6864b0516 0x654082849706a2 0x33c21d83f70416))) (q (q (w 0x320cac3ab002e 0xc7c0c381850312 0x3c406783c9079a 0x36064819501ea) (w 0x65407a834f06b9 0x1d4a145c00d019e 0x18343cc85810fb2 0x61463d81890e4a)) (q (w 0x202c1368a07030e 0x3414583cb09ba 0x65407a80f10022 0x33c07183f70416) (w 0x1834174400d802e 0x97c639801106ae 0x7b42c081930dde 0x1e6440c87631aba)))) (q (q (q (w 0x31ec0c4817d0176 0x1e545038187030a 0x594013809d0126 0xfdc10584e508ea) (w 0x5c067843b01c6 0x9c6394193801a 0x18da0cac017082e 0xe8c008425f84f6)) (q (w 0x10ec07183570936 0x64e09881928517 0x9b21a7c58105d1 0x82c1748a691a72) (w 0xd5c21d80e307ee 0xbc24d80cf0022 0x1de21a8c193077a 0x81c1488353831a))) (q (q (w 0xa5c0bc82050766 0x265c1a8435d8942 0x117c1a5838506ba 0x126c0178011063e) (w 0x64c0068017019e 0x9c049817c8327 0x2cdc0678195082e 0xe620cac00d0326)) (q (w 0x1c943cc87f903da 0x1cc0af858d062e 0x5e40be8c7b082e 0x6543778017140e) (w 0x64c59b8053019e 0x6561fb820b001a 0x32340ca8099082d 0x8b2006c193001a))))) (q (q (q (q (w 0x57c100831508f2 0x33c405800d011a 0x13741e288068327 0x4940af84170756) (w 0x1c920afc0cf0876 0x1cc2058aaf06d6 0x1ac4145815f02ca 0x123c22887150e46)) (q (w 0x31ec4da86750ff2 0x68c2d8817902fa 0x9b40298017047a 0x57e1fb820b019e) (w 0x734174836702e5 0x1554008821303d6 0x26ec03982010732 0xa2c16182c5082a))) (q (q (w 0x123c231871513a2 0x57c4da86750ff2 0x10ec07185b10346 0x31ec00b800d047a) (w 0x1bac0bc86d71016 0x82c067826d00a6 0x1284183415f87ee 0x31cc1ab840d05d2)) (q (w 0x38c1fb820b0326 0x195c00881790876 0x5f4136815f0dde 0x19d20c9c017019e) (w 0xecc22f4195936a 0x84e54381cd863e 0xd3a0e6c17d0399 0x8c420b872506ae)))) (q (q (q (w 0x59410981cd09ba 0xfdc10581950326 0x5e463d843b01c6 0x57c37786570022) (w 0x5c067817d04da 0xbfc41a415f8192 0x183430580110dde 0x9b40be815f0c0e)) (q (w 0x32400b823d019e 0xc7c14b83d482bf 0x2eb406782990ab2 0xbc1bd8417020a) (w 0xf120c9c15f0132 0x13f4387871d0d2e 0x65646a88c50fc6 0xf1416181110fb5))) (q (q (w 0x1c5439189d10776 0x446306848f08c6 0x44453881ad0c29 0x4940ca85b10346) (w 0x14c1fb820b02ca 0x160c56d825108be 0x10ec1fb820b0a4a 0x348a088c4170756)) (q (w 0xd320cac0f1020a 0x123c0b28125078a 0xeec38787150e3a 0x38c1fb820b032a) (w 0x4430680990876 0x6560828017047a 0x82c160826f0185 0x4bc2f541cd87ee))))))))) (q (q (q (q (q (q (q (q (w 0x1c5c36181cd05be 0x2304691860d0776 0x38c18f819502ca 0x3c404c823d0876) (w 0x4141d580170022 0x13740b24195819e 0x440c98111032a 0x41407888b3082e)) (q (w 0x2eb40af8099005e 0x3411e80cf01c6 0x1732006cc8d002e 0x98c63741118992) (w 0x57e2b9854f08a2 0xd520c9c2870c61 0x3244b241958192 0x84e0648b56839b))) (q (q (w 0xea2116c0c912cd 0x32400342638192 0xa1e064891e800f 0x264a14cc0c9087d) (w 0x32429442e98192 0xc560648ca0860f 0x119218bc0c9195d 0x324139431f8192)) (q (w 0xd2e064843284e7 0x14820fac0c903e9 0x3243db434f8192 0xd560648cfc86a3) (w 0xe921aec0c90a71 0x324118437b8192 0x7de06481f68463 0x7421c2c0c90be9)))) (q (q (q (w 0x39410840c98192 0x202c568874683a3 0x24404b808b0656 0x22ec247870100e6) (w 0x21b401a88d70b42 0x6643b342119132 0x168423189d1190a 0x22ec436803511b2)) (q (w 0xcae00b885311ae 0xcac46c809d0421 0x84446c432b825e 0x594674832b137e) (w 0x5c51b42118656 0x202a108c2110657 0xcd45918395938e 0x2e2416a43359952))) (q (q (w 0x106449689bf0a82 0x99c23b85c90eea 0x1d8419a833904a6 0x236419685a11b2e) (w 0x237c16c832b11ae 0x237416f87dd0aea 0x846108801710a6 0x1d6108803500e9)) (q (w 0x144c2c081ed06ed 0x15b43de8341067a 0x2cf2108c865006a 0x2bb2195c741001a) (w 0xcd619f83410c6a 0xcfc19e86770789 0xe9658e84628747 0x169c1a0833b15a9))))) (q (q (q (q (w 0x17bc26943a9911a 0xece19f83410c52 0x104c4e98b2b0dad 0x222c44183c90502) (w 0xefe31586290c5a 0xa2444883b3052d 0x2224445832b06f2 0x2c743a883a916f6)) (q (w 0xd0419e84630922 0xefc44685a7065e 0x180444843bf9126 0x1f21dfc3bf07d7) (w 0x2de42c286d707da 0xa5c1e4806903ea 0x1cac1d4888b1112 0x220c389871512aa))) (q (q (w 0xcec25689510452 0x169c197833f067a 0x22143068893111a 0x1a61df88811122) (w 0x183403483b31121 0x169c19783bf1102 0x1a64178893111a 0x108466b84ad1121)) (q (w 0x221419f833d0676 0x1a443f88810c1a 0x1f6417888d0b4e 0xf120fac9511109) (w 0x7d2114c3f114ee 0x220c449833f067a 0x15441cd41f58b4e 0x222414b8b5f04c6)))) (q (q (q (w 0x2c7439583a91116 0x221448b86fd0e02 0x224444983b30502 0xcbc19e833b03ea) (w 0x1f41f5888d0b4e 0x1a6417806910fe 0x123c37f87230451 0xcec441863b0922)) (q (w 0x1f62d3833f067a 0xea44aa85431125 0x32414b81f59112 0x169c19782b500fa) (w 0x222c432888d105e 0x1f603483eb0422 0x8a619a863507f5 0x169c19783eb00fa))) (q (q (w 0x1a4432888d105e 0x169c197822880fb 0x1a4432888d105e 0xefe48b88848767) (w 0xcf419d84910dfe 0x223441785a7065e 0x1f603e88810c1a 0x1f41e4c62f1125)) (q (w 0x8c203ec06910ca 0x18ec4448883052e 0xecc24783a91116 0x20bc2d3832f0422) (w 0x21fc0348865111a 0x1c4c4aa871500fa 0xcfc19d85d68463 0xa5c4168656865f)))))) (q (q (q (q (q (w 0x2244197888103ea 0x8441d982311116 0x223441785a7056a 0x1f443f806910ca) (w 0x224a034c161110a 0x1994448407d8c56 0x8a20fac463163a 0xcec0fa4211806a)) (q (w 0x22242d180350682 0x33a443283c9111a 0x8a6314889283eb 0x1a411783c910c9) (w 0x8c403e888a8463 0x219203ec1f50452 0x13d2114c03519d2 0x1d0c51a800d18f6))) (q (q (w 0x14ec118c29717be 0xa5c5ef87430dae 0x7d42d2887f00d2 0xcd444685a11116) (w 0x8a403e848f0eee 0x1774137821e865f 0xd043bb81f5045e 0x123c2d0888b067e)) (q (w 0x2194446822900fa 0x25ca10fc069065e 0x21543a183cd164e 0x87c36b809503e6) (w 0x8bc2a585dd04de 0x21fc19788650406 0x123c2d085a51116 0x223419f83410eee)))) (q (q (q (w 0x1f403481f50452 0xf140a4888283e7 0x5262a581250dae 0xcfc19e8203137a) (w 0x1d445bd8892843f 0x8be44585a10922 0x22341a0833d043e 0x1c8c03e81f50452)) (q (w 0x301210fc06903e6 0x168444582030292 0x13ac2ee8771090e 0xd0419e821f04de) (w 0x1a444682b5067e 0x1c8c03e81f50452 0x40c128414983e6 0x1a41028095079a))) (q (q (w 0x38c08281d48207 0xdf456d88830746 0x1b5a04dc88b0136 0x1684445809b0206) (w 0x22340a488650422 0x1c5403e81f500d2 0x220a04dc1f30e46 0x28d4092813f078a)) (q (w 0xcfc19e81d501c6 0x1c8c38a807d00d2 0x3fc174410383e6 0x1a404e81f50206) (w 0x21fa04dc09b0207 0xcec04d8149877e 0x7cc380888d067a 0x1d0c5ef86d68137))))) (q (q (q (q (w 0x26c14b80690206 0xcf419d814903ea 0x8bc0f98701111a 0x22341a0833d00fa) (w 0xdba034c3eb0452 0x5c425407d89d2 0xa0c610406980d2 0xa4204dc297031a)) (q (w 0x143404d80bb036a 0x33a4264409b852e 0x41407f89de8177 0x323415281768207) (w 0x156c5498b0d135e 0x113c2d482fb128e 0x19b416f85e908b6 0x12fc2fd83c3108a))) (q (q (w 0x52400b823c8293 0x13c2df414982d6 0xc6c11e81df05ba 0x17bc28a8511002e) (w 0x1f6c3f687cb0fce 0x1dfc3c781490fa6 0x1a41e185fb1b2e 0x2a4c15281b6809f)) (q (w 0x9ec32c80110293 0x5ac3e38017047a 0x13c466887b0fd6 0x2a4c2cf404f8786) (w 0x100414d890a836b 0x365c393825705da 0x75614b8452836f 0x18c20efcce90c29)))) (q (q (q (w 0xdec56341f38472 0xdcc14c41f5832a 0x98a101c00306fe 0xa5c00483710736) (w 0xa4428b809a8423 0x26c1a984528137 0xd2464983e7040a 0xa5c23082ff03ea)) (q (w 0x26e1018211037e 0xdec0fa82ff093d 0xf9c103809a83eb 0x8440fa8297037e) (w 0x1841ee80170406 0x324c101821102f2 0x128a030c29703ea 0x27cc1bf8289057a))) (q (q (w 0x7d631982468137 0x5c4dc8cad19b1 0x136c0c88a1e840f 0x10844d485ef05be) (w 0x81c3e9886d10f6 0x33a443b884910fa 0x82c32f80350a0a 0x5c00d4191802e)) (q (w 0xaa20c8cce90322 0x6c43e8653068e 0x21dc2a282a310e6 0x1f4c072887b05be) (w 0x5c42481910022 0x6f46424191806a 0xd409f849319b2 0x32a424942078ca6))))))) (q (q (q (q (q (q (w 0x194c00d81910812 0x6466748017006a 0x3ec2b289630ff1 0x6443298035052e) (w 0x1fe2108c01719d2 0xfdc01a8a8506be 0x84410381910416 0x258a10fc01719d2)) (q (w 0x87c1af81bd0a1e 0x8441038a23150a 0x644329820b07ee 0x29f20c8c01719d2) (w 0x33a400d8653012e 0x2b442b34207802e 0x194c10583f7006a 0x81c249801719d2))) (q (q (w 0xd467480170036 0xb7c26f886c840f 0x102440887d30f66 0x212443b8493037e) (w 0x21ec0c8845910e6 0x5c00d8653040e 0xa8a103c03519d2 0x41416f80110a8a)) (q (w 0x32a40b387d301c6 0x644439884910ee 0x25c01a801b10f6 0x5c6748653040e) (w 0xd62ae86248037 0xf1402283db153d 0x12a44d38a0905d6 0x6c03484410962)))) (q (q (q (w 0xf143488718808b 0x1a44d384c307e2 0x5d42a688128323 0xe942a4420782de) (w 0xca105c01b0c12 0x84600d88a70eca 0x2a3a10fc4af04ad 0xde4144422980d2)) (q (w 0x8e65078052845f 0x2172123c01712b9 0x3fc18f4263802e 0x13d447b4283827e) (w 0x6c4518a850de2 0x150453485d08513 0x4fc00482890d52 0x32b43f384b306be))) (q (q (w 0x1a6c00d8909116e 0x38c06687e705be 0x4fc4848163195a 0x5c42e8283056a) (w 0xa8418982928507 0x4fc00480050506 0x31ec51f428386be 0x28fa144c0050012)) (q (w 0x146394299819e 0x103414186a9056e 0xa6e00b813f09ce 0x133a151c45b1211) (w 0x121c3b88a7d0536 0x1aa4141824514d2 0x6c123813f0532 0xa0c00b885d04f6))))) (q (q (q (q (w 0x4fc4df424590ee 0x116c3114245848a 0x4ea14cc909115a 0x916122813b8512) (w 0x1f9c46c875f1295 0xb1c2ed82388537 0xaa618c83028473 0x10ec1fe807d09c5)) (q (w 0x8e203ec3bb071e 0x10e448442398036 0x1f9c4238a9b116e 0x2acc42e827b195a) (w 0x6c141813b10ee 0x8340fb88b6857b 0x91415e82c701c6 0x3f4144823885d3))) (q (q (w 0x22da11cc245057a 0x7dc46c875f00fa 0x1c544518247027e 0xba441986c11396) (w 0x1f9c16f813b10ee 0x91415e82c71212 0x1f611c885d0506 0x1dfc03e80ff0971)) (q (w 0xba416f88330d72 0x4ec43b82830fce 0x289411c890910ba 0x129c0e2407d827e) (w 0x107c37882c3075a 0x239c47b8133097a 0x255424787011146 0x176c23189d10922)))) (q (q (q (w 0x6c034885d0c1a 0x6ee0dd85688277 0x10ec162826f09e9 0xafc10684fd0332) (w 0x1b0c42e87e7116e 0x6c39389ff0e66 0x18607f8060838b 0x87a11cc5410611)) (q (w 0x22dc32d87e7038a 0x7140b58d42838b 0x14ec118806111b2 0x271c3f380050472) (w 0x74448441c58376 0x6643d287170d86 0xff40308987116e 0x144518309004a))) (q (q (w 0x217432d89c70fce 0x150400d81c50376 0x150416341bb91b2 0x1ab448541bb8376) (w 0x1e944ff87271192 0x22dc0028c7306ae 0x14ec558885d0fce 0x271c46c806116e2)) (q (w 0x31443e141c580fa 0x14ec46c81c502d6 0x249453484ab0bb6 0x271c3f381bb00a6) (w 0x4d445141bb8036 0x1f0c4858c5109de 0x19543f388c902d6 0x6e209acb71116e)))))) (q (q (q (q (q (w 0x38c1068a8307f2 0x1dd410f86e70e4e 0x176c16380530c8a 0x110432d86550fce) (w 0x2e20dcc01b116e 0x14c2c085b10d1e 0x22dc5b8881b0a82 0x4ac09a81b907ee)) (q (w 0x1f446489c70376 0x2a4c46c801b00d2 0xedc34985f0826b 0x95447f867d02e6) (w 0x6840cd823f09ea 0x9c411d81330346 0x206c41982c10586 0x1b0c358885d11ce))) (q (q (w 0x1a400d863b08a2 0x6e416f89088373 0x15040b2805300e6 0x33c3f38c510f86) (w 0x1f44648135019a 0x217407f88b70c1a 0x2a4407180cb01fa 0x166a07ec01b138e)) (q (w 0x1d6c0d98087043a 0xac44d38129070e 0xd8c11488ff102a 0x6c427a843d06b2) (w 0x4ec27e87a5017e 0x239c40d88d90ebe 0x1c9c45182f50fce 0x123c39187151b2e)))) (q (q (q (w 0x83431d84910ea2 0x6c03482b5116e 0x33c066807300a6 0x2dc0b181650c8a) (w 0x232409a812b01fa 0x6c4e38a9300fa 0x1f0c00d829a80a7 0x4d44e38a9300a6)) (q (w 0x228c03e88c90c76 0x2a4c45b405381fa 0x14e13180530c1a 0x2fe02987f310ed) (w 0x83428482a1021d 0x2fc45b875f002e 0x1f44648009000a 0x21dc09e8135138e))) (q (q (w 0x742029c01b00a6 0x90205fc01b0346 0x6c12140fd8036 0x4a600d82c0821f) (w 0xb1209dc01b0585 0x6c200413d8036 0x6e600d84048363 0x103a0e2c01b05d9)) (q (w 0x6c21c420d8036 0x87e00d8d96843b 0x251a114c01b088d 0x6c22842318036) (w 0x8ee00d84628473 0x123a11fc01b090d 0x1a43b442418036 0x603480008487))))) (q (q (q (q (w 0xac2123c06907c1 0x1a4510425580d2 0x9c6034866884c7 0x297a00ac0690029) (w 0x1a405c42898036 0xa6e0348b548173 0x1eb2150c01b0995 0x6c27c42b180d2)) (q (w 0xb0600d8500856b 0x282a161c01b12f5 0x1a461642c580d2 0x5ce034817285d3) (w 0xbae034801b08e1 0x162a176c01b05f5 0x6c2c742fb8036 0xc0e00d859485ff))) (q (q (w 0x16a2172c01b05c9 0x6c2dc43138036 0xc7e00d83688637 0x193a173c01b05cd) (w 0x6c365432f8036 0xcee00d8510866b 0x1b9219ec01b0de1 0x6c1bb433f80d2)) (q (w 0xd1e00d86aa8683 0x1d4a1a9c01b0dc5 0x6c41e43698036 0xdde00d886086e7) (w 0x21121bdc01b10c5 0x6c13c437f8036 0xe1e00d84d484f3 0x1caa1cdc01b1291)))) (q (q (q (w 0x6c4a043a38036 0xea600d874c874b 0x62032c01b00c9 0x4da00cc0690036) (w 0x6c0bf413780d2 0x12600d804882ff 0x57a019c01b0065 0x6c2db415f8036)) (q (w 0xece00d8612875b 0x70a1dbc01b0bc9 0x6c33141c38036 0xf2600d846c877f) (w 0x1712088c01b0221 0x6c2f343cd8036 0xf8600d8aae87bb 0x2f21f3c01b0cd9))) (q (q (w 0x6c1e0406980d2 0x74600d81d0817b 0x6da027c01b009d 0x6c28441b78036) (w 0x6e00d81f48783 0x8320fac26f0251 0x249a0fdc22903f6 0x182445e42298b56)) (q (w 0x9e6306827887d7 0x7420d5c5ff0355 0x13341e041d18bfe 0xfb62ff88248783) (w 0x17020cfc5fd033d 0x180c34a43f18b42 0xfee30385ce87f3 0xbb205fc5fd017d)))))))) (q (q (q (q (q (q (w 0x16941b942ed8bf6 0x70e14781c286e7 0x2541e58139060d 0x4e614084e2812b) (w 0xcfa183c27104c5 0x39c245801507b6 0x9042ea88ae867f 0xb7c072837f041a)) (q (w 0xf6e2d2890a8797 0x1f8a0f7c3b503dd 0x3a1dac7bf02d6 0xb7c3eb425d84ba) (w 0x8c43f34401914e 0x230411e87eb0c02 0x10163f687db09de 0x1026045809d0f69))) (q (q (w 0x3234205caff04d9 0x102620487b50a82 0x1024207c5a50f85 0xb40df440982d6) (w 0x2e34016826c8827 0xb1a20ac541191a 0x59220ac415037a 0x99c126841501e6)) (q (w 0x2ab2079c4090116 0x20ac1da44098116 0x323413687c30b46 0x10240b587b50a82) (w 0x1024207810d01e6 0xae2079c16b01e6 0x445b8808f0d1e 0xbc092802d1192)))) (q (q (q (w 0x1c1453e80e3020a 0x32340468b8d18a2 0x1954451805314d2 0x9242d385b3021a) (w 0x169c3e180f3124a 0x23e0b580f30492 0x1c12079c5a70fce 0x169c64680f3138e)) (q (w 0xb443f340f38492 0x23c12485a701e6 0x168c41587e281e7 0x59c13680f10fce) (w 0x3234079809d0a82 0x16943f340f3811e 0x32a40df43b58fae 0x10560608d39081f))) (q (q (w 0x16cc5a086a102cd 0xc22060c0c10492 0x3061da80c1082a 0xed63ff85a50e09) (w 0x10560488097138e 0x105620a85db0491 0x30420a8a3d0fcd 0x19c2060c08f01e6)) (q (w 0x1182079cc8d05a2 0x13dc0d54415852e 0x8142ef44338fce 0xf2c04784da840b) (w 0x1be446c82df08b6 0x10e642e89090fce 0x169406081e109b5 0x10f405d83ca887b))))) (q (q (q (q (w 0x1e7a21ec2df0eea 0x110a0ebc14303ae 0xa9e244882b054e 0xedc13d82771065) (w 0x5e40de8097155a 0x79402e82a7027e 0x39416f810d002e 0x49424480bb0016)) (q (w 0xa9e09f83b484ef 0x10f20ebc27703ad 0xf2c2d288990c8a 0x1cba13bc6070176) (w 0x228c21c887707fa 0x188a086c607021a 0x78443383b7851a 0xb7c303810d0b4a))) (q (q (w 0x2741aa410d81ca 0x5c00581d7021a 0x181c05d83cb0912 0x7445f286248017) (w 0x1c5c4ff86c30efe 0xadc18f8357071e 0xb7c30380e50016 0x156c18483128017)) (q (w 0x181c09d81990aa6 0x17bc0ff410d856e 0x1b0c3bf82390c46 0xc7c1bc810d0d72) (w 0x4405d82df0c0e 0x7fa086c2b70016 0x188c2ad85ef18ae 0x1b0c3bf82390c4a)))) (q (q (q (w 0x21f20ebc2b70d72 0x156c674855305c2 0x7fe30381b90626 0x25432e85f702ed) (w 0x38c0eb81ff0612 0x181c15b8389021a 0x2c00880bb05be 0x25c1b6824e812b)) (q (w 0x75e07f81f6821b 0x50c04880631539 0x18e5e88205079e 0x18c1da81bd0219) (w 0x1694151406383ae 0x1694464410d83c2 0xf6c45841d7912e 0x6c20f0c1d709de))) (q (q (w 0x8c438241f7896a 0x158400e82a50ffe 0x201a0ffca9306de 0x7415289df09de) (w 0x1f1a102ca930c1e 0x8140ff84bf0292 0x23c10f872702d6 0x7fe00b823d02c2)) (q (w 0x139c064805b02f9 0x4c453e83a719d2 0xa8e54d8281002e 0x77e15181df03fd) (w 0x1f1c22784bf06fd 0x12fc2f7837e83ff 0xa9400e814913be 0x8f454980bb03fe)))))) (q (q (q (q (q (w 0x77c0b5808f002e 0xb7c08881fa83bf 0x3b4071800d097e 0x2e340a48a7d0ff2) (w 0x2a4c04681ad054a 0x80456b40ed991a 0x2a4c64680ed001e 0x8f40b0816b011e)) (q (w 0x442007c1df002e 0x802076c2f50c0e 0x13a0a4c1671682 0x7c406089f119d2) (w 0x9720d6c00f028e 0x12720efcc8d0132 0x14402b8a97183a 0xc341f2825d06ae))) (q (q (w 0x101412084a50e02 0xdc21181611182 0x1cc0d681df0fae 0x51c06087a90292) (w 0x8f400781f11526 0x2a4c1cb400f802e 0x192c56b880a80a3 0x23620a4ca93191a)) (q (w 0x6b643688d703b2 0x15520ecc22b0405 0x7640efc8d51576 0x1cc12488df035a) (w 0x1e144058647012e 0x8f40978131025a 0x1443dd8a93002e 0x76600781491132)))) (q (q (q (w 0x92400b81df0479 0x3b416f88dc83bf 0x20fc0d681df0942 0x1f7400b823d10da) (w 0x1cc07180510f76 0x59402d805911be 0x192c69c82490b66 0x52444c81d902c6)) (q (w 0x192c02c8467001e 0x3c0ec816302ca 0x9c4299867c801f 0x9ec0f381eb0bb2) (w 0xb7c17d40ed82e2 0x22644d788d483b3 0x20ca0efc5b30b62 0x622084c1b90212))) (q (q (w 0xfe0c6803f01de 0x3e41a8803b000d 0x3be06081de8077 0x22ec43684c10471) (w 0x15dc01b40f991ae 0xdc40684037813e 0x5f40bd845281a3 0xa942fc80d102f7)) (q (w 0x13144db89b900ae 0x13bc1b7418d81ea 0x1c9c46a88c511fa 0x77410f85550aae) (w 0xd6c19c861504a6 0xec1a880070296 0xac014816100e6 0x25c12485db0aee))))) (q (q (q (q (w 0x12940c68ad70eea 0x17e4068817b061a 0x26dc02b80f5098a 0xfd42cb40079372) (w 0xdbc10288b100de 0x1be57e83728077 0x1ac401d88d91132 0x90411c87270e02)) (q (w 0x10d412485db043e 0xc8c61d403b8eea 0x14942ce803b0c2a 0xa4201dc01708a6) (w 0x15ac2ab803b06b6 0xdc25280070316 0x15dc0d3830d0426 0x25c56b80290056))) (q (q (w 0x5842fc80d102f6 0x26e402b8073002e 0x3d40c684c5136e 0x5c11e800f000f) (w 0xae4e381868053 0xfc15780a90671 0x62406380d10236 0xce201bc2ef00ae)) (q (w 0x84410811b055a 0xbbc01b82a5012e 0x3d44db89b90052 0x4c41154021801e) (w 0x5a2014c9b71372 0x115407789af05da 0x26e402b8249013e 0x5c01480bb136e)))) (q (q (q (w 0x3c17882d90042 0xc5a01dcd07094a 0x26e402b803b0056 0xbc40108029136e) (w 0x70a015c337001e 0x5dc0df83111a82 0x34c06a817d02f2 0x271c0be403b8876)) (q (w 0x15fc04683831842 0x127c251856b0056 0xbc4199803b16ba 0x2ec4db89b900ae) (w 0x5c11e802901ea 0x35da015c00f0042 0x1c146a085ef0582 0x277c0bb81870e12))) (w 0x26e402b89c702fa 0xfe01480bb136e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1841990940500246534),(3,968372886199746615),(5,4685778889075712102660426466517017),(6,14161666199),(7,14429650977),(8,1753174),(10,8296332505088187711695009974771730),(11,183),(12,11327998195403995034260151152720303148608314982434),(13,35667591841231097664561202),(14,1187979),(15,130868802688602808906743815),(16,14429339681),(18,124808395112559),(20,118207768748147),(21,118209916600353),(24,70730646931628243549544618),(25,36876702105761318703857696),(26,113643491687327865483493432),(27,532368926505230876242697306226),(29,287229558231017265745451698243391720415287),(31,7932910691997279215704),(32,1035908187906162799),(34,2121223768175686199295002012355088957203417605191363608582),(35,69521167655619618109808783),(36,36876591411782778559782982),(39,539798077787366052957143138337),(40,14429593696),(41,1204336),(42,120959903367307),(48,1058472920454684786),(49,71032915284528047546818671),(50,309521584070634994201329623095),(52,4605264516216032274536673765187844167745265698),(55,6125857207733420650942277050032175),(56,12147908752),(58,15704907872),(59,8634058124472454217770),(61,36876037883342183842832395),(62,14698045552),(63,9731760183),(64,4442347877523585040137674163486742),(65,37783285803524145505853482),(67,36876591425276533602074650),(68,1040445877024596103),(71,61029405171737),(74,4746655841747786254216188591005721),(77,8523364134390055624818),(88,58492806411720046517302208087007551558),(92,156547503123621811077211596800599508926496),(93,1007731),(94,6125867112461775318902312425349158),(95,93696215596118192817561625),(96,7449878561),(97,8338910223695174844530),(100,8338914727845095194738),(107,127006881923177),(109,120406858768467),(112,8633733831765856927850),(118,33798585869366627178416443062912552510791769800710),(121,13892968601),(123,828746454143230088),(124,579412157790097099043658653710),(125,1058470171944280203),(126,11142328842871013425166),(128,119859250684016),(129,118207634555004),(131,128651249950816),(132,51511946074702875080516385136190095415),(134,113257550340207),(135,11142328842320922066958),(136,460549362169086659174687236118),(138,65591900248762061748813964),(142,7969682571958972121223),(147,1053922586885406826),(148,11437512781245968695318),(153,1035927977369919527),(154,9865920623),(155,14315123814493904920648),(156,990912328974418034),(157,11437512781245968597014),(158,11437512780695877238806),(162,8670956116771471474823),(163,118207701721112),(164,14430101600),(173,1728659),(175,4665464295147507778444010981810218),(176,974903),(185,247605841542286926641138581510),(187,91819019944070),(188,94018043199622),(189,810728206537638002),(190,124804368777350),(191,8486322012607902048303),(192,1035946125889749145),(193,14905419600110310195234),(194,92918531571846),(196,99515601338502),(199,14429659151),(200,1166155099111988465741792064865502645890500888385588709059758664073222),(201,15704957051),(202,14228750536),(203,194621209362531),(206,106390084321065885076029457),(207,103367622153040725921095702),(210,896306371543924372040243961903),(212,1058470169863979178),(213,12618117929805699014681),(214,70729023199253961954942993),(215,8670902054335764611211),(216,36876591425296876782157856),(217,12765709902292852490266),(218,14429905041),(219,4421921857203969767236548443176992),(220,4612231017211601027128),(221,80821755969647),(223,129202415288454),(224,819750800968704134),(226,37783285790007848596078624),(227,129207784300683),(228,68312278770055771986509938),(230,119311240405195),(232,11437526309087280939033),(234,1058472918106128498),(235,119860592762970),(236,36876702119275416187756569),(237,128658297176175),(240,981897975914307677),(241,12323339334091253866510),(247,896305464738879200474396319755),(249,15704678523),(250,11437787534908165906454),(251,302093943945603180294874767392),(252,11745239063),(253,34894709642942844192610408130316525590),(254,113262180917326),(258,981902922777075728),(259,108207346889268452538310691),(260,102266259734699),(261,36876296250373398602637350),(262,36876591425274334310449174),(263,118207634554904),(264,4746593934769785788550385945395232),(266,606657416866013586888434581536),(270,36876702105755818997989401),(271,227057339383918),(274,34155954825249060334985233),(275,2474738725360811892185242351779866),(276,12322906976431257542670),(277,981902925864427635),(278,977397681265098894),(279,1040455773300908239),(280,36876591438807675664269391),(283,11437526291494759424041),(284,237502699847790),(285,230905630081134),(286,1490998),(287,228706606825582),(288,235303676592238),(289,14942407690241203429452),(290,120410415980656),(291,500916249596007452945182747866694723174472),(292,1425454),(293,14698537099),(298,1824012830304206920),(299,1585320401054597152),(300,1585320401323098144),(303,111830250545370408382062647),(304,12349472829),(305,1747451636638908488),(306,927820695592099855),(310,932341339932147846),(313,63173163170321964681232520),(314,117660227149882),(315,34231170694464329118797781868099330073),(316,11437373171306787553299),(318,4353913519544891490351),(319,1053963273782313099),(320,120410953375858),(321,120406389178480),(322,134155586650226),(323,14832836817),(324,4243215057748501389391),(325,1540347084393341046),(326,13909362977973501091862),(327,15436013623),(328,837769598330101906),(329,134154512908402),(330,1794235),(331,129208120270962),(332,13872915378628744577080),(333,309521584144435491191459741730),(335,981897974974726225),(336,36876591425296876513656864),(337,14698602610),(338,14429593735),(339,8080601731029435203695),(340,11585406525693340565546),(341,1044962120431689863),(344,284383374490721734512147093666531290812199726234411042),(346,36876591425296876782092320),(347,15705333875),(348,302092129597557493177157632022),(349,846777897163538576),(350,120406389162094),(351,71032915262005098922950770),(352,4501550553319300980824),(353,4464580488031405129753),(354,511805451490984386646572047264783700131874),(355,15436726383),(356,118209245290641),(357,13355924648408021327914),(358,7600743172038122463310),(359,118761685409906),(360,13892788359),(361,1040455768535548038),(362,1040445877024604298),(363,13651540942794041221170),(369,8670960626972531286130),(370,36876406930837839584550929),(371,2535603294400404419689998061371471),(372,14942425704640249831496),(373,168800327174175044371917928079354711703584),(377,14698602649),(379,129207784128651),(380,14430101639),(381,4501550551669362327608),(383,37783433399999682128470108),(385,309521886523464344141573062735),(386,128655075237994),(387,247613398103517339262421909510),(388,15705161839),(389,8633760840166997958711),(390,118761685377159),(391,14362312793),(393,36876702141797263689318456),(394,810746351097077906),(397,36876591438807675395760160),(399,571996609764109550677863374870),(400,8486322008206566809616),(405,127008090284239),(406,15704367200),(407,36876702105761319039459408),(408,11142315338119512449038),(410,747786512751654516088379850766),(413,4612231017211601191004),(414,4501469473131100495894),(415,3724374189013376848887140576349214346817323031),(416,36876591425302374742835242),(418,69823841881953629843873906),(419,4353918048985189834794),(421,116562259992721),(422,126458467835994),(423,8523418199580178825330),(425,3948067152569081397327),(430,8523382168581922013298),(431,120410684416114),(434,1585320401323032608),(436,36390740177784071334019018552219271190),(437,8670987639222433071242),(439,1585320401323098192),(442,109416420679159036405989418),(443,7600608063501491699744),(445,4665464295147802926344795576827936),(450,7969768143101006848135),(451,569508638730246704751777890336),(453,15436898419),(457,124259042738290),(458,84121901645920),(460,4501469454986473979918),(461,37783396470472290853380176),(462,15705358447),(464,15638077608),(465,1927609367911080043),(466,747948377671835554510042996986069211418565403564820447266),(467,1794183),(468,37783285803524145438908464),(470,2535603292586240827927320664334368),(473,36876702119275416791998520),(474,927821796849270895),(475,2454463750954215387352899422445590),(476,2211005499581924213504224828604426),(477,12618104419557713788950),(478,15705260155),(479,8043708241229325664280),(480,4243246582945892982806),(481,14630740083),(482,12765696388194831515674),(483,12987052816778924843040),(484,70730204155713529324429354),(486,510087517951353098727703658528),(491,12322920481182758551566),(492,36876591411765184360210458),(494,37783285790007848596013088),(496,91277958146518317667762190),(497,12987052816778589241376),(498,12322920481182758518798),(499,65890700415578586579656729),(500,8523413693231168536719),(501,12618036865563303231567),(502,36574286124867380379582496),(503,12322920481182758551622),(504,108203325485551235583762470),(505,14630715485),(508,103367400792108542871592982),(509,36876480731300742438445082),(511,20771641890461112487985837082113695799),(512,927825091356991543),(513,12987016787981636993041),(514,65893172468440595878764568),(515,299615645461932311582196629529),(516,11745411217),(517,7637740268269564182666),(519,1058442129968349322),(521,1058437731787620490),(522,71032915243979706371031154),(526,13577366650333038239821),(527,108202698242195238399959087),(533,111225640025575111036100625),(534,34714767716475112885402438281566097306805923577890),(536,579421832554398342737652990090),(537,846820507706571121248212541495),(539,12987016787981905813536),(548,1035911484024758359),(549,120960977100914),(556,1058472368484507787),(557,66528306159728),(560,8338874179505261527154),(563,12550750362),(576,113643565487816607464349721),(577,12349448337),(578,4243246565901516333082),(582,134150553231474),(585,986390583378493498),(586,36876480744811541320515610),(588,103371275130816215349125190),(592,1058472919582457970),(611,13893157003),(612,12483256435),(615,13651644583309428523058),(616,102262836715616),(619,299617157098853710880324583456),(620,14698029195),(630,579422134970316159343226077299),(634,1058472920119394418),(635,1035941171509780551),(637,108202661326189092844003375),(638,12618009843415447429145),(639,12765628834750780792858),(641,111829918476942290041921591),(643,15704481907),(654,194620672491619),(655,194621209395299),(658,15705358563),(659,8080637785666051260531),(662,13651572516919498924133),(669,1058472916428152946),(672,13892968595),(673,1909594969401573435),(674,963872585039945786),(675,119852807954519),(680,1017931727379685490),(682,4501469454986541129742),(687,13825335403),(690,124259511984242),(695,111225787599531549473382477),(696,14429659163),(699,986406525491798130),(707,106393626514793042782461984),(708,12987435652984156684320),(716,106393515834328600525152288),(727,13208413754460270542886),(734,12618523270815800811542),(745,103365435662481),(749,13825335343),(757,119859250684024),(763,8523382168583599734931),(770,103367400765086945107173401),(776,1040450275608043655),(778,14631256187),(779,113804889907215),(780,747748125482682656079890096145),(787,837753103238774817),(792,15704998011),(795,13651153631026661179442),(800,1693419988264460376),(802,11745312913),(811,69823804979453883109982342),(814,1040455773166624934),(818,13208413754460270772294),(821,14352026281799475060742),(825,127243796441494256620191782),(828,3547451),(829,11585104777371481120794),(830,14315123789751604543522),(831,936862533691826311),(834,3547417),(837,14647165183078376472610),(841,3187043),(845,12483256432),(850,3219811),(854,12987070831177367224352),(855,1053959972763656298),(856,3547439),(857,12987016787981637378080),(860,3383607),(863,1040450824827379878),(865,3547447),(867,11142297321521979711530),(876,111829881506892948957519927),(877,1040449725315375251),(879,33853022344527157685223464),(886,1053927534754840682),(887,1035908187906162790),(889,111833681743350910123655184),(891,102264782938136),(895,3481935),(896,3514703),(897,851282596369686674),(898,80273610948720),(899,1860051525008474171),(900,80273610948728),(901,14765744330),(904,3449175),(906,3514711),(910,3416411),(912,14429839495),(913,3514715),(914,1053922586415644778),(916,12323411386187062575183),(926,1228939),(932,12323479003411378044942),(933,1053962166686457949),(935,1053968764360220768),(949,13893066891),(950,1035907085977919535),(953,3449203),(954,13825605713),(957,34156139369260888915304480),(958,126456320450662),(960,13892722715),(961,837771247731761298),(963,126456320352314),(972,15704932475),(978,12618009843414642122777),(979,8634062595088545005674),(1016,129204361674891),(1017,14429937811),(1018,103364026327180),(1020,837749804301860922),(1021,7896026202252887867535),(1023,927821796849270862),(1024,12483256427),(1027,981864992377716826),(1029,80273610948704),(1031,124806650757288),(1032,11745255569),(1045,127007485976711),(1046,127008761372807),(1048,927820693310414895),(1049,11437499272096421175318),(1051,114852565098911132379734061),(1052,12987543773460409483296),(1055,12483256416),(1056,106393515591103980252037152),(1062,1053962167894270027),(1064,7464496230087827692049708358574128),(1076,16443449524),(1110,14362214489),(1112,981897974974750798),(1113,114363102060679),(1162,837722862441324602),(1164,102264246067216),(1166,91277847448039477437923375),(1169,128655343607866),(1170,15436464239),(1172,128657491705979),(1173,12322888959833724805134),(1174,126451421356128),(1175,126454038577241),(1176,10201464921),(1177,302093036956077033001578782746),(1185,1058459725174530187),(1190,1058466322848080019),(1193,1035907085978312785),(1195,981886983549706264),(1199,127008760848519),(1201,127008761045127),(1204,118207634555000),(1205,13577348635934797389872),(1217,1204366),(1219,8523413693231168536710),(1220,292183168969494213759305252886),(1236,837753100084912186),(1243,14429667481),(1244,14429659278),(1245,114363102445713),(1247,13892968602),(1251,1253523),(1253,3514721),(1256,3449143),(1259,12987052816778052313120),(1263,80273610948732),(1272,8043465042452072341537),(1273,1040450275608019079),(1275,127008760782983),(1276,8671005660219421343883),(1279,3383639),(1283,819735405792378934),(1290,3416445),(1297,11745312907),(1299,12550611091),(1303,78624410157102),(1305,96217603424395),(1310,684625766025912344),(1316,11142315338119512449051),(1319,111229661888683680580976687),(1320,14698274955),(1321,8486484121853924925523),(1332,15704899695),(1334,128654538301536),(1336,14295900304),(1341,101717040799896),(1342,1794190),(1343,70730204160225930346872970),(1345,3383667),(1353,1761427),(1357,14698602643),(1361,13872496542762679066649),(1366,96218408689806),(1373,95667176079409),(1383,14429569159),(1384,128657558978707),(1386,886400735498758529246915125295),(1387,13892763783),(1388,129207784136843),(1389,1058466322848465038),(1393,963870386017198219),(1402,990912328639266955),(1405,3416427),(1406,1035927976296177703),(1407,11208343687),(1408,14765744211),(1414,927808051544481870),(1416,14020088508102268911676),(1418,120960977133715),(1422,3449191),(1423,1040449725315760270),(1425,11812593803),(1434,1794198),(1435,113813011087535),(1440,1163403),(1447,123617129618052973334986786),(1449,13892763787),(1469,13356005721448725102666),(1470,12322934001327489499150),(1472,1053959970750283865),(1476,114363102093451),(1478,13892763793),(1479,7896044216647773003834),(1485,13577312604388730871887),(1494,116009685147786),(1499,770207355635908746),(1512,129207382007947),(1523,118761685926041),(1526,114852565094406983399596124),(1541,1532054),(1545,297137346941367964621597106216),(1549,124807925784691),(1560,12987070831177098764368),(1569,11585118260682304167978),(1571,111225787599529900205940815),(1573,792728651904958600),(1576,13892796561),(1581,14698537105),(1589,13355929156955920621615),(1592,981868841540862042),(1593,8523413684433464967302),(1597,98416425255046),(1601,579425458483194356600140841094),(1602,8633913992245169840270),(1606,1695883),(1607,788210208669253766),(1608,916112505662633731796509712434),(1609,129207784546474),(1611,8634058125027579388042),(1619,11745280135),(1620,11745304711),(1622,14698094739),(1626,99517547561103),(1640,981868288160776281),(1652,187),(1658,96768768532615),(1670,12617908281),(1678,117657945710681),(1679,10201276503),(1680,10268844167),(1681,14362542169),(1684,972895727415115923),(1689,972878686729740424),(1692,1433739),(1694,1035941172315086919),(1700,129207784317098),(1708,986403777450991755),(1710,1053941280395296874),(1715,128658296397871),(1729,1261703),(1731,128656685785135),(1732,109412398870107956040917039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404417 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e402b89c70309 0x52c01d4097936e 0xfc2528be7023e 0x26e402b802b012e) (w 0xa407a80bb136e 0x3c0108017047a 0xac4e381888057 0x26dc4dc80570052)) (q (w 0x119a007c021001e 0x4bc082801d02f2 0x5ea010cc0b0fe6 0xb7c088802b8312) (w 0xee3fc8a070e12 0xeac274870b0409 0x2343ff8b7d086e 0xa94050800f00e6))) (q (q (w 0xea01fc01d1526 0x26e40b3814701c6 0x90437f89cb007e 0x281c03f87050a86) (w 0x1fe44ef862f036a 0xee1528a93003a 0xed4020826d0cad 0x740be81b50076)) (q (w 0x14401dc2a51526 0x19cc11d40218042 0x8643284041874a 0x171c2e481830a16) (w 0x17cc2b7829b04aa 0xcbc32185c680ff 0xb6c30f807f0852 0x28543b0877f05ba)))) (q (q (q (w 0x12b411f821f0626 0x25e674863080ff 0x10c2054c3a70f4d 0xe001808906fa) (w 0x36407b80cb04e5 0x9e01380e08113 0x23fc272874b0461 0x52c1a581cd1142)) (q (w 0x46c252828701be 0x2d404480270242 0x5c3578097015a 0xbc4135803d001e) (w 0x22619483271aba 0x231c3a583ff0781 0x11cc056c4e30526 0x9c059839f032a))) (q (q (w 0x216c00780110e06 0xc9443a8319002e 0xc9c6ae826b120a 0x2ce07184a50652) (w 0x2cc06680cf0159 0x1294071890310d2 0x53403681230236 0xf40448151029e)) (q (w 0x21d44828d5d05e2 0xc6419283270652 0x5c42d800f0022 0x23d435f88a0807b) (w 0x13a416081950462 0xacc0ab85ed08fa 0x1406680cb0382 0x3c00b86af012e))))) (q (q (q (q (w 0x37408d88ff04ce 0x2ac4818d33094a 0x1ac6ae82ef0672 0x226036803d0ba6) (w 0x46c04480f10e49 0xbbc06e83390156 0x174c033806b1aba 0x9c08a406b807a)) (q (w 0xe143764027971a 0x8c445040898906 0x2242528287004e 0x23fc0a9815d09d2) (w 0x25c2418d5d01ba 0x174c00780170d5e 0x2d2013c06b007a 0x312a044c2870232))) (q (q (w 0x4b43928039023a 0x1ac0a9815d0112 0x9c1778d5d04d2 0x1c9201cc03d0ba6) (w 0xf9402b83570556 0x23d4274870102b2 0xc241d982310482 0xd2c45088ff0742)) (q (w 0x312c05a80730832 0x9a401c80df022e 0xbbc4818d5d095a 0x25c008802705b2) (w 0x174c00780170d5e 0x1fd2013c06b007a 0xf4035802701b2 0x5540628162804f)))) (q (q (q (w 0x25c47f823109d2 0x3c5c080170d5e 0x9c0958c511142 0x2bc011810a8073) (w 0x1064450808d171a 0x1d2c47f836f0462 0x272c5c080390152 0x9c3f2808f0482)) (q (w 0x3c00b86af012e 0x106420888a08047 0x1d2c47f836f0462 0x1e941ab89cb1702) (w 0x25c04782410e2a 0x4400b885b0d5e 0x1b405483d5001e 0x8c0338725010a))) (q (q (w 0x1d2a01cc0270fca 0x23fc11884e909c2 0x4ac62888a107a6 0x8c033806d0072) (w 0x90438a84fd0876 0x9c3f28b81011e 0x1abc42d80970022 0x2bd2011c00f002e)) (q (w 0x1c94071805b0b7a 0x1d2c53e83a7166a 0x23fc217836f09d2 0x9044e587150022) (w 0x5c35780970182 0x5ac3f289c7001e 0x240a011c0230f82 0x440118027895a)))))) (q (q (q (q (q (w 0x271c0934023801e 0x3cc18440399a42 0xbd401186310542 0xe43e088ff085e) (w 0xa8421788fe807b 0x19e01c87c10046 0x18c4033803d14d1 0x1504124403d85ea)) (q (w 0x9e01388b480d7 0x1b604e800d02cd 0xb444df809d1905 0x2166b381db0492) (w 0x15e02b80d30e49 0x3d45f389b713e6 0x21425280271372 0x9e17a8017007a))) (q (q (w 0x2f9c4db830d00ad 0x240c25688b51372 0x9c033803d894a 0x21d2013c2f50c62) (w 0x15e07880271816 0x1c9c10f80810779 0x92445a82571b0e 0x26dc21180e300b6)) (q (w 0x22840b181651446 0x289c392876b0282 0x9c43a803d00ae 0xc1401c87c10046) (w 0x12fc4814027802e 0xf601387e50073 0x17dc09c82150919 0x20ac04a87250db6)))) (q (q (q (w 0xc6c17d88a111ea 0x294401e802311fe 0x1f9448182df060a 0x15e00b885b004e) (w 0x17b436181f50525 0x19e12c83ed0e66 0x19c040c4e90895 0x2284415872506be)) (q (w 0x8c00588ff0636 0xb7c1828a51007a 0x15c45a80e51206 0x5c42d80270fca) (w 0x23d41d988fe8017 0xb7c02b88b50016 0x216c01387e51206 0x18fc240400b802e))) (q (q (w 0x1ae44e5877f078e 0x39448281290d82 0x1f9416f8023116a 0x9bc00b885b004e) (w 0xa042a840578f32 0x14942b2872500ae 0xc144818a51007a 0x19e0058507002e)) (q (w 0x1c9402b8cf50135 0x19c0c981f3062a 0xc1400587990a0e 0x5c01e8a511206) (w 0xf618d88fe8017 0x15e00583bd0046 0x2cdc571805f1465 0x1e9402fc357192e))))) (q (q (q (q (w 0x4dc29f866a80cf 0x18941c8801303a6 0x1dfc08981d1078e 0x27fc34286c30e4e) (w 0x3940d589890e2e 0x238c481805f05be 0x2c46382330046 0x216c01387e5116a)) (q (w 0x4e02b88a1002e 0x4c120871500cd 0x216c45a80571142 0xef401387e5002e) (w 0x71448240138016 0x15e00588c70046 0x11ec23f805514fd 0xcac1bc8b1f045a))) (q (q (w 0x4c005809d073a 0x8c01e88a100ae 0x1f9401c800b077a 0x2e00b8305004e) (w 0x8c4828a690389 0x12fc00b83050016 0x4e01387e51206 0x42a01cca69043d)) (q (w 0x13a42f781390896 0x1c9c3bf82591546 0x241414a86310072 0x231c09883a702c6) (w 0xc1400580230026 0x240c25f801710b6 0xd02005c0270fca 0x29b2009c04b009a)))) (q (q (q (w 0xeb443e402780ea 0x44435886704ea 0xc6c47b40398786 0x10a4150403d913e) (w 0x5c40b7810e8097 0x15613a83cc809b 0x23242a384030f71 0x17e2ae807e80af)) (q (w 0xd4a033c3490701 0x242447d89030842 0x2c2042c8a7119a 0x23ec21083eb06c2) (w 0xb1c45388cd1212 0x10dc1e388a68113 0x147c000873a812b 0x25e12682488003))) (q (q (w 0x197204dc64111dd 0x9d435640a982ee 0x1cc1f040ab90da 0x12941958274815b) (w 0x2c6117832a815f 0x2ce20d84f306c9 0x242205ac55b09ad 0x2e6a05dc3c7012a)) (q (w 0xa12062c52f0a62 0x164c2f685790a32 0x31e31c81e9106e 0x2442066c3010279) (w 0x34648189091b12 0x3560f4821b0af1 0x13a417e82d709c5 0x4942f7833b0c9a))))))) (q (q (q (q (q (q (w 0x129427482e281b3 0x23da06ec6b3086e 0x37e256819f0d66 0x3861a183df048d) (w 0x3be43d862f1221 0x21f4424860707b9 0x245443340f390d6 0x205c041882681ef)) (q (w 0xa7a041c17102ea 0x922087c2570d5a 0x1594405411180ea 0x4562b281be8227) (w 0x240a054c17d0151 0x169446c41178616 0xb3445341199132 0x258c2b283b48237))) (q (q (w 0x176c012824901f6 0x17bc46640fb8612 0xc7a08ec5d9119e 0xa34551411f86ae) (w 0x1f6c46785ef05be 0x8c07c4121919a 0xaa419c40238662 0x1fb2091c253046a)) (q (w 0xb7c08b87e716f6 0x8fc57d8d2303f6 0x49e16c8260822f 0x4ea005c00b11ad) (w 0x24740d182531a1a 0x109c07082b48253 0x60ba800081c3 0xe62025c4bb0095)))) (q (q (q (w 0x4ea066c1a3019a 0x7940cc8087024e 0x8ec4e8824d049e 0x3c02f8010810f) (w 0x17bc16f83b680bf 0x17c43e4127897e 0x87c3b080e0825f 0x100408d803481c3)) (q (w 0xd6451889f114e 0x21dc3e981d910f5 0xb64091411b90e6 0x48e11c8679041a) (w 0x6fa09bc4e90569 0x2344a68adb005e 0xe1a09cc24b171a 0x21f427780ab1372))) (q (q (w 0x6a2055c86d10d6 0x20cc18c81e505b2 0x5061c58485092a 0x5fa043c267010d) (w 0x8407880111082 0x26ec2638419037e 0x32340df41478196 0x9240a3802f0297)) (q (w 0x272c00b80ab010e 0x23409c87810482 0x31445c680cb01c6 0x2bc0e2887c828f) (w 0x42057c86d10d6 0x177407682f9088a 0x203c0d785190312 0x68413582691a92))))) (q (q (q (q (w 0xb6414e81cb0672 0x92418c813d03ca 0x121413d84951066 0x51c20a80af010e) (w 0x3144071800d0196 0x5c09c8b8d011a 0x8ec3b982390d86 0x2bc05540ed8f02)) (q (w 0x5f2055c2411396 0x11842928003191a 0x2ac043824907f6 0x234071800d1306) (w 0x3b40058c5b171a 0x58a055c0170f02 0x3212057c13f129a 0x26fc04e85410816))) (q (q (w 0x2e3c201887681db 0x124c1688ad7020a 0xda400841398f66 0x1fe46568a9b171e) (w 0x58c0b280e30132 0x92c12089cb0272 0x38c13a8368828f 0x9044e5813902c6)) (q (w 0x4e600b80c90022 0xe642248cad0ddd 0x38c039809906d2 0x536125816302ca) (w 0x3b200cc01915a9 0x67447e414f991a 0x4ce0d183210266 0x1f6c16889c7100d)))) (q (q (q (w 0x233c2f78aa3191a 0x54610f877f119a 0x25ac36382170081 0x1ac446c8abb125a) (w 0x92410f87610472 0x237446a880911a2 0x12b40ce87c68083 0x54e0db830f115a)) (q (w 0x5561688c8d0729 0x26fc018805d01d9 0x128c07f80a88063 0x195c1a28473098e) (w 0x5c195837905f2 0x272c0a9805680bb 0x67443b40578482 0x54e43587b310fa))) (q (q (w 0x6fc56b80990289 0x25a204cc24b015e 0x38c081820f024e 0x4940a681630022) (w 0x92c0a383fb03da 0x4c40a640af8016 0x32409c801103da 0x2c00b8525015e)) (q (w 0x92c04c80ed0492 0x48c19840af8156 0x5940718073027a 0x9ec1fd812502c6) (w 0x8e436186b1028e 0x40e12580ed0492 0xd7454d81050151 0x32b438440a98496)))))) (q (q (q (q (q (w 0x348c25682d1020b 0x112c16a41278496 0xa840d8841909d2 0x40c0548011024e) (w 0x5c04c800b015e 0x15ea054c24b0156 0x7b419885cb0c2e 0x2c07682491576)) (q (w 0x237c46c8099020e 0x1ac412580a910da 0x2bec10f87610472 0x9b2054c0ab047e) (w 0x6fa057c541038e 0x58c24f8b5301a6 0x4cc252813d01c6 0x2bc1248a4f036e))) (q (q (w 0x8e4361801705f2 0x9044e5821f0ec2 0x15e02b801081a7 0x54c13d838b01a5) (w 0x6da069c2411396 0x34c0a8832b094a 0x150422c826c81a7 0x1294167814a8207)) (q (w 0xdc0034107836e 0x32344db8c711372 0x1ee4464840319a2 0x272c17c80d3020e) (w 0x4cc05640078482 0x2c40928a4f02ca 0x2f201bc2b707f6 0x129416781c9001a)))) (q (q (q (w 0x149452781b70266 0x53c124803700ba 0x15c17c80070016 0x9044e5801702a6) (w 0x87c3b082390d62 0x42003c0a90156 0x21b42f785030292 0x35c46a403791ba)) (q (w 0x66417d831306ae 0x1f740e882df0356 0x5240aa80111a3a 0x1b0c00388dd11b2) (w 0x1e12082390e2a 0x15e30a80990c61 0x26402ec0ed14d1 0x15c0b080070496))) (q (q (w 0x4445680b88153 0xfdc646870505f2 0x236448584ef1036 0x131c38240ab9192) (w 0xe4a056c37905f2 0x29c40f28583044e 0x2cdc55682510756 0x19fc017802d0022)) (q (w 0x40c092816705f2 0x1e1c4df806d013a 0x2c600b8925069a 0x2bc3f88c1b1285) (w 0x15044158415191e 0xaea057c06d013a 0x1e0c1488703171a 0xa5c20a80c3001a))))) (q (q (q (q (w 0x169c09a80ab015a 0x2c429e80af0492 0x58400380170ada 0x2622054c0a900ae) (w 0x106400888ad01c6 0x2e24056816706ae 0x245118091098e 0x174534839d0b42)) (q (w 0x1c05480270016 0x19ea003c05702c2 0x8f202bc0d51492 0x1dd2003c017000e) (w 0xb1c1bd82b50592 0x25a465387088123 0x2a6c39081be8153 0x2b61d381be8157))) (q (q (w 0x1dd409b40b99536 0x2e405ec4d917a2 0x348c18d40c38992 0x1dfc65682bd006a) (w 0x2b4069c2c7043e 0x132405e80c30022 0x30e00382c70c0e 0x1f741628be70021)) (q (w 0xb6c16e82df0562 0x188421d8469094a 0x24b42f786370582 0x236446a827b11ba) (w 0x2344436880911be 0x1dfc3c787730186 0x132410f823b0ec2 0x30e3038007058e)))) (q (q (q (w 0xbda06ac14305ed 0x26a41e640d795b2 0x277c1ee8806820f 0x22c41028a930846) (w 0x5c3908091024f 0x11c0df4133858e 0xa44db89b901ea 0x884111833914f6)) (q (w 0xdac1e88c930412 0xe2c30380170266 0xa600380c30786 0xa2023c0f701e5) (w 0xf2014c38b01ae 0xcc256829f0512 0x272c05d88b107e6 0x441e182c70482))) (q (q (w 0x1c06186070052 0x1164390880a8053 0x1bc12440f3802e 0x5c0108a9301e6) (w 0x181c1e182390d62 0xe34495406f9132 0x59c02280730322 0x38c07480e501ce)) (q (w 0xfe41b0828908de 0x1bc00884410a06 0x22fc46c88d51132 0xa4468886d1012) (w 0x1c0438a87230ee6 0x1c16382410476 0xa606183c30c0e 0x348c6568ca90e11)))))))) (q (q (q (q (q (q (q (w 0x10243ba82a10066 0x58c6538492808b 0x1cf465382a680df 0x30e2ed824902c6) (w 0x4d659a8b150159 0x2e400880bb09d2 0x132405e82411396 0x92205cc0070c0e)) (q (w 0x592031c5db00c6 0x32b409f807d147a 0x348c13b8376826f 0x32b409f807d026e) (w 0x4de2ed82490c0e 0x155c3ba80b506ed 0x32a401784091a46 0x294409b83b5037a))) (q (q (w 0x30c12480630022 0x132405c85db021a 0x18e0148607000e 0x2d654d882d037d) (w 0x8743ee8cad0159 0x146406a80b50022 0x1dcc46f85ef0bb2 0x237408c827b0476)) (q (w 0x1c031886d09a2 0x412031c0290c0e 0x18da056cd23095a 0x2d638489df1602) (w 0x240a183cf0a4d 0x2e61d3880a8013 0x9ec10e87dd195a 0x129469489b68187)))) (q (q (q (w 0x6fc0d8858901fe 0x3fe12089cb024e 0x1662082c22b159d 0x3fa010c0f50042) (w 0x9044e580210e7a 0x1c30383c3020a 0x34e41da413780c6 0x4dc2ed82491526)) (q (w 0x4160038063020a 0x12b4087831b1215 0x43e05d88b107e6 0x1c1c0eb810d0a05) (w 0xe408787271506 0xf0c30381050022 0x42201cc00700c6 0x4428e873b169e))) (q (q (w 0x6c2ec831d0876 0x14f42f780650c6e 0x1dcc11c86c304f6 0x237400dc6070476) (w 0x202445f811911be 0x1c01c88d110da 0x18c1e180290ada 0x181c36c811c8053)) (q (w 0x201a01cc27b0786 0x1bc12440639526 0x41c1f880f50346 0x5c439887710f6) (w 0x41c0c7822880cb 0x1be435886701ee 0x227c4538b0d1921 0x1bbc2ae8c46820b))))) (q (q (q (q (w 0x2a639080a913be 0x5946c1803f013d 0x2a412483fb024a 0x1d8412089cb0e02) (w 0x1dcc13d8105043e 0xfea01fc6070476 0x924039892f019a 0x29440b289b701c6)) (q (w 0xc6c01f81430e7a 0x19413d84cf020a 0x2c7411c86c31536 0x181c184823b0ee6) (w 0x20e2032c00b0a0e 0x133c08284210e52 0x194008805504f6 0x9044e58701002e))) (q (q (w 0x181c184823b0ee6 0xfa032c00b0a0e 0x1cf421b8127000a 0x9ec01084cf020a) (w 0x19408780470022 0x9044e5800b002e 0x1c184823b0ee6 0xfe01485070c0e)) (q (w 0x7b46c4801918d5 0x23543a7824915fa 0x21b440488d900ea 0x2c74005801711a2) (w 0x141c11f8afb0476 0x1c184803f0c0e 0x184424940198052 0x15403784a5136e)))) (q (q (q (w 0xfe00b83cd020e 0x2a8c45882f30fad 0x229c4548b0d17da 0xa2c6ac40479146) (w 0x29440a18c7302ca 0x5c54d82d30e7a 0x13fc0314055905a 0x58c39e8125024e)) (q (w 0x20b402380550042 0x272c3918715056e 0x6410f878f0efe 0x141c30383090482) (w 0x8600380290016 0x1dd41d384d90169 0x2ec27483090422 0x6641f4404795a2))) (q (q (w 0x31419f813d14fa 0x1c04041831b0842 0x1d8411c86c30482 0x20dc36f4055843e) (w 0x116c4eb80b309e2 0x242448582dd05b6 0x43c02380550532 0x9ec01080110176)) (q (w 0x1c0415b800b007e 0x1e3c3bf82411396 0xc2411d8773043e 0xa42838607000e) (w 0x36446f40198032 0x7b41fd8077065a 0x21b403a824911ba 0x8ec3c787730032)))))) (q (q (q (q (q (w 0x181c0038309043e 0x6601485070016 0x34c02284131669 0xa3c00380ab0022) (w 0x42010c01708b2 0x1164010810f0266 0xa3c12089cb002e 0x3841314021800e)) (q (w 0xa602582eb096a 0x15bc17481f704a9 0x147c39c86930052 0x8412481a30a92) (w 0x228c453804b0aba 0x64003889f1136 0x2c7410f87610ada 0x1dd2010c28f0476))) (q (q (w 0x1c5401980df03f2 0x6fa014c2411396 0x1c8404880ff0102 0x5c22c80290022) (w 0x15dc5674029800e 0x2f406e82830e0a 0xc1a01fc2411396 0x39c074846b00f6)) (q (w 0x26c1f580f70836 0x2ec06f8207007a 0x1dfc38a84ad0066 0x275c11d8b1d043e) (w 0xf614782411396 0x11621b842b0409 0x11e1ee803b0ee9 0x23f2025c8c91216)))) (q (q (q (w 0x108402288c507ba 0xf4008803f0096 0x6400380290492 0x87c3b082411396) (w 0x1c22014c021051e 0xfcc05e844b074e 0xa4484843709d2 0x272c00c80070042)) (q (w 0x922010c28f0482 0x2a4c3dd80f305ca 0xa646a88d900a2 0x90c05b80150679) (w 0x1ce439d81bf0eea 0x147c22c8ca90812 0x199412487dd0332 0xd8420f81ab0b5e))) (q (q (w 0x237c20e80290022 0x235444c88dd125a 0x84468880911b2 0x1c0438a8761163a) (w 0x5c120821f0476 0xa3c00c856d000e 0x861408180802b 0x1c9c31e882700d1)) (q (w 0x12b41f1877b09ae 0x101c37b80210022 0x1df426684210aba 0x7f430a80ef0d36) (w 0x541478019000e 0x5f200ac015107e 0x860648a9b074e 0x59a014c0510021))))) (q (q (q (q (w 0x13d201ec95f13ee 0xafc0b18c7b175a 0xf416980610a76 0x1c00a829701ae) (w 0x100409d40158032 0x1ccc07180eb0d86 0x169404a81630332 0x6ec29d8011130e)) (q (w 0xf40f081bf00c2 0x46401280fb01ae 0x5432d8007058e 0x136438240158032) (w 0x963ba84211a42 0x2aec3dd807901f1 0x136405c403f8492 0x13643ba404595a2))) (q (q (w 0xe9c00887ff0066 0x18c418488a70546 0x161a025c00715a2 0xd3c13f84d901ea) (w 0x32414080210a4a 0x8631882411396 0x4c40e78c130931 0xc3c62383a90166)) (q (w 0xa8401988ad094e 0x1d8412089cb0e2a 0x1c12019c4e9043e 0x1dd421084d9074e) (w 0x8400880bb0066 0x9044e58ad10096 0xc24005801702c2 0x6400a8631000e)))) (q (q (q (w 0x28bc41883308033 0xe9c03987ff09b2 0x8e4358886714fa 0x225a010c6310612) (w 0xce18488a9008e 0x26e4096830d024d 0x129401d8599136e 0x9044e5831b086e)) (q (w 0x24c42b881b28077 0x242c46481c50762 0x43c00880330076 0x58412087231396) (w 0x6431883090016 0xa200cc015000e 0x7b43dd80450792 0x226446f8249035a))) (q (q (w 0x5c00c886d00ea 0x8f400a800b000e 0x18144674007802e 0x157416140158fda) (w 0xa62d784328033 0x107a019c5450235 0x21cc43d88670aba 0x2944207403b90ee)) (q (w 0xec022ccad0492 0x8ec58e80110066 0x57a019c2c7051e 0xd9c418800103d6) (w 0x15742d7841f0416 0x68c13c823b163a 0xee16382390d86 0x405280e9003d))))))) (q (q (q (q (q (q (w 0x1ec27d892b0aaa 0x228c27b82650f86 0x636181a304f2 0xec45382250f8d) (w 0x90438082390002 0x6163823b163a 0x7e05f855d0fcd 0x23ec529825f11f9)) (q (w 0x99c124403b90e6 0x233c2128048808f 0x242c3e488a91a7a 0x12e0be82d28093) (w 0x2492028c2510491 0x22c12440558466 0x18e04e824880c3 0xdaa032caad0491))) (q (q (w 0x323c12440698466 0x1d61198c7280df 0x92203ccca90491 0x2c8c124407b996a) (w 0x20e32282488103 0x922045c9bf0491 0x34e412440919022 0x27622c8248812b)) (q (w 0xfa036c06d0491 0x8cc020403f8466 0x27e20482488083 0x922052c0ed0491) (w 0xc412440a98206 0x2ae05782488063 0x922057ca510491 0x3c0084087810e)))) (q (q (q (w 0x29c05180fc8023 0x185405884948147 0x189c0f2858308c2 0x27c0288adb082e) (w 0x494168802d005e 0x1ac03680a902ce 0x1c00b80630116 0x271c64687f8805b)) (q (w 0x271c0a5405185a2 0x1ae04989f880c7 0x21da031c2d100c5 0x1fdc436887b025e) (w 0x14a036c0110c1a 0x1bcc0df855504b6 0x59c5c68ad700e6 0x1b413d813d01c6))) (q (q (w 0x8e4361800f0a5a 0x183430a823b0ee6 0x22e0d180070022 0xfca036c86f00d9) (w 0x1064105836f003e 0x22cc28c8d2302fe 0x340df846105a2 0x5c0468b8d1306)) (q (w 0x8e4361821f0e4e 0x68c008860d0c2a 0x3c03580990116 0x24e0168055000e) (w 0x1f1c3e187ab00bd 0x26c1b780a30f92 0x1040318d2313e2 0x15b40d1808b0126))))) (q (q (q (q (w 0x1dfc393800f00d6 0x185411c86b1043e 0x183401680550132 0x42a020c0070022) (w 0x2e34031802f1306 0x10644a989bb011a 0x23ec46288fd0736 0x15404c804111aa)) (q (w 0x440078017005a 0x3c468f402d800e 0x38c065806f067a 0x24ac039816502ce) (w 0x7c20f402f8022 0x2c743808089006a 0x1c9c3bf86c30e22 0x87c11c823b0482))) (q (q (w 0x255a00fc2c70c1a 0x7c2f581010032 0x7e0d18d2302fe 0x27c0308aff037d) (w 0x18bc18140418122 0x1c143fc8709015a 0x34844ef880b0ffe 0x1364008800f195a)) (q (w 0x1a6c00c86f680ab 0xbc01a401981de 0x87c120877f0e02 0xd616380110c1a) (w 0x20fc37b816b1231 0x1dd404e8045006a 0x7f41128918806b 0x33c37740458d36)))) (q (q (q (w 0x4c41d3816309c6 0x12b411884e917a2 0x1df447d88f7113e 0x17c454406391aa) (w 0x226c45188a70ffa 0x1ae44c80110c1a 0x23f444f84210735 0x235447d88f7118a)) (q (w 0x1e9401487ea80df 0x1ac3888b1d06c2 0xb1c008860d0476 0x1040bf81a30032) (w 0x4400b84d900aa 0x1a200cc02d000e 0xe2c00483ef0756 0x1ac000870106c2))) (q (q (w 0x183400782410066 0x1dd4163856d0022 0x6401a8045006a 0xb40038011002e) (w 0x1c008860d00c6 0x2740204019805a 0x271c0df4029802e 0x13ec690851901ae)) (q (w 0x3c00b8029003e 0x44306823b163a 0xb1c00c861500d6 0xba00fc007005a) (w 0x38c0a08001013a 0x1cc0b28167024a 0x1ac00f87751256 0x1b0c2b6801700da)))))) (q (q (q (q (q (w 0x185412087010472 0x1c008860d0032 0x64037802d058e 0x1c008802d058e) (w 0xc412580a48003 0x59c07180868033 0x7e0418061024a 0xe9c276807b02f5)) (q (w 0x3c568813114fa 0x2bc00080170032 0x17c4644029800e 0x1dd41cd8805118a) (w 0x2edc0b3402d8092 0x1940488081012e 0x26c016804700c2 0x87c3bf8085095a))) (q (q (w 0x640ed80291252 0x4430680170222 0x66000800b000e 0x189a014c76d10a1) (w 0x1b4439402d80a2 0x24cc18c8128805f 0x5940b3812501c6 0x1b0c358839900e6)) (q (w 0xc60f685ad0472 0x260c53e803b08c1 0x5c0468b8d001a 0x2314274870a8067) (w 0xd62c8834705ce 0xd444f80330051 0x23dc2c8857b0756 0xc446a88fb11fa)))) (q (q (q (w 0x1dcc57d802f03da 0x87c11d823f0ec2 0x149400c85ad1002 0x4430680010016) (w 0x10143eb4001800e 0x31c137827c8033 0x108c1974029863a 0x15f400986490772)) (q (w 0x1a4c0b6819718d6 0x8dc345867d0d12 0x1b0c1ec827d043a 0x19e4621823f15f6) (w 0x7b4008860d0472 0x10b418e8b108027 0xc60538618805f 0x10b2019c4af07cd))) (q (q (w 0xc02540358052 0x31445c6808d0196 0x1c140d288068007 0x271c69087ff13be) (w 0x1fec0b2401d803a 0x12a01dc00f02c6 0x10664689c705a2 0xb2c42681730025)) (q (w 0x7bc2be853100ae 0x1ac40688c6b06ea 0x8fc57d82390cf2 0x4e0f680110c1a) (w 0x11669189f106dd 0x11e2748bd10269 0xa5c01e80d50229 0x11c11880498992))))) (q (q (q (q (w 0x14643b809910ce 0x1560038c5b0059 0x4c403981e309c9 0x219c17384e914fa) (w 0x18c41d1870100aa 0x4430680510016 0x1c00782750002 0x21f443b887b10da)) (q (w 0x1fc30d81fa80a3 0x1054005892305fe 0x494071800d0572 0x2346288b8d1306) (w 0x13bc1188867005a 0x21f4028861510d6 0x9d4436887b10ee 0x3c00b87f710de))) (q (q (w 0x400380110c1a 0x1f1c13d802e801b 0x96c09184e90f92 0xf840718245162a) (w 0x58c025804d0046 0x4c41d38073011a 0x2c006853d14fa 0x87c3c78761014a)) (q (w 0x8fc57d82390d62 0x264318824b00ba 0x1c008860d0002 0xeec06d8230805b) (w 0xbe485830f1152 0x13d445384010371 0x31ec656815b0462 0x11c1d381bf015a)))) (q (q (q (w 0x38c11d8711005e 0x11e306813102c6 0xf3c00480590941 0x11c0478a3c80a3) (w 0x1440df8cad00fa 0x440078a7d074e 0xf406a8112808f 0x240614051852e)) (q (w 0x11c46e811900a2 0x1240058011001e 0x3400080070016 0x38c0174009805a) (w 0x44007813102c6 0x5cc06286de805f 0x66c0918c430052 0x149c1b18359075e))) (q (q (w 0xf5c19a81ed0046 0x2bc02d8c3107ca 0x38c012804309b2 0x1cc0b1803b0096) (w 0x5c53e8131074e 0x1d84393800d001e 0x19e4358821f0f1e 0x1c0411f8afb0472)) (q (w 0x15b456880210482 0x157c11d8711005e 0x401680091002 0x8600380110c1a) (w 0x1364012c03d0095 0x2264635803f0a32 0x2bec010832d0222 0x157c4008ad1047e))))))))) (q (q (q (q (q (w 0x183401680090ada 0x3400080070022 0x39408f87a48013 0x10400a87ed052e) (w 0x40078911061e 0x44306823b0e22 0x560048615000e 0x38c14b84ef0241)) (q (w 0x106456b803d06de 0x752010c2d5037e 0x27c40388c7b009e 0x260c095808d02c6) (w 0x1046918021000a 0x34000800f191a 0x2430a821f0e4e 0x5400380110c1a))) (q (q (w 0x260a002c0070182 0x1a403a802b081a 0x6c14b803d01ae 0x22fc46f88d90b4e) (w 0x1440488d111ba 0x400b800b0156 0x160048615001a 0xc3f6816b0f91)) (q (w 0x15b40008c8d0082 0x560038009000a 0x1eac3e1842d0f8d 0xdbc02780310052) (w 0x294691800313e2 0x14f40078c8d0082 0x142b6800d0002 0x87c3c787610e4e)))) (q (q (q (w 0x8fc57d82390d62 0x4430680090c2a 0x1c0608015000e 0x2bec01b80348007) (w 0x8fc3b0878f0ee6 0x237c46c821f0476 0x23740138111117e 0x142b680031012)) (q (w 0x14f400380110c1a 0x2430a800d0002 0x147435286868007 0x44019803902da) (w 0x1d403383d0800b 0x1414b803d00d2 0x3c00b80a1003e 0x183411d87730a7a))) (q (q (w 0x92002c6150022 0xe41df8519138e 0x271c02240158066 0x5414b803d0056) (w 0x400780050eea 0x1c9c0058003001a 0x183411d8773043e 0x2430a80070022)) (q (w 0x146401c8296800b 0x8406b80048043 0x44306823b0ee6 0x18540068001000e) (w 0x1c060800b0012 0x271c0e887dc800b 0x35c4c381bf0332 0x8e414b86c3007a))))) (q (q (q (q (w 0x22fc08c88df0036 0x1440488d111ba 0x44306800f0016 0x18540068001000e) (w 0x45a002c0030012 0xf4078843b0a32 0x494071804b078a 0x5940b38983002a)) (q (w 0x22a442680730842 0x2444467890b0e92 0x8fc38e823b0ee6 0x2e30682410e02) (w 0x1dd4027801d003d 0x3400080150a16 0x8fc57d823b0ee6 0x185400180050abe))) (q (q (w 0x1c008860d0012 0x14c28c8d88802b 0x7ea00dc04b00ea 0xf428c80d105be) (w 0x1e9421d83570036 0x348c00c80e509fa 0x1c4400b801f003a 0x183411f8afb0476)) (q (w 0x442b6855f0016 0x3c0224019801e 0x31ac324832e8037 0x49428c893301a2) (w 0x12c6c1803d00f2 0x643ba801b138e 0x4007800b002a 0x87c393856d001a)))) (q (q (q (w 0x142af823f15f6 0x183400486150006 0x4a005c0070022 0x48c1f4827b0a32) (w 0x1340cc81a10336 0x38c039802307c2 0x2c39e80951682 0x34000853d001e)) (q (w 0x157c11c86b10ada 0x2430a8003000a 0x600380110c1a 0x403b81ed0221) (w 0x2400180050ada 0x1c008860d001a 0x6748017047a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h78 h79 h96 h97 h125 h128
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404417 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1063,Z1979,(R u63 Z3025 63)⟩,⟨⟨Z329,Z4081,Z329,Z329⟩,Z1264,(R u98 Z2160 98),Z3380⟩,⟨⟨Z554,Z4159,Z554,Z554⟩,Z1464,(R u63 Z2394 63),Z3686⟩,⟨(R u18 Z894 18),(R Z1794 u97 97),Z2733,Z3859⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4012,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),Z2019,(R Z3093 u64 64)⟩,⟨⟨Z353,Z4109,Z353,Z353⟩,(R u82 Z1316 82),(R (R Z2221 u111 111) u123 123),Z3521⟩,⟨(R Z616 u80 80),(R u96 Z1527 96),Z2513,Z3738⟩,⟨Z934,(R u98 Z1837 98),(R u63 Z2808 63),Z3883⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4030 u120 120),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1154,Z2076,Z3185⟩,⟨⟨(R u1 Z424 1),Z4125,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1364,Z2243,Z3578⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1669 1) 34),Z2603,Z3789⟩,⟨Z964,Z1881,Z2872,Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4048 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1203 u32 32),(R Z2114 u97 97),(R u63 Z3244 63)⟩,⟨⟨(R Z509 u66 66),Z4142,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1410,(R Z2324 u111 111),Z3637⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z1763,Z2654,Z3826⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),Z2958,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3999 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1070,Z1985,(R u63 Z3035 63)⟩,⟨⟨Z333,Z4091,Z333,Z333⟩,Z1273,Z2170,Z3471⟩,⟨⟨Z558,(R (R Z4163 u120 120) u124 124),Z558,Z558⟩,Z1473,Z2448,Z3704⟩,⟨(R u82 Z903 82),(R u34 Z1800 34),(R Z2749 u119 119),Z3863⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4016 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),Z2028,(R u63 Z3125 63)⟩,⟨⟨Z385,(R Z4113 u126 126),Z385,Z385⟩,(R u82 Z1325 82),Z2226,Z3538⟩,⟨Z638,(R u96 (R u78 Z1540 78) 96),(R Z2539 u97 97),Z3759⟩,⟨Z938,(R u98 Z1841 98),(R u63 Z2817 63),Z3895⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4034,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1167,Z2088,Z3197⟩,⟨⟨(R u65 Z440 65),(R Z4129 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1370,(R (R Z2274 u112 112) u124 124),Z3589⟩,⟨Z664,(R u98 Z1735 98),Z2616,Z3800⟩,⟨(R u18 Z971 18),Z1892,(R Z2881 u64 64),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R u78 Z281 78),Z4054,(R u78 Z281 78),(R u78 Z281 78)⟩,(R u96 Z1222 96),(R u34 Z2119 34),Z3317⟩,⟨⟨Z532,(R Z4146 u120 120),Z532,Z532⟩,(R u96 Z1425 96),Z2329,Z3645⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1768,Z2673,Z3830⟩,⟨Z1032,(R u98 Z1938 98),(R Z2962 u123 123),Z3937⟩⟩⟩,⟨⟨⟨⟨Z88,Z4004,Z88,Z88⟩,Z1076,(R Z2006 u111 111),Z3074⟩,⟨⟨(R u79 Z340 79),(R Z4099 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1282,Z2193,Z3493⟩,⟨⟨Z584,(R (R Z4167 u124 124) u126 126),Z584,Z584⟩,(R (R Z1495 u95 95) u125 125),(R Z2458 u64 64),Z3719⟩,⟨(R u82 Z910 82),(R u34 Z1812 34),Z2755,Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4022,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),Z2041,(R u63 Z3135 63)⟩,⟨⟨(R Z403 u80 80),Z4117,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1334 82),Z2231,Z3543⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1574 u15 15) u32 32),(R u34 (R u18 Z2560 18) 34),Z3763⟩,⟨Z950,Z1866,(R u63 Z2824 63),Z3901⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4040,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1181 u95 95) u119 119),Z2094,(R Z3201 u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4133 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1389 u95 95) u123 123),Z2283,Z3601⟩,⟨(R u78 Z717 78),(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),Z3806⟩,⟨(R u18 Z985 18),(R Z1900 u97 97),Z2912,Z3923⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4058,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1236,(R u34 Z2134 34),Z3328⟩,⟨⟨(R u79 Z543 79),(R Z4150 u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u96 Z1437 96),Z2341,Z3661⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2707,Z3835⟩,⟨Z1044,(R u98 Z1949 98),Z2969,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4008,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),Z2011,Z3085⟩,⟨⟨(R u79 Z344 79),(R Z4105 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u18 Z1290 18),Z2205,Z3500⟩,⟨Z611,Z1500,Z2488,Z3725⟩,⟨Z917,(R u98 Z1827 98),Z2778,Z3878⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,Z1135,(R (R Z2063 u112 112) u120 120),(R u63 Z3139 63)⟩,⟨⟨(R u1 Z417 1),Z4121,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1346,Z2239,Z3572⟩,⟨(R u78 Z653 78),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u98 (R u82 Z2586 82) 98),Z3773⟩,⟨Z960,Z1874,Z2863,Z3908⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4044,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1189,Z2103,(R u63 Z3240 63)⟩,⟨⟨(R u78 Z486 78),(R (R Z4137 u112 112) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,Z1394,Z2300,Z3620⟩,⟨(R (R u78 Z721 78) u80 80),Z1751,(R (R Z2646 u119 119) u123 123),Z3813⟩,⟨(R u82 Z1000 82),(R u34 Z1906 34),Z2934,Z3929⟩⟩,⟨⟨⟨Z310,Z4062,Z310,Z310⟩,Z1247,(R u98 Z2152 98),Z3339⟩,⟨⟨Z547,Z4155,Z547,Z547⟩,Z1449,(R (R Z2376 u112 112) u126 126),Z3680⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,Z2722,Z3841⟩,⟨Z1052,Z1959,(R (R Z3017 u124 124) u126 126),Z3986⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1064,Z1982,(R u63 Z3029 63)⟩,⟨⟨Z330,Z4083,Z330,Z330⟩,Z1265,(R u98 Z2161 98),Z3432⟩,⟨⟨(R u79 Z555 79),(R Z4160 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1469,(R u63 Z2396 63),Z3697⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1795 u97 97),Z2745,Z3860⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4013 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1107 82),Z2020,(R Z3094 u64 64)⟩,⟨⟨Z362,(R Z4110 u120 120),Z362,Z362⟩,(R u82 Z1319 82),(R (R Z2222 u111 111) u123 123),Z3525⟩,⟨(R Z617 u80 80),(R u96 Z1528 96),Z2525,Z3739⟩,⟨Z935,(R u98 Z1838 98),(R u63 Z2811 63),Z3884⟩⟩,⟨⟨⟨Z194,Z4031,Z194,Z194⟩,Z1155,Z2077,Z3194⟩,⟨⟨(R u1 Z426 1),Z4126,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1366,Z2249,Z3579⟩,⟨(R u79 Z659 79),(R u34 Z1719 34),Z2604,Z3791⟩,⟨Z966,Z1886,Z2875,(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z244,(R Z4049 u126 126),Z244,Z244⟩,(R u96 Z1210 96),(R Z2115 u97 97),(R u63 Z3245 63)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,Z1414,(R (R Z2325 u111 111) u125 125),Z3639⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1764,Z2664,Z3827⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4000 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1072,Z1988,(R u63 Z3036 63)⟩,⟨⟨(R u79 Z334 79),Z4093,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1274,Z2179,Z3488⟩,⟨⟨Z562,(R (R Z4164 u120 120) u126 126),Z562,Z562⟩,Z1478,Z2450,Z3706⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2750 u119 119) u125 125),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1115 82),Z2029,(R u63 Z3126 63)⟩,⟨⟨Z391,Z4114,Z391,Z391⟩,(R u82 Z1329 82),Z2228,Z3539⟩,⟨(R u79 (R u78 Z645 78) 79),(R u63 Z1566 63),Z2541,Z3760⟩,⟨Z940,Z1852,(R u63 Z2820 63),Z3898⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4036,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1177 u95 95) u119 119),Z2089,(R Z3198 u64 64)⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1375,(R (R Z2275 u112 112) u124 124),Z3591⟩,⟨(R u78 Z703 78),(R u98 Z1736 98),Z2619,Z3801⟩,⟨(R u18 Z972 18),Z1893,(R Z2883 u64 64),Z3920⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4055,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u96 Z1225 96),(R u34 Z2122 34),Z3318⟩,⟨⟨(R u79 Z539 79),Z4147,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u96 Z1426 96),Z2330,Z3649⟩,⟨Z795,Z1769,(R (R Z2699 u120 120) u124 124),Z3831⟩,⟨Z1037,(R u98 Z1942 98),(R (R Z2964 u123 123) u125 125),(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4005,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1077 18),(R (R Z2008 u111 111) u119 119),Z3075⟩,⟨⟨(R u79 Z341 79),(R Z4101 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1285,Z2195,Z3495⟩,⟨Z590,(R (R Z1496 u95 95) u125 125),(R Z2459 u64 64),Z3721⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),Z2762,Z3875⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,Z1129,Z2044,(R u63 Z3136 63)⟩,⟨⟨(R Z404 u80 80),Z4118,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1337,Z2233,Z3546⟩,⟨(R u78 Z650 78),(R u128 (R u96 Z1645 96) 128),(R u34 (R u18 Z2561 18) 34),Z3764⟩,⟨Z951,Z1867,(R u63 Z2826 63),Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4041 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1182,Z2096,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z450 65),(R Z4134 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1390 u95 95) u123 123),Z2297,Z3602⟩,⟨(R (R u78 Z718 78) u80 80),(R u98 Z1742 98),(R (R Z2642 u119 119) u123 123),Z3808⟩,⟨(R u18 Z986 18),(R Z1901 u97 97),Z2920,Z3924⟩⟩,⟨⟨⟨Z300,Z4059,Z300,Z300⟩,Z1239,(R u98 Z2145 98),Z3333⟩,⟨⟨(R u79 Z544 79),(R Z4152 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1444 u124 124),Z2343,Z3665⟩,⟨(R u18 (R u1 Z838 1) 18),Z1780,Z2712,Z3837⟩,⟨Z1046,(R u98 Z1950 98),Z2977,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4009 u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),Z2013,Z3086⟩,⟨⟨Z345,Z4106,Z345,Z345⟩,(R u18 Z1293 18),Z2211,Z3505⟩,⟨(R Z612 u80 80),Z1507,Z2499,Z3733⟩,⟨Z922,(R u98 Z1828 98),Z2779,Z3880⟩⟩,⟨⟨⟨Z175,Z4027,Z175,Z175⟩,Z1151,Z2064,(R u63 Z3140 63)⟩,⟨⟨(R u1 Z420 1),(R Z4122 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1347,Z2240,Z3574⟩,⟨(R u78 Z654 78),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3774⟩,⟨Z961,Z1875,Z2865,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4045,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,Z2106,(R u63 Z3241 63)⟩,⟨⟨(R u78 Z491 78),(R Z4138 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,Z1398,Z2302,Z3632⟩,⟨(R u78 Z722 78),Z1752,Z2647,Z3816⟩,⟨(R u82 Z1007 82),(R u34 Z1910 34),Z2935,Z3930⟩⟩,⟨⟨⟨Z316,(R Z4063 u124 124),Z316,Z316⟩,Z1248,(R u98 Z2154 98),Z3341⟩,⟨⟨Z548,(R Z4156 u124 124),Z548,Z548⟩,Z1450,(R u63 Z2385 63),Z3682⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,Z2724,Z3848⟩,⟨Z1053,Z1961,(R u63 Z3019 63),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1065,Z1983,(R u63 Z3030 63)⟩,⟨⟨(R u79 Z331 79),(R Z4085 u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1267,(R u98 Z2163 98),Z3439⟩,⟨⟨(R u79 Z556 79),(R Z4161 u126 126),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1470,(R u63 Z2399 63),Z3699⟩,⟨(R u82 Z901 82),(R Z1796 u97 97),(R (R Z2747 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4014 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),Z2021,(R Z3096 u64 64)⟩,⟨⟨Z372,Z4111,Z372,Z372⟩,(R u82 Z1322 82),Z2223,Z3531⟩,⟨Z618,(R u96 (R u78 Z1529 78) 96),(R Z2537 u97 97),Z3756⟩,⟨Z936,(R u98 Z1839 98),(R u63 Z2814 63),Z3885⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4032 u124 124),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1156,Z2080,Z3195⟩,⟨⟨(R u65 Z434 65),Z4127,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1367,Z2253,Z3582⟩,⟨(R u79 Z660 79),(R u34 Z1720 34),Z2614,Z3793⟩,⟨Z967,Z1887,Z2878,Z3915⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u14 14),Z4051,(R (R Z269 u2 2) u14 14),(R (R Z269 u2 2) u14 14)⟩,(R u96 Z1213 96),(R Z2116 u97 97),(R u63 Z3246 63)⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,(R Z1415 u32 32),(R (R Z2326 u111 111) u125 125),Z3641⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1765,Z2665,Z3828⟩,⟨Z1023,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1074,Z1997,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z335 79),(R Z4095 u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1277,Z2185,Z3489⟩,⟨⟨Z565,(R Z4165 u124 124),Z565,Z565⟩,Z1479,Z2453,Z3716⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R (R Z2752 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),Z2030,(R u63 Z3127 63)⟩,⟨⟨(R Z400 u80 80),(R Z4115 u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u82 Z1331 82),Z2229,Z3540⟩,⟨(R u79 (R u78 Z646 78) 79),(R u63 Z1568 63),(R u34 (R u18 Z2551 18) 34),Z3761⟩,⟨Z941,Z1854,(R u63 Z2821 63),Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4038,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1179 u95 95) u119 119),Z2091,(R Z3199 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4131 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1381,Z2276,Z3595⟩,⟨(R u78 Z705 78),(R u98 Z1737 98),Z2620,Z3803⟩,⟨(R u18 Z981 18),Z1894,(R Z2884 u64 64),Z3921⟩⟩,⟨⟨⟨(R u78 Z288 78),(R Z4056 u112 112),(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1231 u120 120),(R u34 Z2125 34),Z3325⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,Z1428,Z2331,Z3651⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1770,Z2700,Z3832⟩,⟨Z1038,(R u98 Z1943 98),Z2965,(R Z3939 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4006,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),(R (R Z2009 u111 111) u119 119),Z3079⟩,⟨⟨Z342,Z4103,Z342,Z342⟩,Z1286,Z2196,Z3496⟩,⟨Z600,(R (R Z1497 u95 95) u125 125),(R Z2460 u64 64),Z3722⟩,⟨(R u82 Z914 82),Z1824,Z2767,Z3876⟩⟩,⟨⟨⟨Z159,Z4024,Z159,Z159⟩,Z1130,(R (R Z2061 u112 112) u120 120),(R u63 Z3137 63)⟩,⟨⟨(R Z405 u80 80),Z4119,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1341,Z2235,Z3551⟩,⟨(R u78 Z651 78),(R u128 (R u96 Z1647 96) 128),(R u98 (R u82 Z2577 82) 98),Z3765⟩,⟨Z952,Z1868,Z2860,Z3906⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4042,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1185,Z2100,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z452 65),(R Z4135 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1392 u95 95) u123 123),Z2298,Z3612⟩,⟨(R (R u78 Z719 78) u80 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2644 u123 123),Z3809⟩,⟨(R u82 Z997 82),(R Z1903 u97 97),Z2922,Z3926⟩⟩,⟨⟨⟨Z304,Z4060,Z304,Z304⟩,Z1242,(R u98 Z2148 98),Z3335⟩,⟨⟨(R u79 Z545 79),Z4153,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1447,(R u78 Z2362 78),Z3668⟩,⟨(R u18 (R u1 Z840 1) 18),Z1781,Z2719,Z3839⟩,⟨Z1048,Z1955,Z2978,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4010 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1094 18),Z2014,Z3091⟩,⟨⟨(R u79 Z346 79),Z4107,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3506⟩,⟨(R Z613 u80 80),Z1509,Z2511,Z3735⟩,⟨Z924,(R u98 Z1829 98),Z2789,Z3881⟩⟩,⟨⟨⟨Z184,Z4028,Z184,Z184⟩,Z1152,Z2065,Z3182⟩,⟨⟨(R u1 Z421 1),(R Z4123 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1358,Z2241,Z3575⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1666 1) 34),Z2594,Z3784⟩,⟨Z962,Z1877,Z2866,Z3911⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4046 u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1198,Z2109,(R u63 Z3242 63)⟩,⟨⟨(R u78 Z497 78),(R (R Z4139 u112 112) u124 124),(R u78 Z497 78),(R u78 Z497 78)⟩,Z1403,Z2320,Z3633⟩,⟨(R (R u78 Z723 78) u80 80),Z1754,Z2652,Z3817⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z2938,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z319,(R Z4064 u126 126),Z319,Z319⟩,Z1260,(R u98 Z2157 98),Z3347⟩,⟨⟨(R u79 Z550 79),(R Z4157 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1453,(R u63 Z2388 63),Z3683⟩,⟨(R u82 (R u65 Z866 65) 82),Z1791,Z2726,Z3854⟩,⟨Z1057,Z1964,(R u63 Z3023 63),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1069,Z1984,(R u63 Z3031 63)⟩,⟨⟨Z332,Z4088,Z332,Z332⟩,Z1268,Z2166,Z3470⟩,⟨⟨(R u79 Z557 79),(R Z4162 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1471,Z2446,Z3703⟩,⟨(R u82 Z902 82),Z1799,(R (R Z2748 u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4015 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z2025,(R Z3097 u64 64)⟩,⟨⟨Z373,(R Z4112 u124 124),Z373,Z373⟩,(R u82 Z1323 82),Z2224,Z3536⟩,⟨Z637,(R u96 (R u78 Z1538 78) 96),(R Z2538 u97 97),Z3758⟩,⟨Z937,(R u98 Z1840 98),(R u63 Z2815 63),Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4033 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1161,Z2086,Z3196⟩,⟨⟨(R u65 Z437 65),Z4128,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1369,Z2258,Z3586⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),Z2615,Z3799⟩,⟨Z970,Z1888,(R Z2880 u64 64),(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u78 Z275 78),Z4053,(R u78 Z275 78),(R u78 Z275 78)⟩,(R u96 Z1216 96),Z2117,(R (R u63 Z3247 63) u64 64)⟩,⟨⟨Z528,(R Z4145 u120 120),Z528,Z528⟩,(R u96 Z1421 96),(R (R Z2328 u111 111) u125 125),Z3644⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1766,Z2671,Z3829⟩,⟨Z1025,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),(R Z3936 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4003,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1075,(R (R Z2005 u111 111) u119 119),Z3073⟩,⟨⟨Z336,Z4097,Z336,Z336⟩,Z1280,Z2191,Z3491⟩,⟨⟨Z571,(R Z4166 u126 126),Z571,Z571⟩,Z1490,(R Z2456 u64 64),Z3718⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),Z2753,Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),Z2031,(R u63 Z3128 63)⟩,⟨⟨(R Z401 u80 80),Z4116,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u82 Z1332 82),Z2230,Z3542⟩,⟨(R u79 (R u78 Z647 78) 79),(R u63 Z1571 63),(R u34 (R u18 Z2557 18) 34),Z3762⟩,⟨Z948,Z1855,(R u63 Z2823 63),Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4039,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1180 u95 95) u119 119),Z2093,(R Z3200 u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4132 u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1388 u95 95),Z2281,Z3596⟩,⟨(R u78 Z714 78),(R u98 Z1739 98),Z2636,Z3805⟩,⟨(R u18 Z983 18),Z1898,(R Z2885 u64 64),Z3922⟩⟩,⟨⟨⟨(R u78 Z293 78),Z4057,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1235,(R u34 Z2131 34),Z3327⟩,⟨⟨Z542,(R Z4149 u124 124),Z542,Z542⟩,(R u96 Z1432 96),Z2332,Z3654⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,Z2706,Z3833⟩,⟨Z1043,(R u98 Z1948 98),Z2966,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4007,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R (R Z2010 u111 111) u119 119),Z3080⟩,⟨⟨(R u79 Z343 79),Z4104,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1288,Z2200,Z3498⟩,⟨Z605,(R (R Z1499 u95 95) u125 125),(R Z2461 u64 64),Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1826 98),Z2768,Z3877⟩⟩,⟨⟨⟨Z161,(R Z4025 u112 112),Z161,Z161⟩,Z1132,(R (R Z2062 u112 112) u120 120),(R u63 Z3138 63)⟩,⟨⟨Z406,(R Z4120 u120 120),Z406,Z406⟩,Z1342,Z2236,Z3561⟩,⟨(R u78 Z652 78),(R u128 (R u96 Z1650 96) 128),(R u98 (R u82 Z2583 82) 98),Z3767⟩,⟨Z953,Z1872,Z2862,Z3907⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4043,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1186,Z2102,(R u63 Z3239 63)⟩,⟨⟨Z455,(R Z4136 u112 112),Z455,Z455⟩,(R (R Z1393 u95 95) u123 123),Z2299,Z3613⟩,⟨(R (R u78 Z720 78) u80 80),Z1746,(R (R Z2645 u119 119) u123 123),Z3810⟩,⟨(R u82 Z998 82),Z1905,Z2933,Z3928⟩⟩,⟨⟨⟨Z307,(R Z4061 u120 120),Z307,Z307⟩,Z1245,(R u98 Z2151 98),Z3337⟩,⟨⟨Z546,(R Z4154 u120 120),Z546,Z546⟩,Z1448,(R u78 Z2364 78),Z3670⟩,⟨(R u82 (R u65 Z859 65) 82),Z1782,Z2721,Z3840⟩,⟨Z1051,Z1958,Z2990,Z3985⟩⟩⟩,⟨⟨⟨⟨Z113,Z4011,Z113,Z113⟩,Z1100,Z2016,(R Z3092 u64 64)⟩,⟨⟨Z349,Z4108,Z349,Z349⟩,(R u18 Z1303 18),(R (R Z2219 u111 111) u123 123),Z3517⟩,⟨(R Z614 u80 80),(R (R Z1521 u14 14) u32 32),Z2512,Z3737⟩,⟨Z926,(R u98 Z1836 98),(R (R Z2805 u120 120) u126 126),Z3882⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4029,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1153,Z2074,Z3183⟩,⟨⟨(R u1 Z423 1),(R Z4124 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1363,Z2242,Z3577⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1668 1) 34),Z2601,Z3787⟩,⟨Z963,Z1880,Z2871,Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4047,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1201,(R Z2112 u97 97),(R u63 Z3243 63)⟩,⟨⟨(R u78 Z498 78),(R (R Z4140 u112 112) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,Z1404,(R (R Z2323 u111 111) u125 125),Z3635⟩,⟨(R u79 Z761 79),Z1756,Z2653,Z3823⟩,⟨(R u82 Z1010 82),(R u34 Z1916 34),Z2947,Z3932⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4079,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1262,(R u98 Z2158 98),Z3349⟩,⟨⟨(R u79 Z551 79),(R Z4158 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1455,(R u63 Z2390 63),Z3684⟩,⟨(R u18 Z885 18),Z1792,Z2732,Z3858⟩,⟨Z1058,Z1970,(R u63 Z3024 63),Z3994⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
