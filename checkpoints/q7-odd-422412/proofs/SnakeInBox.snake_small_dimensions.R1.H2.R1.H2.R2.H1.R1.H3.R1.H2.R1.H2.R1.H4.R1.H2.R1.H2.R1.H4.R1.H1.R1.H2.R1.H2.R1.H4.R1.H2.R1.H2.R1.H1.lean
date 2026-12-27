import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s1093446 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138548666662936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 53331750412305) (lf 132507057856689)) (node (node (lf 43432789794827) (lf 13087653934) (lf 43432789794827) (lf 43432789794827)) (lf 63225610018867) (lf 14564384979) (lf 139104664527037)) (node (node (lf 47832446984199) (lf 131955220676686) (lf 47832446984199) (lf 47832446984199)) (lf 1116994424494424216) (lf 139103053766869) (lf 3391803)) (node (lf 121508719763613) (lf 5973286983) (lf 127558852591782) (lf 3457387))) (node (node (node (lf 2617434119) (lf 138548935098396) (lf 2617434119) (lf 2617434119)) (lf 58827831861259) (lf 132506252353681) (lf 133605898215603)) (node (node (lf 114908697059465) (lf 117659958689846) (lf 114908697059465) (lf 114908697059465)) (lf 1482805) (lf 66526963769429) (lf 1056881)) (node (node (lf 101715094462613) (lf 126458467762266) (lf 101715094462613) (lf 101715094462613)) (lf 139100906021037) (lf 1843359) (lf 3293509)) (node (lf 10671579287) (lf 1663051) (lf 136905372803273) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 131951999451166) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 133604958691475) (lf 139104664576181)) (node (node (lf 10134659219) (lf 15369453626) (lf 10134659219) (lf 10134659219)) (lf 1396146674501828646) (lf 123709622395033) (lf 3178773)) (node (node (lf 50029859676187) (lf 16643981413) (lf 50029859676187) (lf 50029859676187)) (lf 811075) (lf 15101304993) (lf 3490135)) (node (lf 1859747) (lf 5436448843) (lf 130307900137643) (lf 3441023))) (node (node (node (lf 11476885643) (lf 14631067738) (lf 11476885643) (lf 11476885643)) (lf 96768768688294) (lf 16443416787) (lf 13872528070709319761976)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 3825655833) (lf 14698569931) (lf 3309863)) (node (node (lf 102815008776331) (lf 138555109113976) (lf 102815008776331) (lf 102815008776331)) (lf 1630279) (lf 958565) (lf 3490145)) (node (lf 88858040197222780681601030) (lf 1504246261309063182) (lf 139104127639725) (lf 128652524994576)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 62128917192777) (lf 132506990739632)) (node (node (lf 87420906365067) (lf 123156980039726) (lf 87420906365067) (lf 87420906365067)) (lf 102816619602099) (lf 14430134471) (lf 139104597409980)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 172627285327898) (lf 123709890928797) (lf 3522875)) (node (lf 8117414157133615939724) (lf 5973286921) (lf 62129454243913) (lf 3441009))) (node (node (node (lf 13355786375) (lf 100066161770526) (lf 13355786375) (lf 13355786375)) (lf 129205167038635) (lf 8855446076609906933904) (lf 133605831098546)) (node (node (lf 114909770817673) (lf 126456051843126) (lf 114909770817673) (lf 114909770817673)) (lf 12148170901) (lf 103972048137830297449857048) (lf 3227907)) (node (node (lf 119307817394327) (lf 15033213024) (lf 119307817394327) (lf 119307817394327)) (lf 851282596235411612) (lf 1761487) (lf 3359055)) (node (lf 88521223381137) (lf 99740291233316286277107722) (lf 9150666052579048063176) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 11677319203) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906250925) (lf 8929188018558074372242) (lf 136905641074869)) (node (node (lf 10403111059) (lf 136351925076026) (lf 10403111059) (lf 10403111059)) (lf 101717107957927) (lf 8265118743802991411352) (lf 3375389)) (node (node (lf 50029859659787) (lf 128658296356966) (lf 50029859659787) (lf 50029859659787)) (lf 1859779) (lf 1013430876934635680) (lf 3359067)) (node (lf 1417385) (lf 14027432139) (lf 1062978719843958954) (lf 85771570872336))) (node (node (node (lf 42333143965709) (lf 15436374118) (lf 42333143965709) (lf 42333143965709)) (lf 97318524526737) (lf 14564368533) (lf 136905574121688)) (node (node (lf 1237015) (lf 16241942642) (lf 1237015) (lf 1237015)) (lf 3825541145) (lf 53332555817037) (lf 3440943)) (node (lf 8043492070650799079562) (lf 47834057990151) (lf 2007269) (lf 3309923)) (node (lf 127005875314855) (lf 14027448519) (lf 132507057627309) (lf 86871619387416)))) (node (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (lf 15637881001) (lf 132505178595529) (lf 1990771)) (node (node (lf 113809185431687) (lf 128654538260526) (lf 113809185431687) (lf 113809185431687)) (lf 133602810945683) (lf 1777753) (lf 8658067577)) (node (node (lf 118209782145171) (lf 128657222615126) (lf 118209782145171) (lf 118209782145171)) (lf 102816351084699) (lf 139103053717661) (lf 3440961)) (node (lf 17044242358287) (lf 15638012103) (lf 66528037642313) (lf 3539313))) (node (node (node (lf 11208417415) (lf 113260301500446) (lf 11208417415) (lf 11208417415)) (lf 129204361715851) (lf 63228026200147) (lf 68727597867093)) (node (node (lf 7674638256168252850316) (lf 138550679928886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685058197) (lf 123709622509721) (lf 3416479)) (node (node (lf 7969822190145161576596) (lf 131956428636256) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 2621496) (lf 1843297) (lf 3490127)) (node (lf 1008894837821505688) (lf 129206375243915) (lf 1925227) (lf 3219847))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 25841409253391) (lf 6241820755) (lf 9298262528114529304756)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 101167352135846) (lf 1558296054712647706) (lf 3408159)) (node (node (lf 102815008792731) (lf 131957099724906) (lf 102815008792731) (lf 102815008792731)) (lf 1745091) (lf 106994141352965631956762658) (lf 3490139)) (node (lf 1876141) (lf 15906513101) (lf 62129722712109) (lf 100065222246416))) (node (node (node (lf 112710479126669) (lf 16241680498) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 1761367) (lf 1121530463204868280)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297269) (lf 51133398229021) (lf 3162419)) (node (lf 1286173) (lf 127007486173319) (lf 1612345848116297766) (lf 3424615)) (node (lf 127005338427527) (lf 1712209) (lf 9298240007367613317292) (lf 113259898847256)))) (node (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 58827831877675) (lf 123709085556881) (lf 1666395090623021106)) (node (node (lf 7600842271574581174410) (lf 138550143057966) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133603213598867) (lf 66526963769431) (lf 8658034801)) (node (node (lf 7896026202252887867526) (lf 138552827412566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 102816283967642) (lf 9298154428528259072156) (lf 3547567)) (node (lf 157232243326990) (lf 15638143177) (lf 132506789404841) (lf 3506547))) (node (node (node (lf 1122313) (lf 10604027934) (lf 1122313) (lf 1122313)) (lf 8633913990596238000266) (lf 102158438002440724053245970) (lf 139104933028083)) (node (node (lf 1543675923) (lf 117660227125306) (lf 1543675923) (lf 1543675923)) (lf 1499191) (lf 136904298930389) (lf 3547567)) (node (node (lf 1269787) (lf 15705350250) (lf 1269787) (lf 1269787)) (lf 21475885112) (lf 1585337444088905808) (lf 3359063)) (node (lf 811043) (lf 8043708269824413548682) (lf 1630362445917274154) (lf 3506557))) (node (node (node (lf 13624254603) (lf 13825761358) (lf 13624254603) (lf 13624254603)) (lf 1360112928808026126) (lf 7852466261) (lf 66528305946681)) (node (node (lf 15944596496403) (lf 15033172035) (lf 15944596496403) (lf 15944596496403)) (lf 100617260679318) (lf 14832853195) (lf 3522847)) (node (node (lf 120407060603019) (lf 136355548954736) (lf 120407060603019) (lf 120407060603019)) (lf 1745101) (lf 8929260084949279064226) (lf 3375457)) (node (lf 30239724216359) (lf 8707854109071898132620) (lf 139104396091627) (lf 117657408552976))) (node (node (node (lf 25840603766799) (lf 16912769148) (lf 25840603766799) (lf 25840603766799)) (lf 1080961229026328744) (lf 1540279456911474758) (lf 1711438235534524524)) (node (node (lf 47832446984211) (lf 13825253454) (lf 47832446984211) (lf 47832446984211)) (lf 136901614280857) (lf 53332555702301) (lf 3473719)) (node (lf 103914654638235) (lf 8486430125394151096454) (lf 128108608643239) (lf 3309929)) (node (lf 8486285992611741450374) (lf 53331750412361) (lf 1657395039200706664) (lf 126454038577176))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 62127843434513) (lf 132507057660081)) (node (node (lf 25840603750407) (lf 113261375242286) (lf 25840603750407) (lf 25840603750407)) (lf 32439284424723) (lf 119311441748119) (lf 139104664395965)) (node (node (lf 100615582834835) (lf 136353267253326) (lf 100615582834835) (lf 100615582834835)) (lf 1531963) (lf 139103053766861) (lf 3440955)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 127008761233574) (lf 3285391))) (node (node (node (lf 4764917767) (lf 10603487262) (lf 4764917767) (lf 4764917767)) (lf 102816082665643) (lf 8855446076609906966728) (lf 134156727894226)) (node (node (lf 114908697043081) (lf 119858981978166) (lf 114908697043081) (lf 114908697043081)) (lf 7852204085) (lf 66526963769417) (lf 1056865)) (node (node (lf 119307280507029) (lf 131956025983066) (lf 119307280507029) (lf 119307280507029)) (lf 139100906021021) (lf 1794263) (lf 3342661)) (node (lf 720663361889681550) (lf 50033081294923) (lf 136905372803241) (lf 3375481))) (node (node (node (lf 110512261243017) (lf 133051511095326) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 133605361377491) (lf 134706483601589)) (node (node (lf 10403094675) (lf 126456320278586) (lf 10403094675) (lf 10403094675)) (lf 1396146674501828630) (lf 136904298930329) (lf 3375385)) (node (node (lf 50029725442067) (lf 16644874360) (lf 50029725442067) (lf 50029725442067)) (lf 1630403) (lf 15101272273) (lf 3539287)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 129758144512202) (lf 3473791))) (node (node (node (lf 13624369291) (lf 15033172003) (lf 13624369291) (lf 13624369291)) (lf 96768768688270) (lf 14295916693) (lf 136905641238745)) (node (node (lf 117108525703317) (lf 15705071722) (lf 117108525703317) (lf 117108525703317)) (lf 8120639543) (lf 14698569883) (lf 3326247)) (node (lf 120407194820747) (lf 47834058006599) (lf 1876195) (lf 3514795)) (node (lf 100617059377319) (lf 1504246261309030414) (lf 130307900154029) (lf 131951059927056)))) (node (node (node (node (lf 1204363) (lf 102265050841116) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 53331750363153) (lf 132506990543024)) (node (node (lf 96216999387275) (lf 11677769774) (lf 96216999387275) (lf 96216999387275)) (lf 100617462112403) (lf 14430134423) (lf 139104597278908)) (node (node (lf 118207768879239) (lf 14362124374) (lf 118207768879239) (lf 118207768879239)) (lf 1414162721943142426) (lf 139103322218701) (lf 3350935)) (node (lf 8117414155484147122316) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3457393))) (node (node (node (lf 10134610055) (lf 102265185058846) (lf 10134610055) (lf 10134610055)) (lf 129204227498123) (lf 8855446076609772716176) (lf 2007157)) (node (node (lf 6493974569610265067656) (lf 128655075131446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16443154611) (lf 136903762043093) (lf 3293443)) (node (node (lf 119307817394325) (lf 15369764960) (lf 119307817394325) (lf 119307817394325)) (lf 1135011022429913244) (lf 1761439) (lf 3408207)) (node (lf 123705863938201) (lf 129206509478091) (lf 8855486620552901755048) (lf 3506553))) (node (node (node (lf 1138699) (lf 11678277678) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 8929206032956583854226) (lf 139104664330421)) (node (node (lf 12013723795) (lf 138550948364346) (lf 12013723795) (lf 12013723795)) (lf 101717107957911) (lf 1794139) (lf 3391773)) (node (node (lf 50031738740763) (lf 131956831289446) (lf 50031738740763) (lf 50031738740763)) (lf 11953940565911115726914) (lf 1859683) (lf 3391835)) (node (lf 1482921) (lf 14832738507) (lf 129207784521898) (lf 86871082516496))) (node (node (node (lf 86321394720907) (lf 15704809578) (lf 86321394720907) (lf 86321394720907)) (lf 132503030849709) (lf 16443482325) (lf 136905574121656)) (node (node (lf 17044108140563) (lf 16643981379) (lf 17044108140563) (lf 17044108140563)) (lf 8120639529) (lf 68725987057755) (lf 3457327)) (node (lf 8043618172539944263826) (lf 56630687883271) (lf 1892455) (lf 3342691)) (node (lf 127004935774343) (lf 14027448463) (lf 139104127393965) (lf 95667712540696)))) (node (node (node (node (lf 1597587) (lf 119857237147676) (lf 1597587) (lf 1597587)) (lf 15637749897) (lf 132506252353743) (lf 1666395641519816786)) (node (node (lf 96217938927759) (lf 131953073193006) (lf 96217938927759) (lf 96217938927759)) (lf 102816619585683) (lf 53332287348821) (lf 8658067569)) (node (node (lf 118209782145159) (lf 131955757547606) (lf 118209782145159) (lf 118209782145159)) (lf 103366643826858) (lf 139103053652125) (lf 3473729)) (node (lf 1288046537603203086) (lf 13490512009) (lf 108807751488355205353373736) (lf 3391859))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 129205167022219) (lf 63228026216531) (lf 68727597867061)) (node (node (lf 7674638256168252850312) (lf 12482797626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16443220149) (lf 136903762043081) (lf 3449251)) (node (node (lf 7969822186296669536392) (lf 133055940280416) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 21475885112) (lf 53332555800657) (lf 3539279)) (node (lf 1008894837821505680) (lf 129207314800843) (lf 59930565173291) (lf 3375485))) (node (node (node (lf 5033385995) (lf 1597475) (lf 5033385995) (lf 5033385995)) (lf 166029410254886) (lf 7852433491) (lf 9298276040562678857908)) (node (node (lf 14161436819) (lf 14362894422) (lf 14161436819) (lf 14161436819)) (lf 101167352135830) (lf 1558296054712582170) (lf 3440927)) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (lf 1679561) (lf 106994141370980030466244642) (lf 3539291)) (node (lf 1876149) (lf 15906611405) (lf 68726792478797) (lf 102264245534736))) (node (node (node (lf 918828891648401546) (lf 16643981347) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030833297) (lf 48934106587207) (lf 2072701)) (node (node (lf 47832447000599) (lf 117661569302606) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 68725718605853) (lf 3359031)) (node (lf 1279072873654468628) (lf 127008023044231) (lf 1612345848116068390) (lf 3457383)) (node (lf 127005875298439) (lf 53331750412365) (lf 1974385) (lf 117657945423896)))) (node (node (node (node (lf 4764803079) (lf 128653330300956) (lf 4764803079) (lf 4764803079)) (lf 32438747488267) (lf 132505178579089) (lf 134706483716307)) (node (node (lf 7600842271574514024582) (lf 102266795671606) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 6863008549520194945170) (lf 53332287348761) (lf 8658034785)) (node (node (lf 7896026205551422750854) (lf 123159932829786) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916399665309) (lf 1843419) (lf 3178821)) (node (lf 1288046537603203086) (lf 14564270217) (lf 136904835915977) (lf 3539315))) (node (node (node (lf 9740205152083657170950) (lf 15369224222) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1417261) (lf 102158438020455122562727954) (lf 136905641320661)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 31339772796967) (lf 123709622493337) (lf 3383707)) (node (node (lf 17044376608787) (lf 16107044965) (lf 17044376608787) (lf 17044376608787)) (lf 21475885112) (lf 1585337444088873040) (lf 3408215)) (node (lf 1368227) (lf 8634004080183119200394) (lf 1630361895557480490) (lf 3359103))) (node (node (node (lf 10403045515) (lf 14362001443) (lf 10403045515) (lf 10403045515)) (lf 97318524510375) (lf 5973385237) (lf 13872528070710125199448)) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 14832853147) (lf 3178789)) (node (node (lf 120409073885339) (lf 138554572243056) (lf 120409073885339) (lf 120409073885339)) (lf 1876173) (lf 8929278099347788546210) (lf 3408225)) (node (lf 30239724199943) (lf 1695823) (lf 132507057873101) (lf 119856431841296))) (node (node (node (lf 43432789811215) (lf 100067235512366) (lf 43432789811215) (lf 43432789811215)) (lf 1080961228892078224) (lf 1540279456911474710) (lf 1711438235534524508)) (node (node (lf 30238650327047) (lf 15369617486) (lf 30238650327047) (lf 30238650327047)) (lf 136901614182553) (lf 68725987057693) (lf 3506487)) (node (lf 121506840682651) (lf 8486466154191170060422) (lf 128108608413863) (lf 3359083)) (node (lf 8486322021408760414342) (lf 62127843434569) (lf 1657395039200706640) (lf 128653061865496))))) (node (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 62128917192781) (lf 132506789224625)) (node (node (lf 43432789794823) (lf 117659421818926) (lf 43432789794823) (lf 43432789794823)) (lf 63225878470707) (lf 14564384967) (lf 139104127525053)) (node (node (lf 118207768879251) (lf 138552290541646) (lf 118207768879251) (lf 118207768879251)) (lf 172627285393450) (lf 139103053766813) (lf 3473723)) (node (lf 8117288054694580748428) (lf 7047094345) (lf 1908841) (lf 3375473))) (node (node (node (lf 9597689991) (lf 10940039198) (lf 9597689991) (lf 9597689991)) (lf 129204361732267) (lf 8265082710607389065360) (lf 134156727894194)) (node (node (lf 97317584773261) (lf 123157516910646) (lf 97317584773261) (lf 97317584773261)) (lf 12416622771) (lf 66526963769369) (lf 3162371)) (node (node (lf 88520954929289) (lf 136354072559706) (lf 88520954929289) (lf 88520954929289)) (lf 139100905971869) (lf 1794255) (lf 3490121)) (node (lf 88521357631641) (lf 58829979639883) (lf 132506789159081) (lf 3408249))) (node (node (node (lf 756688309946753158) (lf 136350046027806) (lf 756688309946753158) (lf 756688309946753158)) (lf 12685025453) (lf 133605092909203) (lf 139104933028053)) (node (node (lf 12013707411) (lf 128655343566906) (lf 12013707411) (lf 12013707411)) (lf 1396146674501730326) (lf 136903761928345) (lf 3490073)) (node (node (lf 50031738724379) (lf 16912449637) (lf 50031738724379) (lf 50031738724379)) (lf 1663171) (lf 15101272225) (lf 3211609)) (node (lf 1384611) (lf 6241787981) (lf 129758144512170) (lf 3506559))) (node (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (lf 96768768655502) (lf 14832836821) (lf 136905641238713)) (node (node (lf 117110136316053) (lf 16107044931) (lf 117110136316053) (lf 117110136316053)) (lf 66524279136281) (lf 990912328639266970) (lf 3359023)) (node (lf 120409073868939) (lf 56630687899719) (lf 1908965) (lf 3539297)) (node (lf 127005338443943) (lf 1504245711217672206) (lf 139104396091597) (lf 136349106503696)))) (node (node (node (node (lf 1335435) (lf 13087506460) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 62128917192721) (lf 132506722107568)) (node (node (lf 113809185431691) (lf 15369355310) (lf 113809185431691) (lf 113809185431691)) (lf 133602945179827) (lf 14430036119) (lf 139104060407996)) (node (node (lf 118209782161559) (lf 15369683030) (lf 118209782161559) (lf 118209782161559)) (lf 103916399648939) (lf 123709890863261) (lf 3375425)) (node (lf 8117414157133615890572) (lf 14027399367) (lf 66527500755017) (lf 3482023))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (lf 102816082649227) (lf 1728595) (lf 68727597867123)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685090997) (lf 119311441764505) (lf 3326211)) (node (node (lf 6789122479188201341064) (lf 126458870415456) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1135011022429847708) (lf 1695903) (lf 3440975)) (node (lf 123705863938193) (lf 129207314784459) (lf 9150634525732254580904) (lf 3539321))) (node (node (node (lf 1006739467) (lf 12215148598) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 1744981) (lf 9298276040563618513076)) (node (node (lf 14161207443) (lf 13825065027) (lf 14161207443) (lf 14161207443)) (lf 101717107859607) (lf 51133398278171) (lf 3490077)) (node (node (lf 85232590957988797898440714) (lf 136354877866086) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1646787) (lf 63229100089443) (lf 3440987)) (node (lf 1876137) (lf 15906480331) (lf 1941613) (lf 10939924496))) (node (node (node (lf 95117487743115) (lf 16107044899) (lf 95117487743115) (lf 95117487743115)) (lf 97318524493969) (lf 14832803989) (lf 136905573990584)) (node (node (lf 17044108140551) (lf 16644595832) (lf 17044108140551) (lf 17044108140551)) (lf 8120639513) (lf 53332555816989) (lf 3506479)) (node (lf 8043618172539944263818) (lf 127008023060679) (lf 56631493189671) (lf 3359079)) (node (lf 100617059360903) (lf 13893198023) (lf 8855504637150434525356) (lf 100065759117336)))) (node (node (node (node (lf 873787397950750854) (lf 123155772080156) (lf 873787397950750854) (lf 873787397950750854)) (lf 1400875) (lf 132505178595473) (lf 1666395641519816754)) (node (node (lf 6420178585566483398790) (lf 133052584837166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133603213631667) (lf 66526426882133) (lf 8658067553)) (node (node (lf 6715326495144419672198) (lf 133055269191766) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103366643826842) (lf 9298167940976811344076) (lf 3506497)) (node (lf 157232243359766) (lf 14564335817) (lf 136905372803303) (lf 3424627))) (node (node (node (lf 13356032135) (lf 119857371365406) (lf 13356032135) (lf 13356032135)) (lf 6862972516324592599178) (lf 50033618214931) (lf 112434676543674628493180980)) (node (node (lf 7674638256168252833928) (lf 13087752250) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443154581) (lf 119311441666201) (lf 3482023)) (node (node (lf 7969822190145161576584) (lf 136354475212896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 21475885112) (lf 12987084341976316444752) (lf 3162451)) (node (lf 1008894837821472912) (lf 129206509461643) (lf 1630362445917470794) (lf 3391869))) (node (node (node (lf 10403029131) (lf 1597603) (lf 10403029131) (lf 10403029131)) (lf 166029410254862) (lf 5704933397) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 14630469699) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3473695)) (node (node (lf 120407060603027) (lf 138554169589866) (lf 120407060603027) (lf 120407060603027)) (lf 1745097) (lf 133606435250403) (lf 3244381)) (node (lf 1026919682631073954) (lf 14832738445) (lf 68727060930637) (lf 13087408144))) (node (node (node (lf 918828892453707914) (lf 16644333688) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 48934106587159) (lf 68727329366109)) (node (node (lf 30238650327059) (lf 119860592590926) (lf 30238650327059) (lf 30238650327059)) (lf 136901614297257) (lf 68725987057749) (lf 3408183)) (node (lf 1279072873654468620) (lf 8486466157489772093634) (lf 1612345298024710182) (lf 3506535)) (node (lf 6715398561535624495238) (lf 62127843434573) (lf 62129722695761) (lf 119856968712216)))) (node (node (node (node (lf 1543626759) (lf 131951865233436) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 132506252353737) (lf 134706483716275)) (node (node (lf 44531361898509) (lf 13087719478) (lf 44531361898509) (lf 44531361898509)) (lf 8929043885775664726162) (lf 66526426882121) (lf 1056889)) (node (node (lf 1253401) (lf 14630559834) (lf 1253401) (lf 1253401)) (lf 139100906021045) (lf 1843415) (lf 3195205)) (node (lf 10805829787) (lf 15638012041) (lf 136904835915945) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 126454441230366) (lf 84122371432583) (lf 84122371432583)) (lf 11879686315) (lf 133605092925651) (lf 136905641320629)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 31339772796951) (lf 136903762026649) (lf 3260681)) (node (node (lf 17044376608779) (lf 16108003440) (lf 17044376608779) (lf 17044376608779)) (lf 614467) (lf 15101305049) (lf 3424599)) (node (lf 1400995) (lf 8634058124478159274122) (lf 130307900334283) (lf 3383707))) (node (node (node (lf 11476787339) (lf 14362632278) (lf 11476787339) (lf 11476787339)) (lf 97318524477583) (lf 14564368595) (lf 13872528070710125199416)) (node (node (lf 10182981059645284720658) (lf 1597541) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 3825655861) (lf 121510733439179) (lf 3309861)) (node (node (lf 102815008776339) (lf 136355683172466) (lf 102815008776339) (lf 102815008776339)) (lf 1876181) (lf 827491) (lf 3440993)) (node (lf 56628540203047) (lf 44535523139599) (lf 132507057873069) (lf 123154966773776))) (node (node (node (lf 43433863553039) (lf 102266258800686) (lf 43433863553039) (lf 43433863553039)) (lf 1466419) (lf 1540279456911376406) (lf 1711438235534458972)) (node (node (lf 47830836371463) (lf 126457662455886) (lf 47830836371463) (lf 47830836371463)) (lf 833265998702641304) (lf 105181121517887267174711324) (lf 3522871)) (node (lf 103914386186381) (lf 8486466157489704943750) (lf 127558852821190) (lf 3391851)) (node (lf 1384489) (lf 44535523123217) (lf 1657395039200673872) (lf 131951596797976))))) (node (node (node (node (node (lf 1335431) (lf 95667980976156) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 53331750395921) (lf 132506990739664)) (node (node (lf 43433863667727) (lf 119858445107246) (lf 43433863667727) (lf 43433863667727)) (lf 92487031301390908245950482) (lf 14564384919) (lf 139104597410012)) (node (node (lf 100615985504407) (lf 119861129461846) (lf 100615985504407) (lf 100615985504407)) (lf 172627285393434) (lf 139103322218709) (lf 3506491)) (node (lf 8117414157133615939732) (lf 7047159881) (lf 66528037642343) (lf 3408241))) (node (node (node (lf 11208302727) (lf 95668115193886) (lf 11208302727) (lf 11208302727)) (lf 102815948431499) (lf 8855446076609906966672) (lf 134156727763122)) (node (node (lf 97317584773257) (lf 15369420854) (lf 97317584773257) (lf 97317584773257)) (lf 12685058227) (lf 103972048106303450790821912) (lf 3187075)) (node (node (lf 101715631349911) (lf 138553095848026) (lf 101715631349911) (lf 101715631349911)) (lf 139100905906333) (lf 1794207) (lf 3162443)) (node (lf 88521357598865) (lf 50033081278475) (lf 136904835670185) (lf 3424633))) (node (node (node (lf 900812294115631238) (lf 138549069316126) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686285) (lf 8043744303020015894674) (lf 139104933028021)) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (lf 1396146124410372118) (lf 9150593986187843240136) (lf 3244315)) (node (node (lf 50029859659795) (lf 16913309820) (lf 50029859659795) (lf 50029859659795)) (lf 1728707) (lf 15101206689) (lf 3277145)) (node (lf 1417379) (lf 5436448781) (lf 129758144315562) (lf 3539327))) (node (node (node (lf 7453250302387237781643) (lf 1876131) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218677297294) (lf 16443449557) (lf 136905641107641)) (node (node (lf 954862087519248530) (lf 16107724912) (lf 954862087519248530) (lf 954862087519248530)) (lf 8120639541) (lf 1810525) (lf 3408175)) (node (lf 6862900449933387776138) (lf 56630687948871) (lf 1941733) (lf 3162467)) (node (lf 100616656707719) (lf 14027448523) (lf 139104396091565) (lf 138548129792016)))) (node (node (node (node (lf 1597579) (lf 113260167282716) (lf 1597579) (lf 1597579)) (lf 12416524425) (lf 132505178595533) (lf 1085497268139327664)) (node (node (lf 96216999387271) (lf 126455514972206) (lf 96216999387271) (lf 96216999387271)) (lf 133603213615283) (lf 972895731106496662) (lf 3129472)) (node (node (lf 100615985488019) (lf 126458199326806) (lf 100615985488019) (lf 100615985488019)) (lf 103916399648923) (lf 139103322218653) (lf 3408193)) (node (lf 1302559) (lf 14564270279) (lf 66527500754985) (lf 3506545))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (lf 129205167055019) (lf 50033618231379) (lf 68727329415253)) (node (node (lf 7674638247921714299016) (lf 136351656640566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443187381) (lf 136904298930391) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 128657893703776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1135011022027194524) (lf 1008926177661403294) (lf 3457359)) (node (lf 123705863905425) (lf 120410282221707) (lf 9150666052578913616040) (lf 3187075))) (node (node (node (lf 2885804043) (lf 12482723875) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 5973385299) (lf 9150688575524852891828)) (node (node (lf 12013756563) (lf 13826023502) (lf 12013756563) (lf 12013756563)) (lf 100617327796375) (lf 1558296054712647754) (lf 3359007)) (node (node (lf 87421711769739) (lf 138553901154406) (lf 87421711769739) (lf 87421711769739)) (lf 1679555) (lf 106993846205060452603936802) (lf 3473755)) (node (lf 1482925) (lf 14832771277) (lf 68727060930667) (lf 95667175669776))) (node (node (node (lf 112710479093899) (lf 16107462768) (lf 112710479093899) (lf 112710479093899)) (lf 132503030849705) (lf 16443416725) (lf 136904768684216)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974297) (lf 68725718605901) (lf 3522863)) (node (lf 8043618172539877081226) (lf 118210990497927) (lf 1612345848116297798) (lf 3408231)) (node (lf 127005875364007) (lf 936862535504150670) (lf 9298226494919463764140) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 15369207836) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 132506252353741) (lf 1666395641519685682)) (node (node (lf 7600770206283894702214) (lf 136351119769646) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 133602945163411) (lf 53332287348809) (lf 1056893)) (node (node (lf 7895918115861830975622) (lf 136353804124246) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366643761306) (lf 8265136760400524181660) (lf 3522881)) (node (lf 157232243359758) (lf 15638077641) (lf 132506789404873) (lf 3473779))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633859947400709554314) (lf 63228026183699) (lf 112434676557187076642734132)) (node (node (lf 1204243) (lf 113262180548666) (lf 1204243) (lf 1204243)) (lf 9002857885867424759956) (lf 136903762043033) (lf 3514795)) (node (node (lf 7969822190145161560200) (lf 138553498501216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 2621568) (lf 1585337444088905816) (lf 3342675)) (node (lf 417827) (lf 129207314768011) (lf 1630362445917470762) (lf 3416479))) (node (node (node (lf 11476770955) (lf 13825064995) (lf 11476770955) (lf 11476770955)) (lf 166029410222094) (lf 6241853525) (lf 66528306077785)) (node (node (lf 1220629) (lf 14631329882) (lf 1220629) (lf 1220629)) (lf 101167352037526) (lf 14832853203) (lf 3490079)) (node (node (lf 102814874558603) (lf 133057014022256) (lf 102814874558603) (lf 102814874558603)) (lf 1876169) (lf 8634112179769926238370) (lf 3318163)) (node (lf 1368103) (lf 15906480269) (lf 68727060930605) (lf 113259361976336))) (node (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (lf 797232803100295312) (lf 48934106488855) (lf 14020102025498824900700)) (node (node (lf 47830836371475) (lf 123159127523406) (lf 47830836371475) (lf 47830836371475)) (lf 136901614297241) (lf 53332555767837) (lf 3424567)) (node (lf 88521223397525) (lf 7896134315035445444742) (lf 128108608643271) (lf 3539303)) (node (lf 8486322024707362447522) (lf 44535523155985) (lf 13577380161132188991568) (lf 123155503644696)))) (node (node (node (node (lf 2617368583) (lf 136349911810076) (lf 2617368583) (lf 2617368583)) (lf 58827026554891) (lf 132505178546321) (lf 134706483585203)) (node (node (lf 1225023080250851336) (lf 113261912113206) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 8929061900174174208146) (lf 66526426882073) (lf 8657969249)) (node (node (lf 10330573028832560988168) (lf 15369715802) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 103916399599773) (lf 1843407) (lf 3227973)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 128108608430249) (lf 3342709))) (node (node (node (lf 92919001391241) (lf 128653464518686) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 133605361361107) (lf 139104664576213)) (node (node (lf 5570256915) (lf 12483076154) (lf 5570256915) (lf 5570256915)) (lf 31339772698647) (lf 136904298930377) (lf 3457297)) (node (node (lf 32437673631771) (lf 16242221170) (lf 32437673631771) (lf 32437673631771)) (lf 680003) (lf 15101305041) (lf 3473751)) (node (lf 1466531) (lf 1679437) (lf 130307900334251) (lf 3408255))) (node (node (node (lf 13624270987) (lf 14630469667) (lf 13624270987) (lf 13624270987)) (lf 792729753094504590) (lf 14832804051) (lf 13872528070710125068344)) (node (node (lf 86321931657363) (lf 1876163) (lf 86321931657363) (lf 86321931657363)) (lf 3825655849) (lf 121510733439131) (lf 3326245)) (node (node (lf 120407194820755) (lf 138554706460786) (lf 120407194820755) (lf 120407194820755)) (lf 1026937276964864194) (lf 893029) (lf 3473761)) (node (lf 56628540137479) (lf 1504246261309063238) (lf 139104127639757) (lf 126453501706256))) (node (node (node (lf 25840603750411) (lf 11677491246) (lf 25840603750411) (lf 25840603750411)) (lf 32439284441139) (lf 1540278906820018198) (lf 139104664527069)) (node (node (lf 47832447049751) (lf 128656685744206) (lf 47832447049751) (lf 47832447049751)) (lf 1116994424628740264) (lf 139103322218715) (lf 3359035)) (node (lf 103914654638229) (lf 1646665) (lf 127558852821158) (lf 3441003)) (node (lf 7046766631) (lf 62128917192783) (lf 132507057856721) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a4b1c3ff07bd 0x1ef43b64965872a 0x25a63de86ce92cf 0xce40ca896b8e1a) (w 0x24b42c3893492db 0x25c63de870c92df 0x6544b5c96b066d 0x1ff24bac14b12e7)) (q (w 0x25de4ac8931094a 0x2524bcc14b0329 0x1ae438b409580ba 0x1c524bdc3390e2f) (w 0x25f636b83390d6e 0x1c444bfc7a90f4d 0x1e263d487889303 0x26162fe89838f4e))) (q (q (w 0x22224c3c5550af9 0x12d41af498984aa 0x26363de86e49317 0x1e9c4c7c7a90eb9) (w 0x264e2c3865a9323 0x1a3a4cac9690eb1 0x266635b89978f8a 0x1a3a4cdc96b0331)) (q (w 0x1e8c4cec6bb0f76 0x26863de87a2933f 0x1eea4d1c9950a75 0x269634787590f7a) (w 0x259c3d149a78a76 0x259e2c389930ade 0x197a4d4c7bd0dfd 0x260419c49ab933e)))) (q (q (q (w 0x26b635a87729303 0x268c0ca49af8aea 0x26ce14b80149363 0xc124dac99f1325) (w 0x1a3c3df86b10e02 0x267e4cf865c936f 0x25924dcc2070b5d 0x1ef43c249bb8792)) (q (w 0x26fe3ac853a937b 0x1ae436c49c18d76 0x1f1c0a581971387 0x1c3419b49c58d1e) (w 0x1eec4e4c6bb138f 0x8bc13349cb8d1e 0x4e410a8316939b 0x1b944e7c19704aa))) (q (q (w 0x271a372c6bb0d9e 0x274612a89c7931a 0xc224e9c98d0f09 0x1e3436a49d58272) (w 0x40c16949d78dd6 0x276e07482d293b3 0x65a4eec40d0a75 0x87412a49df8296)) (q (w 0x278e413882b13c3 0x1fcc27681a51021 0x14e424c84a5120e 0xa6400a49e58a76) (w 0x1ebc3784299837e 0xa1e0e182870db6 0x194a378c2e30581 0xdb40fc49e7855e))))) (q (q (q (q (w 0x26f43b649e9806a 0x17c2e349bd8bee 0x9ac2ee89eb84c6 0x1c3419a49ed844a) (w 0xa6a4f8c6bb13df 0x90c34449f3854a 0x26a438649f5847e 0x27e6374825693ef)) (q (w 0xcc24fdc5d90c0d 0x1b3c4fec6bb0e1a 0x280625b866e93ff 0x1d6a501c6390c4d) (w 0x281629c87b50f6e 0x52503c5a10cd1 0x14e2504c8d310ba 0x1d8c3b04a0b934a))) (q (q (w 0x14e4507c715141b 0x284e3c6872e9423 0x1d6435d872907c5 0x285e34b8846942b) (w 0x6ac50cc6a3106d 0x1d8c3984a1b834a 0xcc250fc6ed143b 0x1acc37b4a2185b6)) (q (w 0x288e4ca85388def 0x1edc38741938326 0x289e19b8a258f6a 0x28a60aa81590029) (w 0x28ae0a981570029 0x1d64516c7bd0e91 0x28c635b8706945f 0x1b44519c7b70e01)))) (q (q (q (w 0x28c65188750946b 0x28de45e8323126d 0x24da51cc6a31179 0x6ac51dc6a30d2e) (w 0x28fe351891a947b 0x22d44288a291175 0x235c43080149483 0x56c0a9815710c3)) (q (w 0x28b43d94a419482 0x21e447880149487 0x219446d8014948b 0x22d4428801490cb) (w 0xd2c357872290a3 0x1f043474a478dbe 0x142c283835e9493 0x262e256898a9497))) (q (q (w 0x23ca526c7b50cf5 0x1ad43754a4f8a3e 0x5b4005816a94a3 0x5b6433801482d7) (w 0x57e0af81630029 0x1c340b1c7bd0de5 0x1c72529c2c510cf 0x29561a587450f62)) (q (w 0xb1452bc6b70df5 0x15a43434a598dae 0x1ea439e4a5b8ace 0x11f452fc6d314bb) (w 0x298e3de873894c3 0x46a532c6f70da5 0x26743864a678192 0x2274426801494d3)))))) (q (q (q (q (q (w 0x22764e38256909b 0x95c377c6b90ddd 0x11f452e872c94d7 0xb8c48b4a6d87c6) (w 0x140c1af4a6f9142 0x228424c88ae94e3 0x298c3ac4a73914a 0x29d629c847d14c7)) (q (w 0x1b5a53bc7b70f69 0x12dc3364a798d6e 0x29f610381d494f7 0x1c3435d86ff060d) (w 0x24d2540c33714ff 0xb4a541c8a505c6 0x1d8429c4a8585ee 0x21740ea46b78d6e))) (q (q (w 0x1c6c1a5485d921a 0x159c2b48688950f 0x251c43c81d49513 0x2a2e387833690f3) (w 0x1abe0e186af0dbd 0x11f436fc9c90e71 0x2a3631c866c9393 0x18f453e4a8f8986)) (q (w 0x6ec336866f0ad2 0xc54030831294fb 0x95c4c687589523 0x171a54ac5391527) (w 0x294c19d4a97845e 0x2a6652e847c8677 0x1bd61838a330de9 0x18e43124a9b858e)))) (q (q (q (w 0x2a7e2aa85c4953b 0x1d64550c7bd0e51 0x2a9620e8a4a9547 0x1cec553c7b70e95) (w 0x211c55288409553 0x1a744224aa59076 0x253c2ca895a9557 0x27f64fe8738955b)) (q (w 0xf8c557ca130da9 0x244c2ca890e9563 0x1a5434889349567 0x1a8c34e8934956b) (w 0x2ae63518908956f 0x66255dc9ad0e7d 0x2ac641388831562 0x1b5423e81991065))) (q (q (w 0x1bac35986b50e7a 0x29840cc46eb8dd2 0x2afe4138885157b 0x1cb20b5c16b00cd) (w 0x29b44184ac18f52 0x25f40cc4a6d9066 0x11f41f188f29587 0x1acc35a873d0e5e)) (q (w 0x29b40cc86d30daa 0x212c44080148d67 0x2b1650983e294db 0x216646788590029) (w 0x2b1e421854d107d 0x246a564c2a901cd 0x188a565c8150282 0x662566c5630ad2))))) (q (q (q (q (w 0x181a567c25713ae 0x6ec0fc4ad18bd2 0x2b4e103860c83f3 0x182c30483970b59) (w 0x1b5c3b187c495ab 0x15942b4866a8f8b 0x40c14982d295af 0xe541cc860c8527)) (q (w 0x2b6e35a878a95b3 0x2b764428499112d 0x205449b84f31235 0x8fc12585c695bf) (w 0x1dee3de877a95c3 0x22f2571c21d0611 0x1ac45264ae5862a 0x274e4e985f8949b))) (q (q (w 0x1c0c573c7a90f29 0x2bae104827695d3 0xcd20fbc20303ed 0x1982512c67b144a) (w 0x159c2f74aed8f46 0xa9415683148bdf 0x2bc611e81d495df 0x1b6c579c7af0d49)) (q (w 0x197a57ac1c30002 0x1ecc33d4af7894a 0x1e4a57dc6bb15f3 0x1edc3b74afd8f6e) (w 0x18642ba87938f26 0x2c061cd804695ff 0x1a9635386a50001 0x1bca353c62b0cf1)))) (q (q (q (w 0x8f411c4b0393e2 0x2c1e3db86e6960b 0x2c0c1614b098e02 0xb8417187fe9617) (w 0x27de4fb8308961b 0xd7a587c2e310f5 0x1ae43844b118822 0x2c4e17189028d73)) (q (w 0x2bda58ac54b0b85 0x7742ba4af785ca 0x7042b18558962f 0x2c6635a86f88ab3) (w 0x9f414283191179 0x17402f85ca9637 0x2c7e1718338963b 0x1712576c58715d9))) (q (q (w 0x18ac30a4b218bb2 0x1e2c35a87129647 0x1ac438083068d6b 0x1c062ec86868d63) (w 0x23b2592c713066d 0x14045384b2785c6 0x274e4e9825494e3 0x1a2a433c8670585)) (q (w 0x1e02594c4e70c56 0x2cb63828b2b8f1a 0x2cbe34682b30d0d 0x2cc611f824504c5) (w 0xc1a58ccb190ee5 0x8742dc4b33850a 0x16e45968308966b 0x1edc3be4b2d843a))))))) (q (q (q (q (q (q (w 0x1bd637a82c0966f 0x17b259cc4610891 0x1ea43bf4b3b8c06 0x1e5630985b50f2a) (w 0x1df259ec5970c0d 0x11ac346477d960e 0x1c6c3d78734960f 0x2cfe2e785fa8e6b)) (q (w 0xd7a5a0c7a90ee1 0x26843944b4388ca 0x182c10685ac9343 0x12fc1af4b458c0e) (w 0x2d260e48300968f 0x19425a5c45f06bd 0x2d36334866f055e 0xb125a7c27d0631))) (q (q (w 0x19ba5a8c5731632 0xa9417e4b538b0a 0x19b410885aa96ab 0x7d42bf4b578cd2) (w 0x2d6e528825496b3 0x2d76169820303f1 0x1ecc33e4b5f85b2 0x2bcc38d46bb8d76)) (q (w 0x2bd2579c34b0002 0x194a13fc27f0506 0x5257ac6830566 0x10741af41c5838a) (w 0x2d8e2a5862496c3 0xc625b2c29505b1 0x291c0e14b67852a 0x2da62338686948f)))) (q (q (q (w 0xdda2abc5630aad 0x269429b4b6b871e 0x2dbe3b1878e96db 0xab4114820303a9) (w 0xc5418c82d305b2 0x11ac3114b71852a 0x2dd627f868a96e7 0x2dde2d384b30cd1)) (q (w 0x2de633482110cd9 0x21ec44b8b0f1615 0x21ec03c87d096f7 0x2dfe345889896fb) (w 0x2e0608881130029 0x6544cac9950a6d 0x2e1607881949707 0xb4a5c3c2950c51))) (q (q (w 0x1edc368428b8516 0xc1c51a81969713 0x24c425789589717 0x1efa5c6c6a30d3a) (w 0x1a3c2678b8f954e 0x2e4e34a84eb1723 0x2e561d183a715e5 0x2e5e1cb838d0b01)) (q (w 0xc225ccc5550c45 0x2e6e09f8b85146a 0x2e761618a650331 0x1a1c156824b03a9) (w 0xcd25cfc66d16f2 0x187c3274ba18d2e 0x1a744d54ba38556 0x2e9e350868e974b))))) (q (q (q (q (w 0x1aee26786bb0e91 0x188c2c2862b0cb5 0x173c2da4ba98afa 0x2eb62ca860c9757) (w 0x11f4531ca630a75 0x2e265c4874a975f 0x2ec60a584d312f2 0x2ece21a842f15e5)) (q (w 0x15d42b7858b03c1 0x2ed63c68b248b17 0x1b842c58bb78ee6 0x3f400086ab0eae) (w 0x11fc07b83a706ce 0xf8c00f85891766 0x1dc439785750ade 0x1f0c3d4878d0e7a))) (q (q (w 0xe8c1d383670f82 0x130425d835e9773 0x2ef617683389777 0x2d825a3c4b9168d) (w 0x5042694b61882e 0x1e343a74bbf874a 0xd7a3c0c7811783 0x2f0e56c86090bd2)) (q (w 0x2f1615582b30625 0x1ec20089a3032d 0x2f1e09f81949347 0x2e14078849b14c1) (w 0x2c401280489793 0x13ac2694025816a 0x28be51785368093 0x1f140cb4bcb89a2)))) (q (q (q (w 0x2f3604387c58d1e 0x1d4430987630f31 0x26664cc8750979f 0x27c634789f10f75) (w 0x18925e8cb6f0ec1 0x10242fb4bd3852a 0x13ac33e4bd58b12 0x183434085f097af)) (q (w 0xa6c0e48201062e 0x194a5ecc2ab03ea 0x7543378bdb8bc2 0xaac5ec81e90592) (w 0x111c2bf86230c52 0x2dac1aa8391071a 0x2f662aa85c506ee 0x7545eec5dd0b5d))) (q (q (w 0x2f725efc6430c76 0xa3416481d50cda 0x2f7c311862508ba 0x13525eec20706be) (w 0x17dc0a5878b1782 0x22245b883ff10fa 0x14ac28e848b104e 0x2234425842d088e)) (q (w 0x7525e0c8871102 0x188c31482ab17b6 0x224c44b86991782 0x2f741aa85970b36) (w 0x160c2c2820703ea 0x2204446884b0afa 0xcd25e0c5cd0aaa 0x52c43e8b71161e)))))) (q (q (q (q (q (w 0x1ef438787490092 0x19dc3da87b30f6e 0x225c44c869b09d6 0xd7c315863b0c7e) (w 0x123441386231112 0x14ac244851d06da 0x220c4438bc117b2 0xedc1d880630b9a)) (q (w 0x172c2e283a1076a 0x1554440888d1096 0x190c14d43b18016 0xec431186290466) (w 0xed6005884b0aaa 0x3bc24784ad0fd5 0x1bec16143b781d2 0x1b14313876304fa))) (q (q (w 0xb94247811f08ce 0xedc3f58115094a 0x189a362c87b104e 0x190c5bd8bc184fa) (w 0xffc44985dd03aa 0x2dee32a888d1096 0x190c033806d03a9 0x2f6631486270b7e)) (q (w 0x2c3c5ec827d1615 0x1dc03d87cf007e 0x266c43d888d1096 0xe4441800b0d8a) (w 0xed41bc8827076e 0x2224297887b1102 0x1ef4361811e8d8b 0x3cc08fc47d0e72)))) (q (q (q (w 0xe443d87eb05ca 0x68a361c52b110a 0xf7a5edc089034e 0x2dea5eec53b1546) (w 0x1f3c01f8bdb01d2 0x195456e8bdd0802 0x223c295888506ce 0xb0c52b874096f7)) (q (w 0x3a4587827d08fa 0x22401f8bdb17b2 0x221443d888d1096 0x2dec3614a578a56) (w 0x14ac4428add06ce 0xed444788890d8a 0x47a361c6551106 0xe43f5849f05ca))) (q (q (w 0x8ac033411f81fe 0x15240ea80a10146 0x6bc098846d01ca 0x1cba050c4bb007e) (w 0x1ec1f280a3976a 0xd9c08f80a10f9e 0x1474413811b110a 0x223442586c30a42)) (q (w 0x220c1da888f0016 0xa94313411f90f6 0x83c17fc2ff055e 0x201a08fc655023e) (w 0x1d64035853709da 0x1ec3de80670f9e 0xb0c5ce86f300ee 0x188c31385bf04fa))))) (q (q (q (q (w 0x123c444849108ce 0x2f02361c0ef0a3a 0x197c16186f38c56 0x1ef43b187a30df6) (w 0x127c23e87390e82 0x3bc361888506ce 0x223c0058827022a 0x21ec3f582e5076a)) (q (w 0x16fc0528066822b 0x188c0d187cf0c1a 0x1dc1f884011126 0xf7c4b1862b0b0a) (w 0x1cb457b866107ca 0x1cf43de87a90f46 0x127c079847d0e72 0x221408c888906ce))) (q (q (w 0xb9408a852b0a42 0xed4447800b0fd6 0x1b240b940a590f6 0x13b40ca86cf0f7a) (w 0x35c07188070282 0x201c0a0896c81af 0x4dc0d48b0f0233 0x180c21140d781ae)) (q (w 0x2e72361c0ab015a 0x11ac03b862704fa 0xd6403581850d86 0xb6c09081270232) (w 0x35e444887b01ae 0x10041f08aaf0331 0x123c06b87cf00f6 0x14741db84ad1112)))) (q (q (q (w 0x65208cc87b1106 0xfc40a083df155e 0x11b40718549100e 0xf92090c4bb025e) (w 0x1f3c03d8199155e 0x3fc1b38121035e 0x464442852f0236 0x223c43d800b104e)) (q (w 0xde444380a5023e 0x4664418881076a 0x2f6c3e7840117b9 0x14da08fc5211112) (w 0x224c2ec889909d6 0x1ea43ac872d12c6 0x11f439c873d0f7a 0xd9c56e811f01d2))) (q (q (w 0x14ac29088851112 0x22041bc80a50232 0x221c44183b5111e 0x2f5c44c40a58caa) (w 0x19842c388930bb2 0x1ce43de87a30f66 0xd9c24f80f308fa 0x14ac29088851112)) (q (w 0x17343f5811505ca 0x45643d83b5111e 0x46628e852b0d89 0x1f3c08fc07b1335) (w 0x123c1db811901ae 0x14ac28e84ad104e 0xde4443811510f6 0x35e4418881076a)))))))) (q (q (q (q (q (q (q (w 0x28601f82ff0141 0xfc4201860d1125 0x84c1058ab10233 0x2843e7804700f6) (w 0x209c441888d1096 0x48653282c28143 0x50413e8127832a 0x38c23788070c4e)) (q (w 0x4be09a812f05b6 0x2b0a17fc5d91131 0x6bc3e78b0f00f6 0x3fc25d80a1025e) (w 0x2c413852f0236 0x221c08a887b0caa 0x22141b3888106f2 0xed4447888301ae))) (q (q (w 0x1d8c3c78bd48143 0xe2c30687251126 0x16341fc82130416 0x2f6c5ca8425008e) (w 0x21fc07480f90202 0x11341ac888b1092 0x1484444888306ce 0x10045d740398072)) (q (w 0x173401c8a570f9e 0x221c08a80a510f6 0x22141b3888106f2 0x2b741da888f1106) (w 0x35c05085211112 0x1d6429b40398caa 0x1ce440387bd09da 0x3a4361847d00d6)))) (q (q (q (w 0xd9c0d38bdb0112 0x22629088891106 0x4be2b789c10ed9 0x16343ab87690aa6) (w 0x4040008b950d56 0x2ebc200836701f2 0xe404487cf0802 0x284290888915ba)) (q (w 0x45406b888506ce 0x212443f8655014a 0xd642d886111116 0x223c43d804b089a) (w 0x22041da83791106 0x12ac2474039910e 0x2862ee81d48113 0x19b45bc8b57054a))) (q (q (w 0x19ac16d82c2814b 0x1bec3ba856f0b0a 0x35e23e87410ec6 0x1faa080c27d10f6) (w 0xd9c08084bd01e6 0x29424884ab110a 0x18ec31186270a96 0x223c43d888d1096)) (q (w 0x45617f88928203 0x14da17fc6990d22 0x3fc23e873d131e 0x209c273836715ba) (w 0x149c27288851112 0xbfc01c85230a36 0x223c4418101112e 0xfba01cc87b076a))))) (q (q (q (q (w 0x2ebc55f83f100ee 0x222429488850a5a 0x270c5c241018a3e 0x201c29d81410eca) (w 0x19c1f7806b07e2 0x221c2948885011a 0x209c28f88890a4a 0x13ac08a438b8a5a)) (q (w 0x1f3c4d2853713ba 0x124425e87eb0716 0x188c31385bf014a 0x221c446884b0c76) (w 0x11b628f88890a4a 0x1d842c38b6f0bed 0xfc420a853b1126 0x2224447808d07de))) (q (q (w 0x297c0cc46c38a3e 0x2ecc03b86c588f6 0x1b261f8840707de 0xdac36187cf134e) (w 0x212443f810106ca 0x223c02585cd1116 0x147c4448525110e 0x2214296882701fe)) (q (w 0x11b444b8add0a52 0x11b628f88890a52 0x45634f86950229 0x147c1bd888908da) (w 0x21ec44080390a52 0x12444d34039876a 0x212c31d8627014a 0x2b744d8446d911a)))) (q (q (q (w 0x3fc28f888908da 0x14a4442852d104e 0x22241f7811507e2 0x2204294851f06f6) (w 0x16c09c83b510f6 0x29431346cf8072 0x17da392c63b0956 0xedc4b9496d87fe)) (q (w 0x35a4c7c52b104e 0x124425e87eb01e6 0x18ec313827d014a 0x21ec447888d1096) (w 0x201c2768b6c81af 0x2706293814f110e 0x3fc4eeca610329 0x2b7409c89c1104e))) (q (q (w 0x3fc4b949c1910a 0x2224290882714af 0x22141b380d71382 0x152c09c887b131e) (w 0xde401c80610b96 0x223c36788831102 0xd9c06b498f876a 0xbfc44b8725110a)) (q (w 0x152c3678883131e 0x223c01c80610b96 0xe6446884b076a 0x35e31d8b990e49) (w 0x1dc403806b00cd 0x268c0cb84ed0f9e 0x52c4b585bf16da 0x2dc4233887d0c46)))))) (q (q (q (q (q (w 0x209c446884b091e 0x222429188870a56 0x19e29488830a3a 0x19a035c23316cd) (w 0x654074848f0922 0x25ac413887d0296 0x148c443852b00d6 0x14a401c888106f2)) (q (w 0xed62cc857e80cf 0x18fc0ea85f103d2 0xec4311822b0c86 0xd64446884b0aaa) (w 0x1b3e1fc853a8457 0x1c8c3de834b0eb2 0x2db438587bb09d2 0x3ac00086ad0d1e))) (q (q (w 0x124425687eb01da 0x212443f80e9091e 0x14ac413844d1116 0x148c44385291106) (w 0x209c4b9851d1112 0xde403381390a56 0x8ac02588810a52 0xdac36440678072)) (q (w 0x26c43e780eb86ca 0x1fac078838b1792 0x16fc0528491097a 0x21fc31d86230c4e) (w 0x2234445884b1092 0x1494443888f0096 0x147c444852d104e 0x1d64205853a81db)))) (q (q (q (w 0x1eec27487bd0696 0x1c2c391868f16da 0x3f407b80010d5a 0xdae445884910fe) (w 0xdac08080eb1361 0x212443f86c30f9e 0x223c02585cd1116 0x209c0a5851f1112)) (q (w 0x3ae29288870a5a 0x52c076889715ba 0x147c44388271112 0x221422685250a5a) (w 0x224a076c06b10fa 0x1d642ec853b07fe 0x1eec27587bd1132 0x221c080c68f16da))) (q (q (w 0x119444484e506d7 0x189c0528491168e 0xd64446884b0c76 0x22041bd80ed1106) (w 0xe2e01c822b00ce 0x2db2205c1011105 0x221c27284ad89ce 0x102e56e840b0d93)) (q (w 0x15bc2ba858f03c1 0x1d5c3b486e10aa6 0x3f407b80010d56 0x1ea436c8771032a) (w 0x52c3e387c10e32 0x148444388270d1e 0x21fc20588890a36 0x16c4308888b1092))))) (q (q (q (q (w 0x220c1b3887d0096 0x7e2392c897110a 0x154c2b7498f8402 0xf1426949c18ed2) (w 0x29865d98b9507be 0x1ac076838b0e49 0x19c440837b0572 0x1ae01c822b111e)) (q (w 0x12f43f580f11361 0x18ec31380a50922 0x209c09c888d1096 0xa54075887c81db) (w 0x13ac33b862b0c4e 0x17643b188990f72 0x1b0c29d842b0ec2 0x221c22683590b9a))) (q (q (w 0xfc428f88890a4a 0xfc4076889715ba 0x14b428f83ef1112 0x209a075c05b110a) (w 0x404443815f1792 0x2d1c25e88890fd6 0x18ec31380a50922 0xd64440888d1096)) (q (w 0x8ac44783670272 0x15bc0ff81e081db 0x1d043b187750aea 0x1b8439b843b08f2) (w 0x1aac35687570e16 0x21fc07e80f70002 0x14bc26589dd1092 0xd9c09c804b104e)))) (q (q (q (w 0x2e520afc8851106 0x11f426980210b1a 0x1ce43a485750ade 0x10d43b187bd0eea) (w 0x14dc5e587610eb2 0x53c443880709da 0x14c456e815f0a4e 0x4e4445884910fe)) (q (w 0x225c442888306ce 0x18fc570832e829f 0xa5431383130c86 0x1d5c370415f9456) (w 0x40ff81e10d56 0x3f407b85750ade 0x1b5c3d489790ee2 0x265c34787630f82))) (q (q (w 0x221c413815f10fa 0x53c444851b0a42 0x2204425884910fe 0xae4025844d0c22) (w 0xd9c03085cb0a96 0x8ac44788851106 0x1ac075888301da 0x2204033888506f6)) (q (w 0x2222025c0390456 0x189c0528b47022a 0x19e17f88970c76 0x212c01c822b0096) (w 0xe61ac8881111a 0x201a025ca270cf1 0xbfc025406b8316 0x18ec31f88971132))))))) (q (q (q (q (q (q (w 0xe42de86230c56 0x1dc4cd40398b9a 0x209c23683f107de 0xd645a388890a5a) (w 0x12f43f580f31102 0x188c2aa8627014a 0x223406b88850c76 0xd9c4e4404b9096)) (q (w 0x1fac079804b1106 0x223c1bd8491097a 0x189c4428555014a 0x223431d80d70c46) (w 0xc62025c84b1102 0x3ae14c86290b7e 0x25e40ca887d0272 0xde444383b712d6))) (q (q (w 0x14ac2948523104e 0x25d2076c8810072 0x221c413811581fe 0x53e44285250a5a) (w 0x29820afc1010d91 0x11fc0408085093a 0x1cf4397819b08fa 0x1ea43c686d90e96)) (q (w 0x1f043e187190f6e 0x3fc0a587c70f7e 0x148444388270d1e 0xd9c20588890a36) (w 0x3ac43e814f1106 0x1134445884910fe 0x212c4408015016e 0x3ae442888f112e)))) (q (q (q (w 0x1ed43db875b0a6d 0x2b74115c4eb0cee 0x149428f88871112 0x289c33b438b8b9a) (w 0x2db2205c4eb076f 0x28a421dc80709f6 0x212c56e840b110e 0x13bc5d9446d9102)) (q (w 0x204042849d0cee 0x66c23e847f0f66 0x1eec36b87410f7a 0x3fc4cb868f0ec6) (w 0x146c2908887104e 0x220c1b3846d1112 0x18ac31f88990716 0x3ac09c80cf0c4e))) (q (q (w 0x21fc44780ed110a 0x542e6888b1092 0x225c42588810072 0x90c11a404b8096) (w 0x3ae31485cb0532 0x2204446884b00cd 0xde4247406786b2 0x18321c5c5291702)) (q (w 0x16141f882d1131e 0x196c29a82db1126 0x1e943ad865f1326 0x13ac33b87b50f6e) (w 0x55421d446d911e 0x2b74236888709ca 0x1d0423e443b912e 0x265c3f58763093e))))) (q (q (q (q (w 0xa5c06a80e90206 0x3564258881002a 0xd9c06a80c916bd 0x10ec444851f1106) (w 0x225c44c838b110a 0x18ec31f846f08d6 0xa5c313862b08ce 0x223c033804b10f6)) (q (w 0x542e680eb0aaa 0x12e42588810072 0x52c33b8a430091 0x221c413888909d6) (w 0x356292852d0a3e 0x1f0456e80ff1531 0x3b444283670d1e 0x5414b887b111e))) (q (q (w 0x146c44488831096 0x3541dc8527104e 0x21f431d889705fe 0x18fc44c86290532) (w 0xe842de86230c56 0xd6402588810b9a 0x81c5ef40eb8072 0x148c1bb857d0b06)) (q (w 0xbfc06a83b901d6 0xa6444b889910fa 0x18a4315863b0c7e 0x12c1d085bd0c46) (w 0x2204446884b0072 0x21f201cc3590b9a 0x201a025c82712ea 0x13b444c80d58646)))) (q (q (q (w 0x3ae2758b7f09d6 0x3c402589a50a6e 0x14942968887104e 0x220c080888881db) (w 0x209c09c8bc88717 0xe2c443852709ca 0x221444183671112 0x119444487eb01da)) (q (w 0x2942488b47097a 0x18ec06b8627110a 0xd64440888d1096 0xb6c5d240d7911e) (w 0x2b840ea81e705a2 0x189c189862b0c86 0x212c5c382950b7e 0x102c44c40ed911a))) (q (q (w 0xb5a1c5c62b0c7e 0x2db2205c1e705e6 0x178444c843b89d6 0x3c43f5840b03aa) (w 0x2234425804b01d2 0xe2c313828d104e 0x12e44385cd01da 0x2db4075c4e701d5)) (q (w 0x21ec0a7887d0716 0x221c4448add0096 0x1494296851f110a 0x12e44b85cd0a52) (w 0x1ec21180af0f9d 0x65c2ee8249049a 0xa340a5896b03aa 0x102c5b282d910fa)))))) (q (q (q (q (q (w 0x1fac0148035005e 0xdac24884a5091e 0x2204446884b1702 0x220c01c800306b2) (w 0x148c443852b104e 0x1d2076c51d1112 0x9d405780b30352 0x224c3e785dd03aa)) (q (w 0x14e41f883ff0802 0x223442580eb051e 0x27cc07281328167 0x1d8c3b080b30536) (w 0xbc1c58627132e 0x1fac085848f0052 0x3b40808491094a 0x148c28e88871112))) (q (q (w 0xc1ac85cd1096 0x2ce4418039000a 0xfcc072c7230695 0x2e5437183df0e16) (w 0x10d42c7858d03c2 0x1cbc23c856f0aea 0x1ea43c6873d0ee2 0x188c3e087c30a96)) (q (w 0x212443f838b0d1e 0x221c1b3844d1116 0x220c44280170b9a 0x2b840ad832e81d7) (w 0xc4c18c86430c7e 0x2e1c14a85bf0c4e 0x17740f381d481db 0xb6c44980e905ae)))) (q (q (q (w 0x1cf432f899308fa 0x1f043de87a90f46 0x18ac321868f0f76 0x632080c88d1096) (w 0x6a40ea8ae1049a 0x1f3c084840b01c6 0x136c5e489a30fd6 0x212c0af813902ce)) (q (w 0x209c0028003111a 0x404313828d0a4e 0xd9c43d80eb01da 0x220a075c883110a) (w 0x3fc4e440ed86d6 0x3b42938827029f 0xd9c44b8add01d6 0x282075c883110a))) (q (q (w 0x161c3f588930816 0x11f42b780e901e2 0xa343d4873d0ee2 0x188c31387c10a96) (w 0x223442581010d1e 0x19e444c40ed904e 0x57e2e6862b0c7e 0x7542c385dd1125)) (q (w 0x189c2a5828d0ade 0x1ecc3b8815f0c46 0x1eec3e087bd0f52 0x1fac084840b0d1e) (w 0x223442580ed093e 0x934284807481db 0x6bc01e80ad0a92 0xfc403b807b0f9e))))) (q (q (q (q (w 0x1fac5ca83df07ca 0x124424e849f086a 0x1cc43a0847d08fe 0x21ec07f89970ec6) (w 0x1484443882701da 0xd9c07588890a36 0x12c44180b3110a 0x212443f80d7112e)) (q (w 0xc22683591116 0x5e4478039002e 0xee428f838b1111 0x12e1ac8881110e) (w 0x188c31d8101112d 0x1e8c587865e80eb 0x3fc23e87390f7a 0xd9c56e807510f6))) (q (q (w 0x22144448883104e 0x148c28d85250a4e 0x18ac31d88970096 0x223c00b85bd0c46) (w 0x5e01c80030b9a 0x7542f881eb0769 0x15f401a857e8097 0x18fc02581c917be)) (q (w 0xd642aa86230c86 0x1d4033801680eb 0x5e446884b0072 0x161c01ccbb70add) (w 0x2d5a03ac89300cf 0x19b2050cb790142 0x1dc0cc40ad93e6 0x1d603a888e8167)))) (q (q (q (w 0x19a206bc9bd0add 0x3fc4cd40eb8bfe 0x161c1ff80d681db 0x57e3b187408203) (w 0x17e20b3c2330531 0x2c11a41e18f0a 0x1ae43e341eb8536 0x17da1b5c68f0616)) (q (w 0x1c5c5d0438b9306 0x1c6437e43b58eca 0x3cc1728b0a88db 0x13be152866c85cb) (w 0x163e23e878d0e7d 0x1b0e2fb8bd10a69 0x8d2364c9810cc1 0x2d1c44446d78622))) (q (q (w 0x22344498b570d3e 0x124433746e39102 0x14da391c5850dfb 0xffc29c47258922) (w 0x1cde1ff85fa8e63 0x1ed43db87bf174d 0x188c3adc62b0cee 0x2d5a3d2c8990d26)) (q (w 0x1ef43ac888d0e4a 0x782392c68f0f76 0x1ef439288970b0e 0x223c449868f0f76) (w 0x17dc5da878a8f6b 0x1e9430e87b48f73 0x226427588930d26 0x14a41bd83ee8f4b))))))))) (q (q (q (q (q (q (q (q (w 0x176c2e687a486f7 0x220400b835f0bbe 0x18ac1db47a5911a 0x173427587a50c4e) (w 0x22642ed88930d26 0x220400b835f0bbe 0x59c11a47a5911a 0xc40fc47b580ba)) (q (w 0x260e16882d31303 0x19dc0ca84cd08fd 0x1ea43d986d90e7a 0x1f1c3e087bd0e32) (w 0x133607f868f0f76 0x26c643e814b06d5 0x854266887b052a 0x209c31185cb0c56))) (q (q (w 0x3c44e449bd84fa 0x2d5c24884c30fd6 0x225a4e4c827111a 0x152c30e89c900ce) (w 0x223c4498693137a 0x12442c7877280cf 0x75c53e80e90aea 0x75417a82d105a6)) (q (w 0x72c4c0458f8c7a 0x279c32982d105a6 0x152c266887b0b1e 0x19c31386290c56) (w 0x220c413888506ce 0x222428f85210a3a 0xf342e6884b0f4a 0x226444986930bc6)))) (q (q (q (w 0xd7c2ed888f0bbe 0x19e4468881002e 0x18a42e580610dad 0x1f045a0856e8daf) (w 0x19ac3b9c68f0b0a 0x13240a7887b05ee 0x223430e8b570922 0x221441388930d26)) (q (w 0x35a3d2c54b111e 0xbec33789818b0a 0x53c248849b0fd6 0x18f42c781d510f6) (w 0x40444b87a50c4e 0xd9c1ff86d70a96 0x22144448883104e 0x148c28d85250a4e))) (q (q (w 0x212c033888709ca 0x178c1e983cd0b9a 0x177c44c88930d26 0x5c1af85db111e) (w 0x1b0a033c88d1102 0x59c0f546d787fe 0x15f42bf803503d2 0xaac0ea86530b3a)) (q (w 0x155431186290b96 0xf342ef85e300ce 0x2234425801706be 0x124429a40179102) (w 0x1e343af853880cf 0x14ea0f5c5f70f16 0x17dc3c5878d0ebe 0xffc53184788f17))))) (q (q (q (q (w 0x19bc2a989808f4b 0x7543ab82fb0ed2 0x1fac1a5863d0e42 0x125c24d849316ae) (w 0x26f607f81949303 0x2d5a4e4c6a70c49 0x28a61af8b4708c2 0xd2c3b387af0e35)) (q (w 0x15bc1fd86310aa6 0x1e8c3ba85f71326 0x1d043de87630f0a 0xd9c2c384790e72) (w 0x1aee1d086ba9457 0x2d5c44b858703d5 0x13ac50286770c56 0xd7c1ff85df1132))) (q (q (w 0x10f42408883110e 0x220444685290a46 0x1a7c44780170b9a 0x18ac5ab41eb9126) (w 0x2db433b849115ba 0x1a3c3dd87bd0f66 0x2234292888709d6 0x7ac449869f0b9a)) (q (w 0x2b72502c5df1132 0xd9c3d284911302 0x178c502888307fe 0x212c424887f077e) (w 0x16c4308888d1116 0x223c00b842d0b9a 0x7ac44288930d3e 0x224c34f843a9303)))) (q (q (q (w 0x1c843ab879c940b 0x1014151834b0c6a 0x2f542fb865b0cc2 0x161c34f87850f46) (w 0x225c56e8a05133a 0x1174230888716ae 0x26041af844d087e 0x222c43f869f03d6)) (q (w 0x17343088881111a 0x7ae449888f002e 0x152c151c5870add 0x12445ab8625112e) (w 0x1dc433c84790c56 0x1ef43d487b30e7a 0x34c34787bb0f82 0xd642ef84471132))) (q (q (w 0x10b42e68881111a 0xd9c28d8893002e 0x1474442851f1106 0x260644781eb1112) (w 0xfd439e87890bed 0x161c1b38a2b08f2 0x15240d787ce87eb 0x147c44183f10232)) (q (w 0x1ca41d083de8233 0x1e142a587bd0b96 0x1fac08c85f701ae 0x92412183f5093e) (w 0x212443f86730be2 0x17342d8888d1116 0x221428f888306ce 0x35e44985870a3a)))))) (q (q (q (q (q (w 0x75c13c820905ad 0x1db41ef85730232 0x17e43c287bd0e52 0x3fc3f58b9510f6) (w 0x127c07480fd01ee 0x1b7c23c847f093a 0x161c06b88990bc2 0x117422f88970b52)) (q (w 0x26041af8a29089a 0x2234445884910fe 0x10b42e686111102 0x146c4438893002e) (w 0x220c1b38521104e 0x222428e88850a3e 0x28a206bc88f03d6 0x1a4c44b88990bbe))) (q (q (w 0x7ac44480d705fe 0x5c440888d1126 0x1fac24d8b6c81af 0x212c33680a105f2) (w 0x10f4442846108ba 0x221c2ec889909d6 0x35c2ed835f087e 0x28600b888d1102)) (q (w 0x28408ccadd16d9 0x226421f888709d6 0x176c1af843d0bb2 0x5c446888101ae) (w 0x18942a580388143 0x29633480a50b0a 0x13520f5c6df08f1 0x3dc5ca83e50322)))) (q (q (q (w 0x1cf4397847f01fa 0x1edc3d4878d0e96 0x3de3df87c10f86 0x225c0f5849d0d1e) (w 0x220c4138367014a 0x284444851f0a42 0x222c425884910fe 0x118422e844d085a)) (q (w 0x10f4442843f110e 0x220406b85db06be 0x1a5c4478017111a 0x28606b85d91132) (w 0x16742bf82030cdd 0xd7c2f181d4814b 0x19b406bc4610c7a 0x172a07ec555014a))) (q (q (w 0x161436b41eb846a 0x1224294857d1106 0x117c5cf868a87eb 0x177c31c835f08ba) (w 0x90c35d85ca8b53 0x1b5e38f834a8d77 0x226427585cd0eb5 0x223444080170b52)) (q (w 0x18ac115471f9096 0x5c2d488990b9a 0x8ae425888d1102 0x172c1d08a2f099d) (w 0x111c1ac85f10486 0x8ac31280d307ea 0x2842aa842d0b9a 0x226427584cb1126))))) (q (q (q (q (w 0x223444080170b52 0x1aec0ea422b9096 0x29407e8625054a 0x13ac11584910e3e) (w 0x2842aa842d0b9a 0x5c2d488991126 0x8ae425888d1102 0x18942be859d01ad)) (q (w 0x155400280d306ee 0xee400183b087eb 0xd642f882430b96 0x147c28e83f5088e) (w 0x1554265822b1112 0x220400b85a90142 0x1aa115c84b111a 0x13ec31282a9054e))) (q (q (w 0x167436180d703aa 0x1e941b0857d0b0a 0x2842aa842d0b9a 0x220400b85a91132) (w 0x1ae1ff884b111a 0x3f43f582f903a9 0x1ac248849b014a 0x222444185e307ae)) (q (w 0x146c292888506be 0x138c221843f09ae 0x2234425822b110e 0x2842aa80171102) (w 0xd41bb406b9126 0x161406bc57d0afe 0x15f44dc858281fb 0x34c4e488988457)))) (q (q (q (w 0x22341af84470bbe 0x155400b85cd1102 0xc221d8c4cb0142 0x59c10a887d0296) (w 0xfb41b888270b96 0xfb62aa88810a5a 0x35c1ff85850bed 0x118431283ed1106)) (q (w 0x1e143d987070762 0x1ce43a087bd0ec6 0x12244428add08f2 0x5c21685cd1102) (w 0x1ac11583611126 0xec644680a10aaa 0x2b7429287a51105 0xec44438443110a))) (q (q (w 0xd844498017085a 0x2842aa806b0456 0x122400b43b1911a 0x1a2c186829a87db) (w 0xee402586250b96 0x111c1ac846108be 0xcc0e581c905ae 0x81c1088003000a)) (q (w 0x147c06b83770b5e 0x220442584cb07da 0x1554035822b002e 0xec4444888d0142) (w 0x1ae28d88868097 0x12e1d888890096 0x7aa1d8c5950cd1 0x7d42c141eb8772))))))) (q (q (q (q (q (q (w 0xa3c0f5800306ee 0x35c2cc81d5051a 0x13ac08c41eb8aaa 0xec40f5851f1112) (w 0x117423088870c4a 0x22641af843f087a 0x12c2ec85dd0bb6 0x5c440888d1096)) (q (w 0x19a2025c0a10aaa 0x16545a3835f08c2 0x1a5444988890bb6 0x225c2d488990d26) (w 0x212c050804b05fe 0x5e00b8881111a 0x171a025c6390d0d 0x52c18540a18742))) (q (q (w 0x7ae17b82d68233 0x2db217fc4eb1415 0x2d5c27383ed8922 0xbfc44c86390096) (w 0x2224441888707fe 0x5c28e85290a46 0x12a1fac893111a 0x1a7c44c88891496)) (q (w 0x1226440888d0d26 0x2ecc5ca80f908fd 0x1da42a9857503be 0xe9c1a587210eae) (w 0x14d44b184970926 0x1d6439e87710e5e 0x1f0c3de87a90f1a 0xffc1b387bb0f82)))) (q (q (q (w 0x7c2ba40f9974e 0x1da437085530b16 0x124c1a587210eae 0x1cbc29a83e3092e) (w 0x1ea43c687590ee2 0x1eec3e087c30f7a 0xd9c445884910fe 0x1d5c4e0401f87fe)) (q (w 0x2ecc35585890b17 0xe9c21a801d0002 0x258c1f1847908fa 0x1ef43ba87290e72) (w 0x14d43b087590ec6 0x16aa2c4c3ff06ce 0x6b43e745a9840e 0x18f414686268d77))) (q (q (w 0x2d5c31586768d87 0x53c2b784910bea 0x1dc43dd87bd0f66 0x1b8634787c10f52) (w 0x1b841b080b307dd 0x1f1c1f887190db2 0x223407f868f05fe 0x2ce275888f1126)) (q (w 0x2d5c33582f70991 0x16142fa86770c56 0xb6407481988dc3 0x2440468015052e) (w 0xd840eb83ef00ee 0x1dc4370856f0ae2 0x1ea43e787b30db2 0xfc420687bd0e32))))) (q (q (q (q (w 0xbfc3dd87c70f82 0x223c449884b0d1e 0x2224059887b09d6 0x152c4468881110a) (w 0x147c1d588270b86 0x2234440835f0a5a 0x23600b88930912 0x212443f80f910f5)) (q (w 0x16a416b40b39116 0x2cc17b81070cde 0x1624248849b0fd6 0x21fc444852f09d6) (w 0x223c446888b1092 0x220c26588851126 0x3e62a5856e8167 0xe845ca85c3070e))) (q (q (w 0x1b861f183df010a 0x154c2b785f50999 0xd2c39087570ed2 0x10d421786e107f6) (w 0x1cf43b8872f08fe 0x2d5c3d4878d0c56 0x1a3c24887c10f86 0xd9c2d880ff029e)) (q (w 0x11f407887ea899b 0x134a370c4910986 0xe8443e871f8296 0xf7a3adc5c3170e) (w 0x152c2b785f51772 0x212443f86770eb6 0x1ecc43d83671116 0x1edc3a587bb0f7a)))) (q (q (q (w 0x1f043d487710f7e 0x17d63e1878d0e5e 0xfc420186bb0a91 0xe8458a8bb88d77) (w 0x13cc40386bb07be 0x2d5c31585f509ce 0x1e3439e872f0dc2 0x1a3c3e087c30f52)) (q (w 0x2cc2908827099a 0x21fc046888306ce 0x16c4308888b1092 0x2234440835f077e) (w 0x224c24483f5110a 0xea2046c88f002e 0x258c1f1872700a2 0x1e3438d872f0f5e))) (q (q (w 0x125c24987c30696 0x21fc1ff814f0d1e 0x5c24485b11116 0x2ce44783671126) (w 0xa54114858f0c4d 0x1c244ea84e48753 0x1f1c00f871909ce 0x21ec1d4887d0d1e)) (q (w 0x152c10a83670166 0x170c2e38883104e 0xeb429285271112 0x212c04688870a36) (w 0xd7c1df85b10c22 0xfd4442888d1102 0x223c00b88930912 0xc02e837a803f)))))) (q (q (q (q (q (w 0xc342c482351106 0x12442e388871112 0xf3c538850b15c2 0x189c5ab84e70796) (w 0x226431c804b0d12 0x12241fa8885003e 0x222c425884910fe 0x223c00b85b10c22)) (q (w 0x2234440835f077e 0x1c841a5401f9126 0x1d8c3c785fc811b 0x1a6429a80b38ec2) (w 0x188a1d4c3ff0b0e 0x15bc31583f58a96 0x1ea43d187711326 0x1a643dd87c10f7a))) (q (q (w 0xaac32944cd8b0e 0x196a2c4c6230c52 0x152c311862b130a 0xffc44785870d32) (w 0x1a64097458f9126 0x224c1ff888f0b0e 0x1b8634c89be8beb 0x220c1b3858f0be9)) (q (w 0x1a643c285fc8b1f 0x264432d47098b0e 0x1eec34c868e8e37 0x224c1ff87090f7a) (w 0x14a44448883111e 0x2db2393c8970a3a 0x1d2e44b84eb0d32 0x189c4fa80910f69)))) (q (q (q (w 0x103431583ef0f9e 0x1e8c370899307e2 0x1eec26687bd06c2 0x171c34c88811096) (w 0x163c34c83ab0d1e 0x223c56e874b1132 0x1c9c44288971126 0x1a64266868e8123)) (q (w 0x1da42a98038899b 0x12541a587210eae 0x220c1b384cd093a 0x21fc04888890a3e) (w 0x16c4308888b1092 0x225c2c38699077e 0x1c9c442888f1126 0x2234440835f003e))) (q (q (w 0x1ef43844091802e 0xd9c1ff856f0eda 0x22242e188830a96 0x221c28d83ad0a4a) (w 0x161c39388850122 0x5c449801f112e 0x2234440835f111e 0x15d40ff8592803f)) (q (w 0x105c5a240918ade 0x181c2d181d483ff 0xf2c1e782a715c2 0x18e402586270d12) (w 0x2b624880ac892b 0x189c147829116da 0x8f40ea863d0d86 0x171c303860b0b46))))) (q (q (q (q (w 0x13ac34a83ab081e 0xd7c00f84951132 0x212c44680171102 0x3a436c8198893b) (w 0x1a545b644cd8e32 0x7c24a889909d6 0x223400b888106be 0x2a8c29c458f9096)) (q (w 0x164e200807b07c2 0x9cc2e387cf0742 0x182c2d181d5047a 0x1b86446884b0c0e) (w 0x1b8431e84ef0c4d 0x163c24882ff07e2 0x13ac34a852b104e 0xd7c00f84951132))) (q (q (w 0x212c44680171102 0x1c82277c49d1106 0x181c1a585850b16 0x11e41f883f9085e) (w 0x1d6439e87710a6a 0x1eec3e087bd0f52 0x212443f868f06ce 0xefc2d886111116)) (q (w 0x226444484eb0d2a 0x5c440835f092a 0x162e442884b111a 0x1de42a98bb70121) (w 0xd2c39087570ed2 0xd9c2c584970926 0x127444184ef110a 0x212443f88890d2a)))) (q (q (q (w 0x223c2d886111116 0x226432a85f3077e 0x22041af801f092a 0x246425888d002e) (w 0x188c2e2863d15e1 0x1ea43b8856f0a96 0x168c34b868f0f82 0x181c30583670b0a)) (q (w 0x147c20b88851106 0x125444c80910a3a 0xd7c44780171096 0x24600f888d1102) (w 0x124e44b869b05fd 0x52c0a080d510f9 0x226434687c501ab 0x14ac413807b0926))) (q (q (w 0x2e52249c8970d36 0x16340108435085e 0x15bc2ba83df08f2 0x1ef43ba87290e72) (w 0x29d43b087590ec6 0x861b3869b0a6a 0x2ebc16d89db161d 0x1a1c315861d174a)) (q (w 0xd9c01084eb1132 0x1a6c249888515ba 0x170c44487cf0a96 0x2d841e7841b1106) (w 0x2d141f8840f0792 0x212443f8091112e 0xd7c44780171116 0x24600f888d1102)))))))) (q (q (q (q (q (q (w 0x65a217c7730c0d 0x124e397878d0daa 0x4e424bc07b07c6 0xf3c20d84e50f9e) (w 0xd9c34a842f07e2 0x22144448883104e 0x148c28d85250a4e 0x223442584951132)) (q (w 0x10be1d685c30a96 0x14ea24ac7350695 0xd9c3e7807b142a 0xfc420d84990d36) (w 0x22144448883104e 0x146c2928527168a 0x221c21788970a46 0x22341af801f0122))) (q (q (w 0x7e44780171102 0xbfa048c7630ea1 0x13ac370842f87e2 0x22244468b57002e) (w 0xa9429588270a3a 0x18ec31384ab0cda 0x12762948883003e 0xc07483790111)) (q (w 0x21f41d083b91762 0x1a24273832115c2 0xd6400b88810096 0x14ac41385290996) (w 0x189c33682a503aa 0x7c31d84ab16f2 0x1272044c88d1096 0x222404488990d2a)))) (q (q (q (w 0x18ec39240898a3a 0xa44056449d89d6 0x7545b686c3051e 0x181c30585a3047a) (w 0x223442582ff07e2 0x19a056c4eb0c4e 0x1614303866907e2 0x1ea43ac87710ade)) (q (w 0x11cc3dd87c10f7a 0x13ac3478b9316da 0x127405685c70742 0x18ec311854b002e) (w 0x223c0448885003e 0x16141b3803880cf 0x2d1c28f86691106 0x220444680671112))) (q (q (w 0x18ec311854b06b2 0x223c0448885003e 0xcd44b887488073 0x21f41d0814509a6) (w 0x75416d832115c2 0xa9c5bc866d100e 0x1a2427384650a22 0x212c01c88990096)) (q (w 0x18ec3138017111a 0x1a8c4444039803e 0x2264025850700cf 0x3c45d740898d2e) (w 0xffc24884bd0fd6 0xd9c446889316ae 0x16142b740ad911e 0xfc43b186070eea))))) (q (q (q (q (w 0x3c423e8baf0e82 0xa4624884bd0fd6 0x19a2239c0ff0585 0xd9c05682910ee6) (w 0x22144448883104e 0x148c28d85250a4e 0x152c0448039110e 0x223c00b863b0c46)) (q (w 0x26d44494039803e 0x26844c94089911e 0xed429b40ad92c6 0x170c03283b88523) (w 0x1d7429b43b58b8a 0xa8c449449d89d6 0x19d44b342a3911e 0x4061b383a90202))) (q (q (w 0x1a1a1d4cac10ee1 0x162e31f84ef8a0e 0x1a4434d88991112 0x1cbc03d83e28b1b) (w 0x10843c683f10f9e 0x1a3c03a87c3168a 0x16344468521104e 0x152c2fa458f912e)) (q (w 0x17d644783670c46 0x139c27586871131 0x222c424887f0042 0x18242c2812e8043) (w 0x3fc43d412f911e 0x9cc0ea8baf051a 0x149c413812f04ea 0xfc42128021110e)))) (q (q (q (w 0x222456e85f5168a 0x212c44183670b1e 0x16344478359111a 0x152c3138885112e) (w 0x12b434340218c46 0x2b742c6843b1132 0x149428f88871112 0x7c01c88970042)) (q (w 0xd9c03a4021802e 0xf8a03ac88f1106 0xfc43e7807b0146 0x152c03a8b450842) (w 0x220c1da882706ce 0x223428d851f0a42 0x1d644788971102 0x2b42a583a10b85))) (q (q (w 0x2f72056c3670202 0x752080c5c30742 0x152c097827504e6 0x2d141f884250202) (w 0x220c1b380ad1126 0x2b74447888d1096 0x18fc44c80751112 0x2214010862b0c86)) (q (w 0x7c1ac88970b1a 0x2c3a056c039002e 0x8f40ea820105a2 0x196c16d85850c12) (w 0x18743b187ab0cbe 0x14d42e385c30ec2 0x2245a283f107ce 0x2b4292888709d6)))))) (q (w 0x226403a888915ba 0x8431586430c7e 0xd64446884b110a 0x7c01c88970b1a) (w 0x21802e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(11,8966185102140568354862),(15,601709891971054325554528763950),(16,601709891971063332753783504942),(18,515043509127709532471063355532),(28,616567590478666623642055852078),(36,12765709902292852490266),(37,1139547611231781084),(51,123156980310062),(53,123706735804462),(70,14831632641409805779010),(72,3514715),(74,6420237140058287759494),(80,129758144053323),(81,2744448),(82,1121523315976634537),(89,1589841044790116432),(106,76471531743561523539468315),(107,70126220951341723301773506),(114,15052993570294320398402),(117,9187577559523492823249),(118,576508584750473230),(123,4270728833587115936677123642818670044981248031),(124,1612413468148555846),(126,69823804974949734934921321),(138,4722776358268451610655),(140,11584965138294637936671),(143,576504185093275665),(144,1292563883072307222),(147,2066283061724846440470),(167,4722762847470307696671),(175,3514711),(177,3383607),(179,73450914385104509913620614),(181,4422065477593258662771390460035211),(182,1031430977094762630),(201,316941969902744219708584804366),(226,873791246241448070),(240,1855553422805008488),(245,1121496923670519958),(251,8486335539904693723298),(252,1035923583082487942),(255,614091105974079553822371979464),(277,74962256293719262832951494),(319,16616688732438838669006218255830958086),(323,2312442299146564760273899059691538),(325,828762948898046099),(328,4722929486155555209272),(329,842274297670213779),(332,8965991420966902775942),(337,886437612163795121346842247214),(370,4722911466257004249113),(383,576529478290464848),(413,576491542320300054),(437,576493191252230170),(445,569515289851756770775348134022),(453,13909421554458960920656),(468,2941263),(472,1121530463808970968),(474,71335294344911141176180930),(475,576529479565672540),(502,119305602343004),(506,134156727763043),(517,824251650810232967),(535,941322699254014043),(566,3547447),(569,11437373169657520209951),(580,616567590515424984004679311406),(585,184170278240270),(586,12507342888122402275394),(587,2951834874649078087697),(590,15495841551394313822296),(614,238054401105934),(631,1139544861982859477),(683,1053968771877191842),(684,133056343859394),(708,76171477315282266889027794),(709,1139544312227045589),(710,73450951364153900071329838),(713,38689205310393034637303825),(724,8855486620552901755047),(759,1135037413930401964),(850,14351864145614343323654),(851,1711502557166149740),(855,15089887040847405711394),(856,229252134223898),(857,529900602323420399103912361998),(858,3023169),(859,1932114615396434000),(860,3547451),(861,4564086919727325845963982852710446),(865,1121529911972389045),(866,3247018815222519611406),(868,576527279736946744),(871,12987084341976047935561),(875,14536484736230452953154),(879,2809984),(881,5050924178592472799132960043311150),(882,15237857384421526855694),(885,91584026753888832006045710),(887,3547439),(888,1396182408629731366),(889,133604756594739),(890,2176968032516785356826),(891,3449143),(894,136904768421977),(896,1139544862318485724),(907,3547457),(909,13023977843319485825112),(911,12765561280205473407007),(913,136901546549337),(920,12987084350772745044047),(923,13577380161132188934223),(957,3383659),(958,2973999),(960,2974043),(965,38689795678274732820201552),(969,3039591),(970,35063092006408789468790858),(988,576522881959002192),(994,70370824765454),(1062,819735405792378934),(1064,837749804301860922),(1068,927821796849270862),(1070,963869287847886934),(1072,981864992377716826),(1074,1008886590141939808),(1075,1445686270402904086),(1084,1135006073687965820),(1102,70371898605582),(1201,12322934001327489499206),(1202,8412692695292954902722),(1204,3383583),(1205,2351232),(1206,111225898279994892219064399),(1207,9150621011627119288416),(1209,70370824765462),(1210,576510784042164246),(1211,9150666047626010296409),(1212,1288079525166702614),(1213,29059186744),(1214,19261292600),(1215,3449209),(1217,8486331036855090659496),(1219,1094503917638443206),(1220,11142842322501054578702),(1221,8412692696941886718105),(1222,3383599),(1223,1035925232752582790),(1226,1292603468309823576),(1227,3506304),(1228,2842752),(1229,70370824732686),(1230,3383424),(1231,576527280542384184),(1233,38689205292378633242099729),(1234,2891904),(1235,70375254458448),(1236,3383611),(1237,576527280542253112),(1238,3481959),(1239,1914086473058533414),(1240,460566287610091036558187905055),(1241,73449401702546470641680518),(1242,4722911482203815600216),(1243,70372704010282),(1245,8412692695292954894530),(1246,1288077325875011610),(1249,3547423),(1250,576510784042164238),(1251,2482304),(1253,128),(1254,1058448728514674830),(1255,91284451765294201991061518),(1256,70371898638350),(1257,38689795678274729464381454),(1259,2482463),(1260,828762948696744083),(1261,101167352135703),(1262,3247018808625449877526),(1263,1288079525166702606),(1264,1360145915297783822),(1265,91280762353413126405472270),(1266,7139947987025988332146401410293840),(1267,9298276040562678857913),(1268,64987179291715944014209186),(1269,8707921645472109117579),(1270,1085496714558021771),(1271,27649900600),(1272,1048632),(1273,6863022061418588684434),(1274,139104596893867),(1275,176475576025114),(1276,230900596260878),(1277,1139543212648366288),(1278,2809912),(1279,2351160),(1280,1121523864993988761),(1281,1139547611231568050),(1283,1121530463808848073),(1284,963850593868234838),(1285,70375254491216),(1286,3514721),(1287,2892097),(1288,1445725855640420432),(1289,3481935),(1291,138549069357086),(1292,123155906568222),(1293,725165861938143262),(1294,3514703),(1295,2744623),(1296,2621625),(1297,1292603468309823568),(1298,576529479565541432),(1299,3121280),(1302,3383643),(1303,1562819445952053336),(1304,2842939),(1305,3416379),(1306,2580767),(1307,8264992611671437213754),(1308,123157785616442),(1309,16913268865),(1310,1134995627320746113),(1311,123159933100122),(1312,707150362641645626),(1314,1134987379708313724),(1315,2028448957264014187371642338213922),(1316,3440768),(1317,9335079445721964413122),(1318,1878071421747232860),(1319,123709420126286),(1320,3481903),(1321,1445686270402805782),(1322,12728703817006916894786),(1323,576508584750473242),(1324,1292563883072208918),(1325,16980418780),(1326,3449175),(1327,2810143),(1331,7896026205551691227270),(1332,2629760),(1333,238047421841422),(1334,783706608773414958),(1335,1117010367546572857),(1336,9335079443522806939842),(1337,9150593984536427307062),(1339,3416445),(1340,3514655),(1341,1121530462063755417),(1342,9187573042176412975271),(1343,176475576090650),(1344,70372704010266),(1345,1117015865104793657),(1346,1121496924475826326),(1347,14315123807345938333762),(1348,16980418748),(1349,3408000),(1350,1139547611231617208),(1351,9335174031210012147865),(1352,103366643826827),(1353,194066956730382),(1354,38689205310393582581235726),(1355,1062978718233223343),(1357,2176963526167573512214),(1358,1139547611231699122),(1359,1094504467595583658),(1360,3383631),(1362,557139818541567639974551879710),(1363,3416411),(1364,2842967),(1365,136350046101534),(1366,9298280537558256320614),(1367,2744607),(1369,9187528005075795230806),(1370,136354475286653),(1371,16644833409),(1372,123159664664662),(1373,2941271),(1374,3247018808625449844750),(1377,576491540709556238),(1378,1914073827399745550),(1379,8929278060856559296542),(1380,954861537763434642),(1381,8265123215508995563547),(1382,16309330130),(1383,211690075287896078),(1384,1085495067505434797),(1385,1085481871218122919),(1386,74962293209726508034556072),(1387,16711983288),(1388,132505715417264),(1389,3481969),(1390,9150548926544216793134),(1391,9298167939323382202461),(1392,129206173802669),(1393,1414189110826229786),(1394,8264988119618695200826),(1395,3449203),(1396,3039547),(1397,833263249520951440),(1398,124524082331787358871683128),(1399,102816753819802),(1401,2028448957264014187361744988487686),(1402,9150688567827801735357),(1403,113643749955257345163845657),(1404,1855553423610380380),(1405,1851049823983009884),(1406,3416435),(1407,34760417784597621097512998),(1408,977373487780929670),(1409,20871905336),(1410,8633913993345017069706),(1411,1139545411738575036),(1412,2580783),(1413,576491542320398358),(1414,136349642858551),(1415,819750797813686318),(1416,72846193301957053192437954),(1417,1117005962520502327),(1419,13208332681418425950255),(1420,2941239),(1421,67706118485021866007650355),(1422,129207784038539),(1423,175930451370039),(1424,1139543212648317098),(1425,1666466560019808306),(1426,3473536),(1427,136352528539703),(1428,139100838338653),(1429,3481963),(1430,3984978645767281827866),(1431,139104060407989),(1432,103915594293390),(1433,1414193508872806426),(1434,13355929156954310008879),(1435,3416427),(1436,9039994584889409683602),(1437,71637488915328902368731308),(1438,1085497268072218825),(1439,13577380167729594327120),(1440,3449191),(1441,8412710712439907877058),(1442,74962293209726508034818248),(1443,9187505493132019597506),(1444,1116994424494465176),(1445,8412710709141372993730),(1446,76171514204269013838266580),(1447,102815746965555),(1448,31435871654542306642804758),(1449,136903694680169),(1450,833265998635532440),(1451,75264635363109006095352008),(1452,574474002033247264505718915206),(1453,233649375363086),(1454,69519986937908557633470598),(1455,8486326530506415587462),(1456,8892357587952331268290),(1457,134156727500899),(1458,1094477526070509718),(1460,1139540462862541013),(1461,8006850811573256601734),(1462,70375254491224),(1465,1094498969097773266),(1466,1139544861244612796),(1467,1121530462063894697),(1468,136905573990569),(1470,6715398548333900587023),(1473,38689205310397979553906710),(1474,1288077324264357913),(1475,1094498968359362743),(1476,2842911),(1477,265739867886141454),(1478,1080983222009995376),(1479,3137883),(1480,576511335945879626),(1482,16617195854583186365523349078393634822),(1483,127007620407462),(1485,3209999204295301636121),(1486,2066283061724846407694),(1488,21475860536),(1489,9150688567827197747379),(1490,66528238829624),(1492,7626787719655925731148701004406872),(1493,13356005721448725102666),(1494,1121528813870252208),(1496,3394610777814538117142),(1497,16617195862012035563948733504382124038),(1499,2941056),(1501,8412728726838417309849),(1502,175930451370009),(1503,104576031414278396255133725),(1505,596757225045783636285458874541),(1506,134702725243050),(1507,1288061931101593622),(1510,576504186167091226),(1511,1562812850090295378),(1512,3023201),(1513,1099011914909311159)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1093446,get4 s1093446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1093446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d644983ff05fd 0x6541b080e9091d 0x1c643ba86d90546 0x14e43b087650ec6) (w 0x1a1c06a84e708ca 0xffc03a88990d12 0x282a044c58d1126 0xbfc44c868709ce)) (q (w 0x22340448b4507e2 0x22641388970b1a 0x226403a842f1689 0xed42a580890c7e) (w 0x148c4448883110e 0x8428e852b0a52 0xd6401c88970b1a 0x5c440888d003e))) (q (q (w 0x1a3c5c784d0803f 0x292c3434021828a 0x1d61b383de8073 0x2d62044c51b0771) (w 0x8d414b81c90b5e 0x2b61b88299002a 0x406186823f0469 0x147c03288810111)) (q (w 0x8a44d8408986b2 0x35c413859d03aa 0x1a342c4851d0a42 0xeb41e583ab110e) (w 0x2204446808906be 0x188c155827d042a 0x18a42e180650202 0x5c00f8a9f0aaa)))) (q (q (q (w 0x161432d412f9096 0x225c44080d715ba 0x1ef43d18523085f 0x220c1dc89630e52) (w 0xd8444983a11102 0x8ac056888d0456 0x194440888d1096 0x182c1f8853a815b)) (q (w 0x7543d4823d0eba 0x2b7421785990f4e 0x22341dc852301ae 0x212c03282ab1102) (w 0x22241ac863b015a 0x2b631486230c56 0x2c3a217cafb0dfd 0x2ea432f83711366))) (q (q (w 0x2b7424e87a90f4e 0x18ac31488811096 0x221c29488970c46 0x18ec44c80ad0766) (w 0x188c54f80650c7e 0x7c00b85550b86 0xc12056c12f1112 0x754114887d085e)) (q (w 0x854446884b0b3a 0xdc6155827d0c56 0x54052829703e9 0x15fc06b8035090a) (w 0x162427583710afa 0x404311868d1132 0x212c54f862900ca 0xeac1e5812f1112))))) (q (q (q (q (w 0x2b41af83ad110e 0x15542e1888d1102 0x181a056c01f002e 0x1a4c449812f8b2a) (w 0xf2434688990b12 0x2234044835f0796 0x18a403281011102 0x18e444c40899096)) (q (w 0x222434d8695112e 0x188c2e180ad0112 0x5c00f8555153e 0x134457d8748803f) (w 0x2b603d81968113 0xce2080c36107c5 0xc4168437185c2 0x1a6444b43b385a6))) (q (q (w 0x1ec3e7442f8912 0x188428f83b48877 0x122600f8881002e 0x1dc423c83870add) (w 0x3dc3e087a90e7a 0x220c41383670d1e 0x18942a5851f0a42 0xd7c22684610912)) (q (w 0x2234445884910fe 0x221400f842d1102 0x156207bc887111e 0x31456443878692) (w 0x12260e08556818b 0x7d214fc1bf053d 0xd1c22341f58376 0x12762b4864e888f)))) (q (q (q (w 0x156a256c5690ca1 0xd0c1be45578382 0xdd61a1837486fb 0xa721bbc34306ed) (w 0xd1c225429d837e 0x8d60de82348897 0x8da11cc1bd0471 0xd141dc4237837a)) (q (w 0x11261a384488773 0xde20fdc1bb03f5 0x15a432643798686 0xa6e0df829a8ab3) (w 0x194a2adc56913cd 0x159c2f6458d8ad2 0xeee1a283ba8b1f 0x26ea1dec3450779))) (q (q (w 0x15942d545ed868a 0x16be2b285ae8b57 0x16b22f8c5670be1 0x6fc4f945ad8aca) (w 0x7de0dd81f68beb 0x2c12321c3471671 0xd0c5b5464d837a 0x19462b48ba28c9f)) (q (w 0x2e32329c46b15e9 0x6ec4f446758d42 0x18d62b086348db3 0x18da370c6a30a75) (w 0xcfc21c45618ac2 0x15460dc85508873 0x154a2a7c1b90a9d 0x1a6c57b41b98372)))))) (q (q (q (q (q (w 0x18de2b38b3a8aa7 0x2a92205c1090815 0x6dc14346ff905e 0xa1e19e8b94836f) (w 0x2eca384c6a316d9 0x1a5c4e54719867e 0x1aae35580008e43 0x2356c6ad0001)) (q (w 0x1b6c0e140018d52 0x70e36e81c28d53 0x1a3a1a5c71d0695 0x1edc365468f8f8e) (w 0x1afe3c686be8d97 0x1d9a366c7630d99 0x1ec41a546db8f5e 0x63d080008697))) (q (q (w 0x1af236bc7a10dad 0x1d5c35546bd8f06 0x2363ab808c8d57 0x52356c70b0d59) (w 0x70400a41bb8376 0x6f60de80148383 0x520dfc1bf0029 0x209400a41c7838e)) (q (w 0x1c2e43480148dbb 0x5238ec8710029 0x201400a472590de 0x1ca643a80148e4f) (w 0x52397c86b0029 0x1c0ea40158f9a 0x3600681d4800f 0x752008c01103a9)))) (q (q (q (w 0xd042a841d590aa 0x153e1a0854e8aa3 0x15420dcc3410371 0x15742a743418aba) (w 0x6e62ae81b88a9f 0x12220b6c8df02d9 0x158c2ab45518692 0x157623086508aaf)) (q (w 0x702328c5690ca5 0x237c0ea41c18692 0x18de1e8863683ab 0x1c2a329c82f0db9) (w 0x23a438e46dd91c2 0x1c7647387248e17 0x1ca2392c80d0e4d 0x238c397472791da))) (q (q (w 0x563ea80148e53 0xbfa397c69b13c9 0x2aec2b742ff8d2a 0x10fc34b80f68d2b) (w 0x118401c8899087a 0x220400b801f06be 0x7fc15140f7911a 0x12442c28669112e)) (q (w 0x29745a084790ade 0x2234312854b1492 0x7c07b842d002e 0x1a5c44c41ff911e) (w 0x11fc0c883e48547 0x2974509819189aa 0x2a2c5248b25154e 0x186c2e183a10e6b))))) (q (q (q (q (w 0x221c216801703fe 0x111c0698521104e 0xd9c00f80f706b2 0x1474442851f1106) (w 0x18f400841ff911e 0x152c2e28625047a 0x11fc39f89ad0ade 0x7e416c887b01fe)) (q (w 0x2d143038585041a 0x10bc44984170c16 0x334069836703fe 0x111c4418827000a) (w 0x147428f8521110a 0x7c2168017111a 0x146c07b8359111e 0x7fe34e889681ef))) (q (q (w 0xabc346823f0021 0x7d416986650ab6 0xddc3128583040e 0x111c00280cd01a6) (w 0x35c1dc83590796 0x19428e851f0a36 0x3dc2aa8a9f0b86 0x22344408017003e)) (q (w 0x1d61d28074803f 0x17d207bcaa70e55 0x2b6c2fc42cb8596 0xbe017837886ef) (w 0x1ce60068007037d 0x1cf63f582ed1741 0x182a3a0c3a51721 0x2ef43f5474987a6)))) (q (q (q (w 0x1d4638b83368e97 0x2d7a3abca770cf1 0xcba3adc005019a 0x8fc11b432f847e) (w 0x3443aec319062a 0x267457c47618016 0x2efc5c48b848ec7 0xa8a3b3c7eb0282)) (q (w 0x2e240cb476d8c72 0x105c21788928ee3 0x1ac4368442f87a2 0x1dce0a089bc8d63) (w 0x224c3bcc5e51689 0x1e2622f8b728f07 0x1e3631284610c51 0x225c3e781af0e79))) (q (q (w 0xfc403d85491132 0xf94233863f0c76 0x1c34509862300ea 0x1cd44ce8b25085a) (w 0xd9c1d288270f12 0x14345df88068e7b 0x209c28f888309ce 0x1e3e28d88870a42)) (q (w 0x1faa3d0c761088d 0x3c40eb889703d6 0x15cc32d887b01d2 0xe0c1c2814f08fa) (w 0x18ac04080850e32 0x57c311807507ca 0x10b43d18a13135a 0x1cd44ce8b25132e))))))) (q (q (q (q (q (q (w 0x223439e835f077e 0x220424488491116 0xd9c1d28521104e 0x1474442851f1106) (w 0x224428d8887111e 0x1a4444b4385803e 0x1cf631f863b1132 0x226427785e70e71)) (q (w 0x2de433682a50d2e 0x117434e88970dc6 0x1e3439e86230882 0x2204244888d06be) (w 0x1622220c385003e 0x223432a86990f06 0x124c1f246e386b2 0x1b8c3b688968f07))) (q (q (w 0x7c44084890c46 0xe161c28441085e 0x52c23f8aa909a9 0x1d8443d887d01fe) (w 0x10b422380d30eb6 0xd9c2208359070a 0x220c4138887074a 0x147c290851b110a)) (q (w 0x7c448888f0a3a 0x183412485ee870b 0x2cac59244418c0e 0x22444498bab0dc7) (w 0x1a2c125858e8eb7 0x1d5c3c3476d89de 0xf7c1b0822a8eaf 0x265c3ad8a1d0a96)))) (q (q (q (w 0x18ec1d84787911a 0x2efc3c08baa8f4b 0x14243c488070a96 0x1ee23d3c3a509ce) (w 0x1e1c31d86690b0a 0x1e1e44888930b9e 0x201c0d784f30ecd 0x100c35d85490f9e)) (q (w 0x224c3d3878707e2 0x2204446835f070a 0x1484413851d110a 0x221c28f8883074a) (w 0x1d9e00f88910a36 0x201c3c3c999177d 0x1e9e41384e70a12 0x108421dc43b07c1))) (q (q (w 0x13cc5df47a987e2 0x201c0d5874a8f57 0x1c343d485490f56 0x265c4ce8aa7143a) (w 0x1e9444b87a71516 0x22341af83850ece 0xe9429088271102 0x146c443851f1106)) (q (w 0xfd23a5c01f1122 0x13542da83f5885a 0x2a2c5538b370ecf 0x1a2c27780d50b9a) (w 0x1d2c44c8a4b0c7e 0x209c440888d06be 0x147c44183a50a42 0x7c448851b110e))))) (q (q (q (q (w 0x21f40a583068e97 0xb94519887b052a 0x1fac44b827d1516 0x12ec5a384670c4e) (w 0x209c443874b08ba 0x1474290851b110a 0xb96446888106be 0x1e1a25dc9990f1d)) (q (w 0x152c07e474b89e6 0x2cdc3c28bab0bee 0x3f62e7872b1542 0x1f3c20c81ad0a91) (w 0x1aec07e83e100f6 0x220425d874b100e 0x209c28e82e5070a 0x147c44183a50a42))) (q (q (w 0x111a07ec01f1122 0x12ec44840cd819a 0x1f3c078811e8977 0x201c0d581ad0fd6) (w 0x105c25d85490e96 0x220c41380fd1126 0x147428f8521110a 0x3f600f889105ca)) (q (w 0xf8208fc0d3088d 0xd8439a40a38146 0x152c2c4822b085a 0x2214339888d0eb6) (w 0x1aaa25dc891074a 0x2145c28769028e 0x266c53c83410102 0x212443f89970eb6)))) (q (q (q (w 0x1fac0788891074a 0x220c41384bb0986 0x147428f8521110a 0xd641c2856b0c22) (w 0x20607e801f05ca 0x21630385850d91 0x34008800714d9 0x9f42168626828f)) (q (w 0x12ee0eb85808683 0x198416283610b0a 0x21ec58780ff029e 0x16ec10a8bc48bef) (w 0x1624313854b0b1a 0x1aee26582950f42 0x197c15082eb036d 0x10d4313862b0b1a))) (q (q (w 0x135413e8219085a 0x21f40a583070612 0x1bdc2fb82b90d76 0x28cc5538b370f46) (w 0x225c545899d1492 0x2244308888b111a 0x16d20dbc8850ce6 0x35c2e6854b0dc6)) (q (w 0xe940db85950c0e 0x147c2908883104e 0x124404084170a3a 0xd641c2888101fa) (w 0x20600f889105ca 0x2d9416981e90601 0x100c24983e081fb 0x1dec3b341b780f6)))))) (q (q (q (q (q (w 0x1a0419a870d145a 0x4e426a44358b9a 0xfc420c843a8927 0x16360a08b848877) (w 0x152c0e185d10b69 0x164422880d7011a 0x135417582e70b0a 0x3544d5865b09a6)) (q (w 0x220401c868d0c56 0x212443f888b111a 0x209c28583bf070a 0x2cdc5538897074a) (w 0x14744ce87a31516 0xb9404088990a42 0x7c448851f1106 0x135423a819485cf))) (q (q (w 0x221434682e701aa 0x224c53c8a8b154e 0x226428e89970a16 0x7c44883a50102) (w 0x147c4418521104e 0x16140f042e785ca 0x17342da854b01ae 0xe14440889305ce)) (q (w 0x14745458b37133a 0x220c00f8891074a 0x8340a341e18a3e 0x182c3038641048a) (w 0x7842f280390d1a 0x22044cb8a1d0876 0xe94413850b111a 0x1484448851f1106)))) (q (q (q (w 0x7c17280811132 0xb9e13e8b6283c3 0x130c3f5896b1709 0xf4428e88850a92) (w 0x209c31c868b01aa 0x142c0f0804b0a42 0xbae040889905ca 0x151433682db0869)) (q (w 0x12c34580d505d6 0x209c1d281e10c72 0x142c28f85211106 0x7c44880811132) (w 0x2cdc2da408185ca 0x78607f8ac281ab 0xb42035c08100d5 0x1e9444b40818402))) (q (q (w 0x226434986911126 0x1e92172c4650a0e 0x224c44b82eb8972 0x7fa21ac6930d22) (w 0xb9400f876d05d6 0xd7c21a88990e7a 0xe140358881111a 0xb96350806a803f)) (q (w 0x165430385e50545 0x1a7444b82e51126 0x1ac00f842f070a 0x1ae21b8286803f) (w 0x19da151c0f7099d 0x293436842e58b9a 0x35606a872a885f 0x15bc26780910ee9))))) (q (q (q (q (w 0x2e8221ac3a506ce 0x514044443b94d2 0x49e14281268113 0x17c2228c0e912e5) (w 0x6ea2c8c5cb0486 0x9f44ed45d1805a 0x152c31586128bef 0x16d4595873e8cb7)) (q (w 0xe941b3854d08f2 0x13cc044465f8866 0x175c2ea8a468113 0x19de17689aa8bab) (w 0xcd2348c7211131 0x1b2638686bb85b6 0x1822371c6450d0d 0x13cc268472b8bba))) (q (q (w 0xacc34644f38282 0x1cf6159849c8e6b 0x1a323a5cbcf099d 0x14ea39ec6870e7a) (w 0x51a3adc715141a 0x125421c4147911a 0x1444289835e8873 0x265c5068730892b)) (q (w 0x1da62328b688ecf 0x1db61b685970af9 0x13423bdc2ab0629 0x15543b6478f885a) (w 0xe441c686068f43 0x182c1cb86088f47 0x1e9e2aa85c28f4b 0x1ea631f843d0c45)))) (q (q (q (w 0xeea3d5c6410c49 0x1d5427e43bb879a 0x10b431144fd8dae 0x176c1d685c28daf) (w 0x1ebe50785368eab 0x25ec3b247b1866a 0x160c1c8857e8f6b 0x1ee627d85368f6f)) (q (w 0x15543d383cb0769 0x1ef651181948f77 0x1efe1ca839913f5 0x8cc3e0c157062d) (w 0x1f1e1b384788f87 0x1d8232cc6590cf5 0x8a42f8476181a6 0xc5a2f8c5cb0b86))) (q (q (w 0x165c1c347cd8452 0x1f3e2ec89fb076a 0x39a3eac29505a1 0x30609a81370182) (w 0xc123f5c6bb0cd9 0xfc45054805842a 0xd601a81f4900f 0xb4a406c5e50d0d)) (q (w 0xd42be46bb8d76 0x12443f540358afe 0x1fae347871716da 0x19aa412c4910cd9) (w 0xd7a424c33905b6 0x12ac1af484b8b42 0xe3c06b48558966 0x12f41af48698afa)))))))) (q (q (q (q (q (q (q (w 0xf3c4b2486b898a 0x16845a6486f88ca 0x176c303487186aa 0x1784570868c90eb) (w 0x21fe1ff8b3e90fb 0x222e32382f10cd5 0x225e2f083210d19 0x237e323831d0d15)) (q (w 0x238618b80cf0539 0x2b9c30949638626 0x15ec24749659492 0x19bc33682d708c2) (w 0x19b24b3c2f7021a 0x10b4247497185e2 0x1784193868c9303 0x264617a866e930b))) (q (q (w 0x18244c9c2090cdd 0x51a4d0c5d90b46 0x182c380823d0c8e 0xed42e283c90796) (w 0x22042ec89a10b86 0x26c65b089fa876b 0x1aa35bc3f10d6d 0x2bf4545406b8862)) (q (w 0x1f1e21987c68863 0x1f1a43acb6110e9 0x18f44b846df8dbe 0x26ce052803492e3) (w 0x6524dcca710095 0xa5418a49bb81de 0x18f41478626937f 0x21fe3c2887e9383)))) (q (q (q (w 0x1cfc2a589ad0add 0x1a2419185169393 0x1a224eac6390096 0x47c31249db8bce) (w 0x27962a5811f8c46 0x15ba4f3c5db06bd 0x16540fc49e98a9a 0x19141af49f38b46)) (q (w 0x2856139860a940b 0xbdc4d94a298bba 0x1b8c1af4a2b8cde 0xacc18a46e394e2) (w 0x1ed429c4a438556 0x29860a5819a949b 0x145a531c4910e11 0x3fc0cc4a6586aa))) (q (q (w 0x29b61e58b4294d3 0x188a53ac5850b01 0x12a54cc43d0c76 0x103c5884aa388be) (w 0x1efc3b4835e954b 0xd642634ab18bb2 0x3fc4bc4abb86a6 0x2b061e58b4a957f)) (q (w 0x19a2515c5951455 0x126429d4ac98b36 0x1c6e38d853a95bb 0x1cf23ccc15f0f31) (w 0x51a39ec3590bca 0xbec33741478bce 0x11ea57ac59d15e3 0xa6418a4af78866))))) (q (q (q (q (w 0x3c421986c495f3 0x2bb64ce8aec8d8b 0x2aa62678aa908fd 0xc221dbc5cd076d) (w 0x9f41684a319462 0x2c16323867095f7 0x19a2587c0ef1761 0x2c563438b1190de)) (q (w 0x2e7259cc367092d 0xa8c03a4b3b81de 0x1a844e542a3874a 0x1dc63b88bbe967f) (w 0x181a5a1c6a31395 0x2d2e2f286870cc6 0x1a8444987211132 0x14f44468881168e))) (q (q (w 0x7fc4e580670a86 0x92434440679396 0x57c04881909133 0x15342b78775143a) (w 0xed42198891074a 0xe141c38367112a 0x16142ca85a1111e 0x1474442851f1106)) (q (w 0x146c4438521104e 0x224c34886a31112 0x6464e58067167e 0x18343038209028d) (w 0x19bc322864716c2 0x1a8c44481910cd2 0x220459f88930d22 0x7fc03389cb111a)))) (q (q (q (w 0x119c25640679396 0x64610a85b6828f 0x9520ffc14509a1 0x13ec1484385842a) (w 0xed627d87088523 0x1c22348c2ed115d 0x854131488189da 0x221e25288ae9107)) (q (w 0x37635286c101b9 0x1294360c2ed0f61 0x223e4fb8336911b 0x1426286850906bd) (w 0x229c008800d1099 0x2246283868c8a1b 0x1432449c15b062d 0x1174311450d800e))) (q (q (w 0x23c132489588ce 0x2d36135826293ef 0x2af25acc45d088d 0x21d45a34abd81e2) (w 0x117406648758972 0x17141e683b8819b 0x229c286445d8b96 0x229e35189968a1b)) (q (w 0x2d7e0c480c30319 0x2d4109839d0049 0x2d8e10381fa804b 0x16463d385550b21) (w 0x18925b3c39906bd 0x9825b4c28f0c7a 0x33c1894b6b83ca 0x9143054b6f862e)))))) (q (q (q (q (q (w 0x2dce0a0819696e3 0xb8454184b70fed 0x2dfe377825496f7 0x8745718b5b0e09) (w 0x2e060eb825695c7 0x2b523c9c7930c25 0x1dda5c6c1c904d6 0xf242124b8f94d6)) (q (w 0x2e4e06581be9723 0x18a431182ab0535 0xcee170833a972b 0x7d25ccc1ef05ad) (w 0x2e7e2be8583040e 0x22925d1c21d04a5 0x1df42dc4b7b96f6 0x2ea61e98516974f))) (q (q (w 0x185a5d7c68b0d12 0x8545a74bb3850a 0x18ac3ab85f8969f 0x1d5e337866d0b0a) (w 0x185a5dacad71285 0x1bbc1294bb995fa 0xb025e0c215177b 0x75c57d4bc9850a)) (q (w 0x2f2e313893295f7 0x47a4f3cad913cd 0x5ca277c63909de 0x2f4a06cc14301b2) (w 0x168430341438c72 0x74c5b3866a979f 0xa6a5b3c29b0bea 0xf2c15385c9061a)))) (q (q (q (w 0x2f562ef86870d12 0x1a2426e830d0b91 0x135c34544dd8d0e 0x17d427085cb061a) (w 0x21541cc811f0cd6 0x34c5ea834706be 0x225431c86250c46 0x275425882fc97af)) (q (w 0x2ed414d84dd023e 0x2f5c0e981cd0ace 0x34c5ea8655112a 0x73631c86250c46) (w 0x1ce42f083210d11 0x19a42fa82a50aca 0x34c0e6866d16f2 0x18e43128623068e))) (q (q (w 0x17141e685ca839b 0x12c6240811e879b 0x137644a8623075a 0x9624e9c6a113a5) (w 0xd9c07f81dd0dd6 0x244c45688411296 0x2bc03b89d31202 0xd9c20086b28dd7)) (q (w 0x24c43f1894b00fa 0x1f2a359c9011226 0x1f5a5eac07d010e 0x2f565ea883100f2) (w 0xdc07486b313a6 0x149c1ba86eb0132 0x5c08f851b0a4a 0x170c24085cd07ae))))) (q (q (q (q (w 0x22541af85850922 0x15942d48623068e 0xe642d5820d0426 0xde4e38252802f) (w 0x8cc0b384dd002d 0x22541af8215045e 0x72c14d8565068e 0x188c06983990b56)) (q (w 0xffc3c540178c4a 0x21c4cd40998d3e 0xdd607f847a82cf 0xe641af80170799) (w 0x225431183470aca 0x178c11485c8802f 0xeb426482fb0e72 0xeb6152835306b6))) (q (q (w 0x146c1d684e10be1 0x22541a381cd0886 0x34c00b866b0bea 0x188c25886250c46) (w 0x193c5cf4017912a 0x1d7a1d6c2350006 0x4fc407437786ee 0x2072258c8b71062)) (q (w 0x13764638841027e 0x20dc2d4c13f1029 0x12c426e8099117a 0x20dc349814e89bb) (w 0x53e49889371212 0x241440783770f71 0x26f21bbc0990d3e 0x2acc420837514be)))) (q (q (q (w 0x161426e814f06ee 0x22b404c88a4829f 0x160c1b0814f113e 0xeb411881bf03e2) (w 0xa9c14782a90316 0x178c2c2859d0e72 0x21a42b385cd07ae 0x149c3d385910b96)) (q (w 0x138c26b851b0a4a 0x15ac240811f09c2 0x34c2168347039a 0x225424886250c46) (w 0x170c1e88422829f 0x150c08f84e10a4a 0xe5444a86230902 0x19aa00bc14f002e))) (q (q (w 0x169c56c814f8412 0x8a42b3873906be 0x2d9c2e185cb16d2 0x120408f875509c2) (w 0x34c1a38895002e 0x171200bc6250c46 0x26f442042a98bba 0x2b6c2fc88ad1566)) (q (w 0xce4386871312d2 0xb6c17e8a3d0b0a 0xee42968169031a 0x73418b813900c6) (w 0x93412585cd0b96 0xaa45ab856b0b8a 0x118c21f87891532 0x1ce411483cd06be))))))) (q (q (q (q (q (q (w 0x19b42fa8b79054a 0x15941a3862501a6 0xdde31180170cd2 0xeb631184e1023d) (w 0xc5c29480630771 0xddc1aa83ad0886 0xf342e585c50496 0xa9439c85f50452)) (q (w 0x19a42b28b790cda 0x188c1a380d3002e 0x1a8c4f840178c4a 0xeb634f896c86ef) (w 0x24fc00680070e15 0x3400388508847 0x3dc1f0443f9182 0x6f40dd826081ef))) (q (q (w 0x110e0ea800d000e 0x98c130805b0ba1 0x10fe008843e88c7 0x110a26ecb6f08c5) (w 0x137418b44438022 0x137c22f844a89bb 0x1c006865289bf 0x138641d80111076)) (q (w 0x138e344846b0939 0x1e342ad456b8d1a 0xf442f7455b8c4a 0xc4a2c8c6090c1a) (w 0xc4a2e4c5c50496 0x80c13045d1855a 0x138c44b45ef8412 0x1272271c3210bc2)))) (q (q (q (w 0x179c5c645f1960e 0x88c59883168d67 0x174615285d08dd7 0x97e104820304bd) (w 0x24022acc5f10ab1 0x20822f8c401081a 0x2192385c4eb09da 0x1d5645e816102ba)) (q (w 0x1fd23afc1bb05b1 0x18323c5c925094a 0x176430447a796c2 0x225e1d283de8f73) (w 0xb624b6c3a507c1 0x13ec49341ed83da 0x185a4e3c70b1026 0x1a224e9c74d15ce))) (q (q (w 0xe8c38c4a3d8c72 0xf4c2c743a3874e 0x271e4e38ade874f 0xe9e34483a70d15) (w 0x2a6628d851d088d 0x2b7e015803104c9 0x9ac2704b079726 0x22445b04b6784de)) (q (w 0x1a5c41b88471123 0x2e4e41d882f0d46 0xf3c5258a710a2d 0x27d45cfc46b092a) (w 0x2f5e11f82430d1a 0x10a2112c2250551 0x20da213c42706a6 0xd64212442986ee))))) (q (q (q (q (w 0x2f14030831497b3 0x9825edc2ab0566 0x8e25eec2430492 0x7242f7826500ba) (w 0xe1a2f7c2090406 0xc8c4494bdf8c3a 0x179c10084e09127 0xea5f0c6070c1a)) (q (w 0x14ec1f183890036 0x1c0200dc401013e 0x1a3201dc5d90e6a 0x18221c4c689173e) (w 0x286450547358b2a 0x179c34684e7106e 0x1e9250cc41d07e2 0x28662f38a19048a))) (q (q (w 0x274410e887d107d 0x10945c886a3079e 0x2f54190882b106e 0x20ec2f38a190712) (w 0x2aac4e5487d905e 0x292c5b086870c8a 0x20ec2f38a1910fa 0x15e4130487d905e)) (q (w 0x914304823f0552 0x2d843228b8d0712 0x28644178a4b0d0e 0x20ec2f3887d104e) (w 0x28e1d280a28553 0x20d4051807704c5 0x2aac154883f0a36 0x292c5b086870c8a)))) (q (q (q (w 0x209c418823f07e2 0x28641c4824510fa 0x28e417883b0bce 0x126c02380c10fd1) (w 0x2cc41308833005a 0xb6c27688350a46 0x283424883350a72 0x1a3c4cb89a70e2e)) (q (w 0x10940d986a306b2 0x21f441380a3106e 0x8fc1f881c9039e 0xe241938803048a) (w 0x20bc41d85e71432 0x20cc24c871a8147 0x1a1c422862b0a52 0x103c1f885010dc6))) (q (q (w 0x20dc417883b154a 0x30630485850826 0x20d4154c4ed1415 0x104c41b86a30182) (w 0x200c12283f10146 0x179c50c8389064e 0xaa2051c82f1076 0x148c41940c18d46)) (q (w 0x18242c2871b0932 0x1404343862b108a 0x1a8c06088350dc6 0x108420d883706be) (w 0xc9c12288030146 0x20bc1f88a190712 0x1a22051c5e71076 0xdda060c647063a)))))) (q (q (q (q (q (w 0x119433686e385b6 0x5c429884cb0a2e 0x1c6c52588368e37 0x29c424a88351006) (w 0x20ec417860d0b42 0x30446f83d30c8e 0x20bc2ff8b108e37 0x1a8c3d8487d9076)) (q (w 0x19a4335849105b6 0x19a24e8c4e70c8e 0x274441b8a4b097e 0x30443e871b0c02) (w 0x20ec417864711be 0x19fc10486708e37 0x21f62d186070c1a 0x21f24e8c2090c1d))) (q (q (w 0x20bc52586ff097e 0x17ce2f986731076 0x8243078b93100d 0x2de4337867f0d06) (w 0x17cc41b84e70b46 0x168c104860c8be7 0x183e417883b10de 0x183c335867f0c0d)) (q (w 0x20ec41785f310de 0x10c430a45f38b46 0x105c5a54431958e 0x2d0c41b860f968e) (w 0x17ce2f9883b105e 0xb6c10487a70851 0x17cc5bc866f0c8a 0x20bc38d84e10b46)))) (q (q (q (w 0xa1421844299076 0xbd42bf8829107a 0x268433785570406 0x210c31585a3105e) (w 0x1a8c214882b0c72 0x19145bc443196f2 0x20ec41782090f4e 0x10c441b866f0b46)) (q (w 0x191c33444318b46 0x1bfe525868a8be7 0x36c1c1849b0871 0x14e429b8285078e) (w 0x7fc06c817502e6 0x28b43658a0d060e 0x1c3438787151352 0x20d44018145066a))) (q (q (w 0x1a2c2738a71092a 0x20a437f88370d46 0xab417c82f10fd2 0x20b441d882f05b6) (w 0x19b42d086471072 0x10c427086470be6 0x203206cc4291056 0x20ec4178b471496)) (q (w 0xba41b28a4681b7 0x16dc19a856f0432 0xf1459b870d135a 0x2a2c4ce8b2516da) (w 0x225456386a3134e 0xd7c41987e9089a 0x17342f2885510d6 0x20b4411883b0d0e))))) (q (q (q (q (w 0xa842c284911072 0x12242d080db106e 0x198c380883f105e 0x20da10cc595107a) (w 0x36c10c84e714c6 0x168c2d0866309c2 0x36e06c84291056 0x17945a38709106d)) (q (w 0x20bc41d84e70922 0x20bc41d886f0c0e 0x19aa10cc0db01b2 0x17945a388370dc6) (w 0xba641d882f0d0e 0x8745458b370b6d 0x20dc4138ac70d46 0x2d1c2e68b67107a))) (q (q (w 0x181c3068be10afe 0xba431c85571696 0x20ec41789fb107e 0x1a8c4d342e99056) (w 0x20bc3b48b61106e 0x180c1f884911076 0x1c5c424436585d2 0x1914351853b0eca)) (q (w 0x17945a3835f106e 0x20ec41783650c12 0xba41ca83f10922 0x86406d80d90852) (w 0x1a2c156866a81b3 0x36c10c80d90c8e 0x36e1d284d281b3 0x15ba10cc41f06bd)))) (q (q (q (w 0x1e4c2b742e98752 0xea6275883486cb 0xe3e1cc838f130d 0x95a1e2c59d0afd) (w 0x139c3464429943e 0x1136031816e8863 0xcae19581cf0659 0x2ad449b869b12c1)) (q (w 0x15344d78b24865b 0x126424f87f68913 0x1ffc24d8934893f 0x12943f9449b893e) (w 0x10b4314449f9212 0x126c24f891689c3 0x127e1ce80ae8937 0xa7a02ec05d04c1))) (q (q (w 0x17ce16b82d10196 0x1b8e216809103fd 0x99237fc23113d5 0xf5c039405d80ba) (w 0x61c0c6868d00aa 0x104c2108bd480ab 0x19ac23389e68827 0x99238dc66f0b22)) (q (w 0x126a3b4c20d040e 0x110a3c9c4910cde 0x208e2b1855103ca 0x4da413c64906bd) (w 0x1fc356482d81c2 0xbe4416483981ca 0xe7409b482d90d6 0x16b62d683991077))))))))) (q (q (q (q (q (q (q (q (w 0x18da2abc3490aad 0x120c06646378492 0x120e06884de819b 0x2b0226fc34514d9) (w 0x1a5c19b487d868e 0x1ce60088738912b 0x1aca208c411179d 0x44c0f646b383a2)) (q (w 0xd5e1ab887083db 0x138a398c69f0e61 0x1a8c19a44e3839e 0x1626566858890e3) (w 0x26d219fc33f0871 0x74c41644398d32 0x1a660e88bc283a7 0x2892255c4ab12cd))) (q (q (w 0x157c2ea482d8d2e 0x17561a687ce8abf 0x17e23e7c69b1119 0x1a74042488d8d3e) (w 0x1a4e3498756810b 0x170c2e280650771 0x1ce60ea87388eaf 0xdc24b3c1d11719)) (q (w 0xd4c2ea49af8d42 0x26d634b89b68bab 0x10fa4f3c2430b1d 0x1764456443f9182) (w 0x1f24200880e93d7 0x17412182389433 0xd9c2b94a2584c2 0x43e087828a948f)))) (q (q (q (w 0xd6c145c5670ead 0x15942b3860894db 0x24141b3894e9557 0x1ae0358612956b) (w 0x16be2bf87b70b5d 0x8d2087c10f0021 0x8d62e285c300ca 0x2b063ee840311ed)) (q (w 0x1c9a563c5410d15 0x250c003800d0022 0x242958a088e4f 0x246c57b89089413) (w 0xf5c2204b119266 0x32418a44418c0e 0x2d9e08682d29663 0x1a323c0c7810b75))) (q (q (w 0x10cc3094b8d8bce 0x2e7e12183129727 0x7021c5c38b0cb9 0x158c003800d0022) (w 0x2f8614487389787 0x2dbc18b806302d1 0x4f409d86ac97c7 0x2f9613882628d5b)) (q (w 0xc6418b831f17c1 0x2fa614a831297cf 0xa543ea803105a5 0x79c5f082d297d7) (w 0x14dc41b4bed8062 0x15441b9858097df 0x24007865297e3 0x1914232866c97e7))))) (q (q (q (q (w 0x2fde084813297eb 0xb5a5fcc36708fd 0x19ba015c02d0056 0x13521cac397072a) (w 0x12b24e9c43313a6 0x9825fdc2950512 0x10cc21a4bfd848a 0x300608882d297ff)) (q (w 0x2f82601c1ef05a1 0x301616982d703d2 0xb0a603c3f107c5 0xbd45e14c09850a) (w 0xc7418a4c0b85e2 0x303e17e866c981b 0x1ca2608c6a312d5 0x24e4008800d000e))) (q (q (w 0xbcc0f182d69827 0x4400381bc982b 0x148c29488f4982f 0x3400388589833) (w 0x109260dc8fb0022 0x3076304860d0bca 0x307e47e81dd113d 0x277c610c13f1025)) (q (w 0x15345ff4c23832e 0x8745d389e097ff 0x16d43be8256974f 0x30962ca80348efb) (w 0x246a613c6390cd5 0x3082614c8f7074a 0xe945d84c218296 0x214602e88509857)))) (q (q (q (w 0x30b607f80ef0fe5 0x282a5a8c1dd16a1 0x1f3c3f74c2f8d36 0x13b443047cf917a) (w 0x44003872510ca 0x1c4324c31801a 0x98a619c00d0022 0xb6001802d0472)) (q (w 0x30d60a2814b1005 0x7ea61bc1411015 0x7de10181f7005a 0x30b43f680f11141) (w 0x77407787f883f7 0x22ac4b6889e8ff3 0x30b64eb89de92db 0x24ac6194c3984aa))) (q (q (w 0x108e00884229867 0x287e12a8a1f07c1 0x257261dc0791871 0x7744a64c3d850a) (w 0x87461d4c3f915e 0x310e20a860c9883 0x3116007801302dd 0x311e1b3808707c9)) (q (w 0x26ea624c0ff0589 0x18ac1734c4b827e 0x2d0432e86f10ae2 0x1eaa173c97f0dee) (w 0x8a45f44c4d851e 0x2c6658c8570989f 0xb1a5f6cbed05ad 0x6f2628c0bb0506)))))) (q (q (q (q (q (w 0x2ada629c1050216 0x24ca62aca3b0c8e 0x265a62bc9370c82 0x2cc40dd4c5998aa) (w 0xb4c01882b317b6 0xc615582af05a2 0x246a598c63d1265 0x14b4292883712f2)) (q (w 0xaac15782d301d2 0x1fdc24d867698b7 0x2a7a33bc935020e 0x87449786790b9a) (w 0x20dc0438259042a 0x267437787b30cee 0x190449b832d0d1e 0xb4c16881d70c56))) (q (q (w 0x662196c2af0556 0x23dc41b8677810e 0x149c24d8b108cf3 0x3a41968679020e) (w 0x23dc15782ab05a6 0x246c0438a60865b 0x126e2958523106e 0xd7c0c183d5030d)) (q (w 0x1e4c044859b102a 0x246c5888c550866 0x41c0cf85270342 0x24dc4998677106e) (w 0xcb4323863d0c92 0x316c47b849b1212 0x22f462c8a7902be 0xb4c4c180e90062)))) (q (q (q (w 0x18ac0e588db1256 0xabc15a82b30556 0x61c4e340899112 0x61e49b867b09ce) (w 0x191c4998a831811 0x11b43d981870c82 0x68462a868f133a 0xacc315819f0a4e)) (q (w 0x3a404488a5056a 0x31545418b0a830f 0x24cc142832d914a 0x22445286410c8e) (w 0x29e451d89968937 0x61c41b849b0cee 0x1b520c3c88901d2 0x21c0cd849b96b6))) (q (q (w 0x85409c81a1106e 0x61c45e8bc5062a 0x3a444482b30556 0x20dc62a8450830f) (w 0x4e40a58ae48343 0x149448d852d106e 0x114429681a088a3 0xaac159818711ee)) (q (w 0x68637e8b10830f 0xa1459844518b2a 0x1a3c37789888cf3 0x19e454146fd98aa) (w 0x19e645282c5058e 0x153c19686151661 0x1abc355876b0506 0x86c10e82170386))))) (q (q (q (q (w 0xa84431892911b2 0x7645248ae70c56 0x11b433c81dd03b6 0xcb64528c550d1e) (w 0x24dc49982851369 0x315a33cc6470c7a 0x19e45418c091742 0x1a3c38b846d065a)) (q (w 0x315404488a51112 0x19e654189f0865b 0x17e24c4cc550112 0x24c42c286af0bae) (w 0x153c612857f0ed6 0xaec49686150a96 0x24a412981d703ba 0x222415081cb10c6))) (q (q (w 0x2b6c34786ef114a 0xb7c5248ae7164a 0x18f449b893313e2 0x8dc2d889890c8e) (w 0x22f45ed8bc5042a 0x229431581cf065a 0x2b0a196cc550112 0x3fc48445d780f2)) (q (w 0x1dae2938523106e 0x85418989df1179 0x2a0c21d89369313 0x315431e864114c3) (w 0x29e44c44ac38112 0x23dc04389970dfa 0xaac07f89090a52 0x246c62a88890566)))) (q (q (q (w 0x224452832d0ed6 0xf403e87dc9313 0x6743aa86fd025a 0x22f45e28315042a) (w 0x29245738617050a 0x23dc07984330fee 0x20dc295852d1212 0x246c56189331312)) (q (w 0x61c62a832d0ed6 0x18ac4448089114a 0xabc15a82b30556 0x61e2198bb28113) (w 0x14dc196c62b1049 0x28343d986fd8cf6 0x24244cb899d09f6 0x15a42b28668904b))) (q (q (w 0xd9c1d289488acb 0x10ea4c4c3e307c2 0x82413c443b8d2e 0x1a8434e895884f3) (w 0x2b9617189f09587 0xd241a383510b11 0xbe417d8c1a8b13 0x2d6e14a86269663)) (q (w 0xf8a049c09317c9 0x73c5a44bb386ce 0x28c651884d29693 0x49e45081fb024d) (w 0x2422604c1ef17b9 0x1e40cb4c259686 0x1c5c4384c578296 0x1b3e25186ce98b3))))))) (q (q (q (q (q (q (w 0x316e0f9810905ad 0x31761ff852511e5 0x15c262fc1090261 0x8c41314bb7976e) (w 0x241c0a588328463 0x1ecc32c8b6c98c3 0x19664ce89ef133a 0x19b2631c5950cd5)) (q (w 0x9ac42e4c658986 0xeac2e34c6784de 0x241a634c5db0757 0x52c5404c5d98ba) (w 0x111a635c833120e 0x282a223c6290f1a 0x1dc441478d8802 0x1ae4441c1970612))) (q (q (w 0x28d40cd4c6d9386 0x146c4834a358612 0x1a92638c14b18df 0x4fc54046a581f6) (w 0x31d6290890898e7 0x217263bc38315e5 0x134263cc325064e 0x26a44414c7b867e)) (q (w 0x1e9424a488392d2 0x245a63ec5e70d1a 0x8246138c7f95ca 0x1a8c48c8c79041a) (w 0xadc17c8c7e9903 0x21743208c8381c2 0x10c2642c26b04de 0x28342fd85390b9a)))) (q (q (q (w 0x10c6389871515b6 0x28f434583d310d5 0xb6c53786390cda 0x244c20684310672) (w 0x234c4868c81190a 0x1a8c39089191142 0x321e0d58c24990b 0x46a3c7c78f0c4d)) (q (w 0x4dc06f85810066 0x161c248890f026a 0x2422019c65d174a 0x100e2068403149e) (w 0x1a1c370850f1211 0x17ec2fe85cd0cae 0x2834019862b0806 0x1c4c38a897f15b6))) (q (q (w 0x245c53783370e22 0x244c61387d90d42 0x82413682010416 0xce63c826f041a) (w 0x1a2c2878c851211 0x9bc3ec885d0c82 0x1c8448c827104d6 0x2b6c20185fa8caf)) (q (w 0xce413687130fb2 0x17341248a6f10ba 0x1a2c34686390c82 0x74c42e44038d42) (w 0x245c134826d0082 0x24246428ae50fb2 0x100c24a85130a1e 0xcc32b89130d42))))) (q (q (q (q (w 0x246445088d3121a 0x2b7c04b40338e42 0xd7c263841b026a 0x18fc02e8aa516c2) (w 0x84410387690426 0x18243d286870096 0x25e469890d0c16 0x176451288230c49)) (q (w 0x1c8448c80970d02 0x125434287a4812f 0xc94469890d012e 0x1c8448c8c79064e) (w 0x1742aa8238812f 0x243c5b581e50afe 0x25fc32e85850b0e 0x245c53783350e22))) (q (q (w 0x2464343804b0c56 0x27c2108c6a10e42 0x177c512423994de 0x2de4613886b040e) (w 0x1a0411c84c785f6 0xc9c469890d0422 0x1a84390891918f2 0x321c01980971226)) (q (w 0x113c1e0833e8423 0x134438f85370a72 0x31b414187530eca 0xdfc484814b18d6) (w 0x141424a850f120e 0x244c350821109ce 0x234c486890b012e 0x1c8448c88a11172)))) (q (q (q (w 0x321c41980330c22 0x4dc06f811a812f 0x2b64021802d026a 0xd7c42e8a250bde) (w 0x18fc32085e50bb2 0x246463e868b0d1a 0x10e48688d30e42 0x165c2978aa50c19)) (q (w 0x183208dc8d3121a 0xb408d8b63100e 0x24242ec86a3144a 0x144424a850f0f4a) (w 0x31f402184e70a0a 0x1c8448c88d3121a 0x46e2c3899e8087 0x9340c48b5f08c5))) (q (q (w 0x1eda108c8d30486 0x8e648781e50aaa 0x24342ef835f0236 0x299c09a411b91a6) (w 0x2aec01682050312 0x163c2f78a2507ae 0x84442e863f0236 0x1a343158639122e)) (q (w 0x246434586411226 0xfc41c5402d8e42 0x2eec11c85490b0e 0x234c48685df06be) (w 0x12442a4411b8b9a 0x46c2c783d11356 0x84442e863f005a 0x1a343158639122e)))))) (q (q (q (q (q (w 0x246434586411226 0x1a2c31c8a6f0e42 0x244c35087211232 0x228451e8c7e805b) (w 0x1284072411b8d42 0x1a8464188a08313 0x1b44553878e8423 0x27d4131807713be)) (q (w 0x31fa11cc14b10ba 0x19fc1088239098e 0x139c28289070236 0x10c48986a1005a) (w 0x24346438033012e 0x246445088b911a6 0x2b1a016c8330e42 0x9ac0d9885d0c82))) (q (q (w 0x1a74572403384e2 0x180461389170087 0x150404bc6410d0e 0x1b8208dc2710366) (w 0x4cc248888118ba 0x25a45068bc701d2 0xcdc484870d0e2a 0x9ec35081af014e)) (q (w 0xab4158811b1226 0x204412283290396 0xca08dc8b91066 0x2b4527403384de) (w 0x217413687d90366 0x1a2c34686410492 0x116c57942119066 0x3d407d804d0812)))) (q (q (q (w 0x65c21884050e12 0x242c4688909178e 0x5d4386896910b6 0x1c3c365813f02e6) (w 0xcfa11cc6a1066e 0x7fc4bc80bd08aa 0x1f641bf890700d2 0x8e40d78a4b09fe)) (q (w 0x844273817502e6 0x1c3c4b48a2d0d96 0x244c35083370e1a 0x2434485811b0066) (w 0x246430888a111a6 0xb4408813f0e42 0x2c02019c8b91066 0xac4098812d004e))) (q (q (w 0x2745054069855a 0xcdc38786cb02ea 0xec001864c813b 0x139c1cd804704ce) (w 0x274098812d00d2 0x2f1c0cb80e900ee 0x1a8c19b870d12d2 0xab445c813f1212)) (q (w 0x9c43ec81cb0562 0x130441d860680d3 0x25c3428a4b083a 0x20cc469890d00d2) (w 0x244a034c2b1055a 0x9141948069167e 0x246401688110066 0x2efa019c8a10e42))))) (q (q (q (q (w 0x241c05680699712 0x309428f8b7511e6 0x1a2427385d91222 0x1f6442e86410d16) (w 0x4fc138826b04de 0x3ec22a8286812f 0x2f1c0ff871f01ea 0x5cc479837f120e)) (q (w 0x1b2c28f8a4b09fe 0x1c3c11c8969145a 0x100c19b84e70e1a 0xcc04b89130d42) (w 0x234c42d890d1216 0x4fc39089191142 0x22e4419802d1022 0x4fc636868e8067))) (q (q (w 0x27645c8811012f 0x29f448b869d0d1d 0xca45dd82ad18da 0x1c0412585e5144a) (w 0x2464469890d0d0e 0x22e4408813f0e42 0x1a045b0860a8237 0x46c41942118c7e)) (q (w 0x234c39089190422 0x220c386411b921a 0x8e635080968423 0x25a13dc7a514e1) (w 0x25e40889090d46 0x176438083cf0c15 0x1654336855110d6 0x29bc6138639153a)))) (q (q (q (w 0xa1e469890d05b6 0x246414382110669 0x22e4408813f0e42 0x189a108c9090d46) (w 0x8e4489438b89ae 0x22e440882110473 0x1a143d28a4a8423 0xb401982110236)) (q (w 0x234c39089191066 0x1a8404e411b921a 0x20cc016811b1226 0xffc617409d8066) (w 0x28941d881f68237 0x130c33689db0bb2 0x1a7448b8639147a 0x1c8448c828713e2))) (q (q (w 0xcc04e80970472 0x20cc45c802d1022 0xce6408908805b 0x18ac31c8553122d) (w 0x241c28280330d16 0x1c444b4897f12f2 0x242435183390e1a 0x31ba019c2e11232)) (q (w 0x25e386896912f2 0x27645082e10662 0xca04bc0970671 0x26ea019c8a1013a) (w 0x4fc198870d12d2 0xb8441980331022 0xddc48440339142 0x22843f982e1013b)))))))) (q (q (q (q (q (q (q (w 0x20cc0fd809683ef 0x25e45087f305c2 0x12c38088231449 0x245c4898639153a) (w 0xc9c04b869d0d42 0x20cc0fd8033064a 0x246428788b90fe6 0x81c51242118e42)) (q (w 0x31f42ec87a710ba 0x143c34688d3121a 0x245c34e80968473 0x143c108868b0c72) (w 0x1c84016891903ee 0x75c13040979172 0x1bdc18482c5042a 0xb8436886d31466))) (q (q (w 0x25c408813f1376 0xb43f981fb0066 0x20cc39088a11172 0x31e43018890805b) (w 0x244c261826f0a92 0x272c34e86a1122e 0x234c4868c250356 0x25e22985608067)) (q (w 0x1822019c0331231 0x7de63c86810b46 0x130c17d85a30ce1 0x1a8448489171226) (w 0x8464e586a30d3a 0x8461088c790d15 0x191c32281f70471 0x1a8448489171226)))) (q (q (q (w 0x8444e586a30d3a 0xce39089190066 0x17942d1886b0cdd 0x179c42e41f785f6) (w 0x846469890d03ee 0x24541428c731065 0x10842a442399142 0x2b43ec81af050f)) (q (w 0x130c28f88f30737 0x1a8448489171226 0x29e411c86a30d3a 0x204409f83070e0e) (w 0x245414288330066 0x8e645c88a1005a 0x20cc0198c731021 0x100e45c823904fa))) (q (q (w 0xc1c3838a790735 0x23cc0198811027e 0x245c48984c30a3e 0x1a8c34e86a11212) (w 0x9f441988b90806 0xb448a40338472 0x228445c827d050a 0x7ec4338330805b)) (q (w 0x22843f982e11066 0x4fc3588c4a8473 0xcc11c439b9022 0xf045794033805a) (w 0x3ec0288239889e 0x134429b853901ea 0x28344bc89df0e3e 0xc1c3838a790122))))) (q (q (q (q (w 0xdfc484814b0d46 0x141424a850f120e 0x216c486890b11a2 0x146273883311a6) (w 0x2172201c13f14fd 0x9ac13785a1160a 0x24244898a4b0986 0x1a8c35082db14de)) (q (w 0x234c48683370662 0x10262d087a6880b 0x245c4898a4b0a0e 0x1a8c34e86a11212) (w 0x20442018405066e 0x2284469890d00a2 0x13c11c40519066 0x14dc29c80f501f6))) (q (q (w 0x65c185871f09a2 0x26a45168a0d032a 0x52c386871512d2 0xdfc48486a306e2) (w 0x141424a850f120e 0x216c486890b11a2 0x1fcc1cd84e711a6 0x22e4016803300a2)) (q (w 0x20cc39089191142 0xb6c5478a6e805b 0x13e3518c748067 0x272a028c0e90345) (w 0x1a2a016c02d009e 0xa14540404f8c72 0xc2e17d885c8473 0x1a621cdc7211231)))) (q (q (q (w 0x318c38d866f08ce 0x24344898ab30e6a 0x1a9a201c90f11a6 0x101654f80170b9a) (w 0x1faa229cba31221 0x2a0222ac67b0c56 0x1a3c236828318a2 0x10ec15d82528507)) (q (w 0x26d434b868f0dde 0x119e1e9835e88c7 0x662202c5550809 0x3d435244c1857e) (w 0x76c0ec827e898f 0x14d20ecc2170436 0x8744db41db8946 0xb1c03b805084ff))) (q (q (w 0x29bc1bb405184ae 0x9f413f43779212 0x14d60e68a9d1222 0x19ac2c285710a96) (w 0x29245a081dd0c72 0x7412b45539142 0x86c10b81c30d56 0x24541428305058e)) (q (w 0xb6c16f82dd0aa6 0x1c5c377846d10e2 0x2a2c34782831466 0x1a8c42d890b11a2) (w 0xddc45081dd1212 0xe6c01688851172 0x14d42aa8452803b 0x86e487868f0dde)))))) (q (q (q (q (q (w 0x21ac48885df153d 0x2a343f9827f042a 0xb6c17082bb060a 0x2434545809d1466) (w 0x243c10d88a111a6 0x22141cd89090d46 0x186204ec8b9005a 0x1e7c2a78615012e)) (q (w 0xb7435486af0db6 0xc1410b833305be 0x1a3c5198afd0e2e 0x2454142827f1516) (w 0x22e442d890b013a 0x19cc01688851142 0x195448486a30736 0x2762aa81cc812f))) (q (q (w 0x7600e809706ed 0x25e041807f0d55 0x182a141c0d30535 0x1a744f843058bb2) (w 0x20ca1bbc91714de 0x152c591445383f6 0x16145db821a8a6b 0x86e31c84c30cd2)) (q (w 0x1fcc0fd8a5306e1 0x86e41988a10436 0x234410d81d9111d 0x31c4450885b1216) (w 0x9f454e854b1066 0x8442d080388437 0x130c63282f90cd2 0x84631c88d3121a)))) (q (q (q (w 0x29e40ec86fb0589 0x8440fd8195146a 0x244c28f88f3010e 0x242c468821b0d42) (w 0x20cc63888a110b6 0xb8401987f28437 0x8440fd40339142 0xccc35082c31226)) (q (w 0x1c0c4d486f70e1a 0x31c4019821b060e 0xec2019c8331142 0x243c559857f0a6a) (w 0x1c0c0eb81dd15ce 0x130c6388b330dea 0x49a108c913050a 0x27c4350821118e2))) (q (q (w 0x70a093c8a11066 0x3d41298097042e 0x29e40ca8197057e 0x2ccc382870714a2) (w 0x49c16f82dd18e2 0x23444198033122a 0x228445c885b1216 0x741cd802d110a)) (q (w 0x7600e852106ee 0x241a016c55b05a5 0x4e454040338a4e 0xce2758032824f) (w 0x84617882f510b9 0x86e1a58745094d 0xd2e11e82490b8d 0x182c30685e91095))))) (q (q (q (q (w 0x86620d821886e3 0x2e0416b437786e2 0x266c38680e9131a 0x9d4139885c8a6b) (w 0xb4402e8b068a9f 0xc1a2a9c1ef1732 0x25a44d489790bee 0x156e0a583370e1a)) (q (w 0x158615782ad0d11 0xe222f7c7a50711 0x298a2fdc1cb0652 0xffc218460389ce) (w 0xe6424a44318672 0x18565468c27009e 0x4ca326c28d0f55 0x2f34479465781d2))) (q (q (w 0x198422c86348ce3 0x131433744598cba 0x16ea31ac2f70b36 0x1244546465d966e) (w 0xa9c15682d08d33 0x148428d8c608d4b 0x1a9c33888328d4f 0x277a338c5210a3e)) (q (w 0x16941af46ab810e 0x154420e8b3c8d5f 0x243431c84ef0072 0x1a744e544ef91a6) (w 0x2f92370c9170d63 0xe9459a46f5842a 0x13bc2d089b08df7 0x243431c80390b16)))) (q (q (q (w 0x1914425403991a6 0x2d1c108866d0cde 0x234c48685e50bce 0x13be0f185f28423) (w 0x1a1c525853d140d 0x2d84633860a8b17 0x8442c586450c8e 0x24344e586a11226)) (q (w 0xe6c612801d11a6 0x19c461247038dc2 0x75c2f946719172 0x2d84303866504ae) (w 0xe42c586450c8e 0x243433886a11226 0x1b8428d801d11a6 0x65c36a8a510736))) (q (q (w 0x23cc3818885010e 0x1a9c29088330a3e 0x2d4a01cc8b9184a 0x177c2fc82db168e) (w 0x244c48886a10672 0xe42e682110df6 0x25a459b8adb0e1a 0x21c0cb86d10daa)) (q (w 0x23cc3708703110a 0x147c3538833120e 0x234c48685210a36 0xe6c612801d1172) (w 0xe607486ba803b 0x4ca108ca3b1395 0x1004418439b804e 0x25a45068a690a76))))))) (q (q (q (q (w 0x162e58f870d0e2a 0x786171807903c1 0x1602338c22d0f81 0x343af46a786c2) (w 0x2f840ea8011000e 0x2f9c120818a8d77 0x100448146e1863e 0x1c0e29b85390932)) (q (w 0xc62382c525113d 0x532197c315065e 0x962000c0010d8e 0x3a410a819913ae) (w 0xb44169831903ae 0x9661218316829b 0x13406e46c78496 0x5d40b986330c62))) (q (q (w 0x2e8438786cb105a 0x228c2008704809b 0x29dc37e40dd8fa2 0x18c64b487590da2) (w 0x1f6a22aca2708a9 0x18ce03c8bd50a4a 0x29a2224c44909c9 0x4844de46cb8936)) (q (w 0x1e4365412181fe 0x1bf618f83148d97 0xb5c10386e117c1 0x19b433581290256) (w 0x1a382c2f715ae 0x62a370c40b0dc2 0x19ea02bc31700ae 0x1c3c3198a7709d6)))) (q (q (q (w 0x98403383371336 0x81c10682d701d2 0x15c18f830d17c2 0x38c33786e1037e) (w 0x18ac5fd814706a2 0x69414a82890e0a 0xbdc1498ad70352 0x19ee03c899a80af)) (q (w 0x19b4099863b0189 0x178e2f185c68dc3 0x2c5a382ca571011 0x165447e470f86ce) (w 0x21ac336471b9202 0x92c12287348e8b 0x6fc01e8bf68ebf 0x19b45fd835108de))) (w 0x3b4c2f70526 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,9187577560622870315190),(13,479173073410974460017327469132291082690574),(14,14362820694),(15,1094498417932353582),(16,4722780864068645773341),(18,70427603630808318149271692),(21,101167351849095),(22,76171477315281164491440278),(23,1035941177416278159),(24,1103488573884522677),(25,7895922604614427058262),(26,8560329705972183711912),(27,70371898638374),(28,1441252498018926615),(29,1139543212648267957),(33,991287),(36,12765709902292852490266),(37,1139547611231781084),(38,1393961286861214409782233553449859479247118342),(39,1139547611231649980),(40,6288294741278645743894876136005670),(42,626464157735231702525732356240),(43,188591534327549913753523537804347373959350761336610847),(46,96768768655499),(51,1425454),(52,86744375574962615928217629),(53,503637179181652529255790942815741739810822),(58,100949254004974105169363023),(64,828762948696940713),(66,8892393607397393498168),(68,1103505066156212320),(70,14942313105852063088706),(72,3514715),(73,1085463728873529489),(74,6420237140058287759494),(75,122406174417886809864421391),(76,4169450606599229603919),(78,9335174031210683621558),(80,129758144053323),(81,9335137983717805637662),(82,1121523315976634537),(86,1288072926217846801),(89,1589841044790116432),(96,1139547610761617589),(98,116560246309013),(102,119861331779735),(106,1508765255978467402),(107,70126220951341723301773506),(108,9335174030106943537182),(109,12765628834750780792858),(110,6715263414508972548150),(114,15052993570294320398402),(117,9187577559523492823249),(118,576508584750473230),(123,1562793056464879630),(124,1612413468148555846),(126,5030639290387072949238621306814614),(128,1504311682318065678),(135,68915560944106289157628051),(138,4722776358268451610655),(140,11584965138294637936671),(141,544997683829112911),(143,9003105606939157643476),(144,3209985700644520189978),(147,85220741570610),(151,1121528814205984976),(161,9335174031210079281335),(163,1135041812513890484),(166,463045192032744552131226492942),(167,1121530463204548777),(175,3514711),(177,3383607),(179,576504186167091222),(181,4422065477593258662771390460035211),(182,125903880405126),(195,111829918476942290041921591),(196,1010195645752699359689353789506),(200,1630397080600928354),(201,316941969902744219708584804366),(208,56829547739029567809358263636602912790),(219,4169319985712931749905),(220,194621209395299),(221,873790146729820294),(222,873792345753075846),(223,873796743799586950),(224,124804368777350),(225,14905419600110310195234),(226,873791246241448070),(227,873793445264703622),(230,9335174031210683580598),(233,616555801939071663091001532552),(234,107214464712872),(236,2028404386284037923464322595741730),(237,106390195037559124419805257),(240,38690090731577378607456273),(245,1121496923670519958),(246,968374537145409671),(250,819750800968704134),(251,626472924403071551762119073945),(252,1035923583082487942),(253,963870386016215063),(255,12765561280206010277917),(264,2064608),(268,8892357580805304238225),(269,2434136767347830231678982132613144),(274,1085496717980590253),(277,74962256293719262832951494),(280,1058442681200525451),(282,8707921672960638042284),(283,1053937981860438154),(284,576523978181894170),(300,1067456478330593434),(303,833262149740863630),(316,1080965627274182828),(317,626470506366924345523415040176),(319,576519580135342127),(321,950361788171845811),(323,8892344074404938121361),(325,8671001163217602461900),(328,4722929486155286511645),(329,842274297670213779),(332,8965991420966902775942),(333,837769598330101906),(334,1089971177462849682),(335,1089973376486105234),(337,264950301641537240492568870991),(340,576514084724932637),(357,837771247530205330),(370,14020592919508079771740),(371,8539496120686536751460354921783334),(372,1508763056686776390),(373,9187573055923462873301),(383,68725987041360),(386,1139543212648169648),(389,75263528310739112467570774),(405,138551150198940),(406,136901546647641),(407,9298001285247925452954),(413,576490991423528982),(415,282280555275775397087943393298),(416,134156726722611),(421,129206173704365),(427,9298280542513911234761),(434,35063091988392191936053318),(437,576493191252230170),(440,616566985757421333402327842989),(442,12617969311018801094687),(443,616566985757421325704538464401),(444,1035941177416278150),(445,569515289851756770775348134022),(446,1035945575865442438),(450,166037731794958),(451,16242229475),(452,76473265980763713637466300),(453,1099011914574028978),(455,1094503917571219657),(458,136903225057464),(461,65288783413194361027068039),(465,2028466291749516073564784185065478),(467,9335151511563211866284),(468,8043492053604476100638),(469,1062978718568915114),(470,13577312604388730871887),(472,1121530463808970968),(473,101167352135815),(474,68725987016733),(475,1067423488820543580),(476,981897982156300426),(477,1067481768373346442),(478,1053962173398212746),(482,1121523315976249510),(486,129207784546474),(502,119305602343004),(506,134156726853715),(513,623997043328137891858948603990),(514,7707932216978113432211801995477117),(516,616566985757479882396976824496),(517,100616656593031),(520,1121528814205788361),(521,8892344068353730928655),(529,8929251051358054056050),(531,1080987069898670224),(532,184171352080398),(535,1292603470189068380),(536,76471494642919891312173112),(538,2170475350252355925755882562535503),(540,544999334170386520),(541,1024056),(543,837768498281513018),(544,9298244509318241714317),(545,8412526042313250930856),(547,8966135553199758000274),(548,599229478014840648822615654546),(549,1089990970819895442),(550,8043694749126906568850),(552,465547655078152504530811595841381906251798),(553,7896026205551489368087),(554,1121466684348833884),(556,7627107077052457967525339045756980),(558,8670987648019868237962),(561,562982392705703978),(563,8744783633163631526082),(566,3547447),(569,11437373169657520209951),(577,133055739748507),(580,4722884455657577693222),(585,1558330689328922698),(586,9335079443521531822237),(587,2951834874649078087697),(589,157783073046542),(590,1117027414004367540),(591,70427603743407104456769676),(597,9187518998433074962585),(598,1135041812513849524),(600,7600896314770914394139),(605,127558852591655),(608,10551794345579810906126),(611,117570471175457090184601610),(614,238054401105934),(622,7158183480145401471146),(623,1026942225639629000),(624,133605830836307),(625,9335169527061300076717),(631,73146875104243433854066857),(633,12765709898993713274909),(638,2515266406971510306941989988876316),(644,8412728729037172129949),(646,819754099772031030),(666,97023086250122220092514318),(679,8892294512816187121750),(680,15705358563),(681,8523269561548874842287),(683,16242262243),(684,9150688575525389566132),(685,6789226048231775363103),(686,136355885244595),(687,2535581007851665260734022372622370),(688,139104060121269),(690,16711983320),(693,9335169527061367193780),(708,138555110088899),(709,34230825829128184333365423273941278734),(710,10551947485558790660121),(711,1080994218401956012),(712,9298244509318241452204),(713,38689205310393034637303825),(724,8264843959344266731547),(725,1080992019110232232),(726,614088687900872197106937569428),(727,9150666051479267508390),(740,8670987630975558983850),(744,102816753819818),(746,626470808782878213465190285513),(747,4722618710289381769233),(753,1058458625931321514),(758,1026940026280878283),(759,626470506366924338924667502768),(760,1080977166776803345),(761,8929061902373466046630),(762,837771247731761298),(763,101167351095319),(765,42041622579928257942582649638704455836),(769,14832836705),(775,626472924403031017717950521538),(778,626472924476817976968210743453),(792,86749614864631059211624540),(793,5829819695119737282575),(794,1121523314298642585),(795,130307833077937),(801,1103514963975757970),(806,1139544311555612853),(807,977398780709625990),(808,136355885326525),(809,711649014735487006),(811,7969822186296535220247),(812,576529479901126748),(813,1666466567536140370),(814,1878059875062857770),(815,284758853980834210783664201807),(824,846779546028187787),(826,131955959718017),(827,1288072927291629590),(828,1117015865105055840),(829,576486592907231249),(839,3539072),(840,1116992766971658265),(841,9187451427390328021100),(842,1544791853705740358),(844,1139547611231354969),(850,103916131229862),(851,127558852329543),(852,14315123789751604543522),(853,10551947481162623344671),(854,123615100178952994481725446),(855,72846377841457033391915177),(856,121),(857,9335169526511208620205),(858,3023169),(859,1932159147697774684),(860,3547451),(861,68915671624575129729958038),(862,3285257),(863,3481873),(864,4722911471757045727257),(865,1121529911972389045),(866,34759975017706601956188174),(867,130304678666394),(868,27650367616),(869,3209981192646309437457),(870,3514653),(871,12987084355170791448649),(875,134156727894099),(876,7933005284633293947047),(877,3187043),(878,1035908187906162790),(879,38689869442725882091987023),(880,5050921695457142097615672568889480),(881,15828256725347812728861),(882,15237857384421526855694),(885,842269349196808334),(887,3547439),(888,1396182408629731366),(889,133604756594739),(890,1085463727195668523),(891,3449143),(893,109411771653779054783848495),(894,842270998464274586),(895,1062978716488294539),(896,1139544862318485724),(897,871584748658358892990942601233),(898,55011880753125207969071130),(900,6510313560),(901,1134992874514653275),(903,108202661326189092844003375),(907,3547457),(908,2028466291749516060052333485178886),(909,9187528000677748719694),(910,1080944184179867760),(911,12765561280205473407007),(912,125),(913,136901546549337),(914,702641815480746012),(915,1116991675178483832),(916,1053922586415644778),(917,1085496718383251629),(919,871575682010008341325995057232),(920,1585329197751697487),(922,1121528814205984944),(923,13577380161132188934223),(924,1026919683100868776),(926,9335169527061703000269),(928,4722848418613416312911),(930,75264635309051514633781401),(932,1085489020191482032),(933,35063091961364546388115530),(936,3547264),(938,8264857502583775559738),(939,8707921672962785788108),(941,1445725855640387664),(942,8633918497494601515146),(943,1121528813870096557),(944,1053958323832209555),(945,70377133736028),(947,576522881220706383),(948,5111783779548679231942298262708362),(949,1008926719497134103),(950,1085494518957662409),(952,264946977058585738129508089870),(953,10551947485560401289245),(956,626472622171585122908373622984),(957,1103485275349622938),(958,32644945174220210128076814),(960,1562807901146923050),(961,2914918868503522131982),(963,38689574245281106233647133),(964,133605831188693),(965,9150566928848098377817),(966,576514084792033297),(969,8560298174177856389209),(970,35063092006408789468790858),(972,3039575),(976,8966203116541158547657),(977,132506990485703),(978,132506990485680),(979,72846340947976033335263408),(980,1139544311555875029),(983,1445725855640420440),(984,576514084792107064),(986,23690477624),(987,127008761258150),(988,1139543212648366256),(989,601710194387062244390360170690),(990,38689205310393581507395606),(991,1139543212648243401),(993,1058449279075721355),(994,70370824765454),(995,103367400792108542938767439),(998,1058449279075852442),(999,8264979098123574673466),(1002,1094477526137757862),(1013,1121530456224571484),(1020,69518842685763405895426071),(1026,172634801659954),(1030,1139544862318362829),(1041,70730536080009972552138919),(1042,616561847306052992389805162525),(1043,75264672202539662455619765),(1052,136126905203972540194209550650157849239558),(1060,1441288786332680320),(1062,819735405792378934),(1064,56221544654215406439940154),(1066,9187505488733838868674),(1068,927821796849270862),(1070,963869287847886934),(1072,981864992377716826),(1074,1008886590141939808),(1076,70126220951343373106135234),(1077,9187505488733100589209),(1079,1026942225639678146),(1080,21475631160),(1082,616566986015765833424005963970),(1084,1135006073687965820),(1086,1026942225236975816),(1087,124524082349801757649674319),(1088,53332421574685),(1091,9150404769024406110233),(1093,1139547610493149365),(1094,1657386792527921249),(1097,1139531114798727325),(1098,2621565),(1099,12322906976431257542726),(1100,1139544858761240749),(1102,70371898605582),(1107,3506273),(1135,1139547609687875765),(1136,73146948904729977818603690),(1201,8929070911221921120426),(1202,576524531696156754),(1203,9150670557827942441133),(1204,3383583),(1205,2351232),(1206,827014676003959742973000204302),(1207,9150621011627119288416),(1208,1121529912375042229),(1209,70370824765462),(1210,576510784042164246),(1211,9150666047626010296409),(1212,1288079525166702614),(1213,29059186744),(1214,19261292600),(1215,3449209),(1216,972895730300797011),(1217,8486331036855090659496),(1218,1139539913106366621),(1219,1094503917638443206),(1220,827014676888993628745944915982),(1221,8412692696941886718105),(1222,3383599),(1223,1035925232752582790),(1224,1121523865061089449),(1225,1121523865061040297),(1226,1292603468309823576),(1227,3506304),(1228,2842752),(1229,70370824732686),(1230,3383424),(1232,9335174030111171870889),(1233,38689205292378633242099729),(1234,2891904),(1235,70375254458448),(1236,3383611),(1237,576527280542253112),(1238,3481959),(1239,175929444196377),(1240,626470506330048875623198916802),(1241,75264192600716640590938286),(1242,68723436568618),(1244,626472924476854024459007885506),(1245,1288059732078313497),(1246,1288077325875011610),(1247,1094478076094898330),(1248,1121529911972421813),(1249,3547423),(1250,576510784042164238),(1251,1135030266030686301),(1252,1544859473737998406),(1253,128),(1254,1058448728514674830),(1255,91284451765294201991061518),(1256,8892393620597372297385),(1257,35063091929836599076339738),(1258,5132066197314388150353245138157755),(1260,828762948696744083),(1261,1139544862318100653),(1262,3247018808625449877526),(1263,1288079525166702606),(1264,1360145915297783822),(1265,91280762353413126405472270),(1266,9003105602540842680419),(1267,1080994218401956011),(1268,13208386729564038815814),(1269,9335119983613550919734),(1270,1085496714558021771),(1271,27649900600),(1272,1048632),(1273,9187564044322335940742),(1274,139104596893867),(1275,792729752825897095),(1276,230900596260878),(1277,1139543212648366288),(1278,2809912),(1279,2351160),(1280,1121523864993988761),(1281,1139547611231568050),(1282,76473745672681269380055234),(1283,1121530463808848073),(1284,878289348310679638),(1285,70375254491216),(1286,3514721),(1287,2892097),(1288,1445725855640420432),(1289,3481935),(1290,1085497266528428177),(1291,138549069357086),(1292,7600761199081552486428),(1293,725165861938143262),(1294,3514703),(1295,2951834876849175216142),(1296,2621625),(1297,1292603468309823568),(1298,8744810635517526139046),(1300,1085496716772614289),(1301,75264524642109967362801817),(1302,3383643),(1303,1562819445952053336),(1304,3394610777814538207258),(1305,3416379),(1306,2176904968926251892750),(1307,8264992611671437213754),(1308,123157785616442),(1309,16913268865),(1310,1139547611231781052),(1311,123159933100122),(1312,707150362641645626),(1313,134702725243034),(1314,1134987379708313724),(1315,13208337187767973437478),(1316,3440768),(1317,9335079445721964413122),(1318,576514084792041528),(1320,3481903),(1322,12728703817006916894786),(1324,1292563883072208918),(1325,16980418780),(1326,3449175),(1327,2810143),(1328,9298276029014719070304),(1329,14563418204),(1330,8265136760399987286172),(1331,7896026205551691227270),(1332,1288077325875011598),(1333,238047421841422),(1334,1058471821681836238),(1335,1117010367546572857),(1336,9335079443522806939842),(1337,9150593984536427307062),(1338,127006881923177),(1340,3514655),(1341,1121530462063755417),(1344,70372704010266),(1345,1117015865104793657),(1346,1121496924475826326),(1347,14315123807345938333762),(1348,16980418748),(1349,3408000),(1350,1139547611231617208),(1352,103366643826827),(1353,194066956730382),(1354,38689205310393582581235726),(1355,1062978718233223343),(1356,123709286932626),(1357,2176963526167573512214),(1358,1139547611231699122),(1360,3383631),(1361,9335174031210750582995),(1362,8892357580805304344770),(1363,3416411),(1364,27808651550416138681237526),(1365,16175112368),(1366,9298280537558256320614),(1367,2744607),(1368,76473450479740094625972418),(1369,9187528005075795230806),(1370,9298194954321929101383),(1371,16644833409),(1372,123159664664662),(1374,3247018808625449869326),(1375,10551947485560669921311),(1376,8265069165717538734161),(1377,16644964481),(1378,1914073827399745550),(1380,1121530463137759433),(1381,8265123215508995563547),(1382,16309330130),(1383,211690075287896078),(1384,1085495067505434797),(1385,1085481871218122919),(1386,74962293209726508034556072),(1387,16711983288),(1388,132505715417264),(1389,3481969),(1390,12987084355170791514192),(1391,96768768532615),(1392,129206173802669),(1393,481917598875992078),(1394,8590925879),(1395,3449203),(1396,3039547),(1397,833263249520951440),(1398,4722911480553876947000),(1399,102816753819802),(1400,1121523865060974745),(1401,2028448957264014187361744988487686),(1402,1121523315305160857),(1403,12618090910408166268950),(1404,73449401725068866288173190),(1405,101167351095335),(1406,3416435),(1407,34760417784597621097512998),(1409,20871905336),(1412,2580783),(1413,576491542320398358),(1414,136349642858551),(1415,27808651491856697866313753),(1416,846824135148410040490903928854),(1417,1117005962520502327),(1418,626472924513747514806054297794),(1420,1400676665629884454),(1421,67706118485021866007650355),(1422,129207784038539),(1423,175930451370039),(1424,1139543212648317098),(1426,3473536),(1427,136352528539703),(1428,139100838338653),(1429,3481963),(1430,3984978645767281827866),(1431,139104060407989),(1432,9187406391946964574286),(1433,1414193508872806426),(1435,3416427),(1436,31133049948876929690189841),(1437,2066283061724846432270),(1438,1085497268072218825),(1440,3449191),(1441,97),(1442,74962293209726508034818248),(1443,9187505493132019597506),(1444,136351858401432),(1445,76473745654662473696542925),(1446,1085463729074946190),(1447,102814672379947),(1448,31435871654542306642878486),(1450,833265998635532440),(1451,75264635363109006095352008),(1452,981904030141407378),(1453,1099011913835569335),(1454,69519986937908557633470598),(1455,8117414157133615882380),(1456,8892357587952331268290),(1458,1094477526070509718),(1459,968375087236792473),(1460,1121529913046163637),(1462,70375254491224),(1463,103366643761299),(1464,1085497266528559277),(1465,1288079523287638030),(1467,1121530462063894697),(1468,136905573990569),(1469,8265118744350733107257),(1470,6715398548333900587023),(1471,238047421874190),(1473,38689205310397979553906710),(1474,1288077324264357913),(1475,1094498968359362743),(1476,2842911),(1477,265739867886141454),(1478,1139543211641372845),(1479,197365491613710),(1480,8265082710607321956496),(1481,13651113095330339184727),(1482,8966135548799832473746),(1483,127007620407462),(1485,3209999204295301636121),(1486,2066283061724846407694),(1487,1067456478330634413),(1488,21475860536),(1491,3984978645767281827854),(1492,8744765618765524795548),(1493,13356005721448725102666),(1494,1121528813870252208),(1495,76473561110659443088392348),(1496,3394610777814538117142),(1497,12322888959833724805134),(1498,15369437304),(1500,1878064824006098994),(1501,8412728726838417309849),(1502,238047421874214),(1503,104576031414278396255133725),(1504,238055743414310),(1505,124806650757288),(1506,134702725243050),(1507,1288061931101593622),(1508,11437499272096421175334),(1509,9003020029747459407968),(1510,576504186167091226),(1511,1121528814205796553),(1512,3023201),(1513,1099011914909311159),(1514,927828394320977935),(1515,76472970747285193159450795),(1516,8265100726655300206736),(1517,134702725243019),(1518,130303873360038),(1519,134705611301043),(1520,8412557571359201657000),(1521,65893947393870761792094364),(1522,1085463728873414798),(1524,1094478076094898346),(1525,1094477526137757831),(1526,68915671629080378624622727),(1527,106393736979071505296719902),(1528,8634121186418619629703),(1529,107212988104734),(1530,1139547609755197624),(1532,12618036865013211848726),(1533,9298262511619103187123),(1534,851276548451680422),(1535,284758551638698843234070356047),(1536,968375087236792467),(1537,1040432681274720431),(1538,69823878640316744065187990),(1539,1504317179809021966),(1540,1067480117562171565),(1541,1121521114201645228),(1542,1139513522210095258),(1543,75264635254996223537774744),(1544,2351201),(1545,1053941280395296874),(1546,824254950418882710),(1547,68915929865476964667949194),(1548,14429143118),(1549,927840490828922958),(1550,626470506219332370287616721040),(1551,8486430115490425069607),(1552,981870484633411611),(1553,10552519480646496935950),(1554,15034138710),(1555,1139547611231748280),(1556,8265123242997524987979),(1557,32342160285471893740576790),(1558,1364640718832001038),(1559,66526963794000),(1560,564568365803622983227350941789),(1561,1008905284121591904),(1562,711654509138894875),(1563,6862891406993494630427),(1564,3357573159634495332366),(1565,3357573159634495332369),(1566,9150674997644418801715),(1567,9150620988537844391975),(1568,3948013091778682150929),(1569,1085495067438088337),(1570,981891933634019483),(1571,100949106358957323512569887),(1572,11437373169657520111647),(1574,1139544311555645621),(1575,8966176069101918019757),(1577,7932973744041330139274),(1578,134705208270977),(1579,10551947470166701629457),(1580,29058932792),(1581,1040432681274515591),(1583,65288783485255803557019783),(1585,1121530463808970936),(1586,1121530462734844057),(1588,1085496716705767594),(1595,16617155289764583561958757454873444358),(1597,470969739345987537323130502859129507495954),(1598,626470506071623299811903905949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1093446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178a3c7c27306ed 0x4bc49645e38452 0x11ec19686168f3f 0x292416d815f15ce) (w 0x25ca196cb0b132e 0x23dc29280ff1596 0x15fa3d5c0ff02ce 0x1f923e0cc630c3a)) (q (w 0x1c0e38185370932 0x1fce40f8a1915b9 0x17c43eb83ff0fc5 0x201e5ed800c8be3) (w 0x266c50e847707c5 0x2e0a23bc997134e 0x16543e0482d8282 0x15fc2ce8c328f83))) (q (q (w 0x12a241dc55516d2 0x11f423f844f14aa 0x2ecc1b383fd07ee 0x19b409582b687ef) (w 0x10cc5dc86d08257 0x16742c042b796e6 0x101e2038af287fb 0x6060c0817b0629)) (q (w 0x19ac23283990991 0x132433744a98cda 0x1d8e27587629097 0x10542d182750c19) (w 0x88c134826290cf 0x127e1ca849e84d3 0x1fb2397ca0f0e5d 0x2348cb0d0d22)))) (q (q (q (w 0x3cc3f4400190be 0x9923f4c47103f6 0x305a441c26d03c6 0xa72442c1d5001a) (w 0x54c0bd88df009e 0xbe4336488f8646 0x177c03948918c8e 0x2c06f82370316)) (q (w 0x13c346829d0486 0x314065813280e7 0x2de45468645053a 0x1ce4448803f05f6) (w 0x2ea451e418b9122 0x15940c548b9809e 0x21ac2ef83aa8317 0x47c2ce83490aa2))) (q (q (w 0x14942948639184e 0x26521d5cad7097a 0xada48ac77309da 0x24cc05b81c3012e) (w 0x2a3414e823b0c56 0x9f4448818b0cda 0x205446c88631252 0x4cc0048a66812f)) (q (w 0x19bc2d3821306be 0x2de17d852d0a52 0x241a1809507dd 0x2dc262886b0856) (w 0x22142ec85df0b82 0x5dc1218645046e 0x2a2446f868d0d16 0x60418a83131522))))) (q (q (q (q (w 0x25629683230352 0xfe01f82fb0265 0x2de048847509a1 0x18e454e8b791785) (w 0x4400681688303 0x8ee52f8af68387 0xade13985e70c15 0xfbe54883210019)) (q (w 0x1a8c45286cb0fb9 0x6a44478317042a 0x10ae10883231436 0x12541af85e50d19) (w 0x19b433786450b42 0x12545528b4a88eb 0x11d426284bd10d6 0x1a8c46d86a11262))) (q (q (w 0xc8c544842b05ee 0xadc5f0442b8422 0x2c443e0892c856f 0xb1c24881d703ba) (w 0xb7437b8a5d012e 0x48436982db05be 0x9f445280ff0ee6 0xadc04bcacb102a)) (q (w 0x1a84498841510ce 0x6cc351892b106e 0x84429685290856 0x219215bc525147e) (w 0xbdc35181530766 0xc8c04a83151522 0x19140538376812b 0x224433681331866)))) (q (q (q (w 0x2c42163c8db1256 0xb1c24884bd1172 0x2a440b480c90186 0x14b42928529062a) (w 0xc7461942c790ce 0x179c3cf442b8642 0xbe46248c3303ba 0x1bdc52e82c705b6)) (q (w 0x20dc07f87730da6 0x10ac20a88150a5a 0x2a1445242c790ce 0x2a440b482c70192) (w 0x24c4433842b062a 0x2540d986a30d42 0x8444e58a3f056e 0x25629680670a4a))) (q (q (w 0x2272064c40d05fd 0x80401a42b783ba 0xaac0a3861d0f82 0x100c5598c630cde) (w 0x2a1a01ac913121e 0x113c1e0807f098e 0x270c26884d316e6 0x1a3c5b68aa70706)) (q (w 0x13b44b98a8b1416 0x20c41c42ab8282 0x2dcc21b844f0782 0xe0c4e184d109a6) (w 0x282c3478b6d154e 0xb1e0a084ed1516 0x25629480951849 0x254201cab71395)))))) (q (q (q (q (q (w 0x9cc13a8738812b 0x10de24c8914881b 0x126417184ed0f61 0x25642ec8952898f) (w 0x1f8c2ec87e08d97 0x19841b08a748f3f 0x25ec3a187ad08fa 0x31240eb81dd1242)) (q (w 0x3fc24c82e31606 0x198641a89251146 0x1aea3d6c2ab103d 0x2e7a35dc2f305de) (w 0x2dc4b947b18642 0x1a2205bcb6d132e 0xb4a018c31d0062 0x13b441646bb8d76))) (q (q (w 0x20544be87728f83 0x3fc2eb87dd0352 0x1f8655b88a51506 0x26744b9870d0071) (w 0x128425184068073 0x65c29b85390292 0x3ec07a8969141a 0x2c7c2eb870d0e2a)) (q (w 0xe14189414980f2 0x1ce0398314870b 0x1414191815b11be 0x2382203c1b31126) (w 0x2dba416c1cf0486 0x191c14e800b046e 0x122241cc82d074e 0x8da244c1dd06ce)))) (q (q (q (w 0x12a470c3131522 0x18221c5c6390716 0x108a48ac5a304ea 0x22142e24423927e) (w 0xc843e6497b9786 0x96619082588f9b 0xd244cac5df10d5 0x12f42ce811f0aa2)) (q (w 0x1ce417d8b79184e 0x267e2b38639051e 0x2c43588910539 0x20e411b85e5001e) (w 0x20e612c8567062e 0x2de24d3c5f1134d 0x158c5e183cb10d6 0x18e40e685c70692))) (q (q (w 0x2ef43b249b78096 0x24cc219874093af 0x1a3451e892f09ce 0x1f3619087cd04b2) (w 0x8f432285ef06e1 0xc8412c831713b6 0x1ce418e88388bdf 0x17bc4cf81f70bb2)) (q (w 0x284c2e389889073 0x193c3cb830d0b02 0x10cc00286170712 0xfc41ca8b910402) (w 0x19bc499829d0c56 0x309c33586070c12 0x30461982fb0b46 0x23dc238827d1072))))) (q (q (q (q (w 0x193e49588db0bde 0x185c58882bd0661 0x2bf452e870d0866 0x2634499862b0922) (w 0x19ac33786e70dd2 0xbec2d18255184e 0xc5418c842b042a 0x1a8403e89310c9e)) (q (w 0x1a8c47b88a50fba 0x14bc51f819d034e 0x19c1088471012a 0xc845c6464f9396) (w 0x20e60fb89148dd3 0x26262f784db0dd1 0x237c44884c514e1 0x20e44c48c33141f))) (q (q (w 0x24ac46d86a11262 0x193c29384070d46 0x1fca327c2111396 0x240a381c70309da) (w 0x2c7a3f9c89f15ca 0x1f6c24c84010eb6 0x1c0a3adc9251146 0x1c0e3f9875b134a)) (q (w 0x8da3adc59901ad 0x96427280650b82 0x1a2c18a868d0aba 0x224c282832302b6) (w 0x26ac5948b6c8abb 0x289e60881969433 0xeea327c64f0805 0x190c27280650b82)))) (q (q (q (w 0x56c345804f0d1a 0x19644985050646 0x28342fe87230a75 0xcdc389871515b6) (w 0x6ec16843bb87fe 0x1706003800d09cb 0xbdc56b810917d9 0x14d629a83368c87)) (q (w 0x30cc5f086470255 0x24c441c89890856 0x272c35188db0d42 0x25429780650366) (w 0xa4c56b821108e2 0x14ea095c64f05ee 0x131460e85f113ae 0x804103866f0922))) (q (q (w 0x1c8e0eb82f700ce 0x17bc2f889d70a71 0x19142738517069e 0x2f8412c89f50d1a) (w 0x19c18b82150e46 0x1c8e0eb82f715ae 0x12442628c1d134d 0x1ce410082070cde)) (q (w 0xbdc56b87230642 0x1f444e47238512 0x19c39188f70fba 0x7dc304472383ae) (w 0x190c39c89f30402 0x236c35089310bde 0xb5c14487230d46 0x6740cf81a705a6))))))) (q (q (q (q (q (q (w 0x2b5c09581a50a4e 0x193c108809505ee 0xa5412c856a8257 0x96654483150e72) (w 0xd6c1ae851714b5 0x96619082588513 0x532095c12b0805 0x72412c414d810e)) (q (w 0x306417f890484b3 0x20fc275874086b7 0xd6c5138847106a 0xd6c3e2883686b7) (w 0x8a42d5837107e2 0x186c1898583047a 0x10b423084ad0c3e 0x240138029091e))) (q (q (w 0x28ec099839d008e 0x2f540e881c9039e 0x14bc25b866d1402 0x13ac20081928053) (w 0x2194329801510b2 0x3a40858a451482 0x54c0bb852f0052 0x2f540ad831f02ae)) (q (w 0x4e451d83030366 0xddc2d54029833a 0x18ec0078041014e 0x2dbc14e81690dc2) (w 0x7440e481cf0626 0x5de33681a9033a 0x26c247849f06f1 0x9040b480050ec2)))) (q (q (q (w 0x6740bb8061047a 0x26e50084b70352 0x5de48286931201 0x254404383a50f05) (w 0xeb20c9c9231082 0x64c1adc73117a2 0x93c1b085cd02ee 0x187c03680a7091e)) (q (w 0x2dbc14e81690dc2 0x67409c81cf0626 0x161425b866d0352 0xaac407424f9402) (w 0x227c466885711f2 0x1cc21d6cc191062 0x64c059c3ff0166 0x123c1b083ad0327))) (q (q (w 0x93c03081690ec2 0x67409c809b0b2a 0x28042c284b70352 0x30c073409b80ce) (w 0x93e1aa80410266 0x39e061846f01cd 0x23fc48085cf02ed 0x186c2ab4177920a)) (q (w 0x64c1b0848f0b06 0x7d430585ab02ee 0x93c099803d0152 0x19c04d82450496) (w 0x16140ce81390392 0x12dc33680e71402 0x210204dc1cf0352 0x16140bb80b302ce))))) (q (q (q (q (w 0x19c14e863b0f1e 0x5de33681d1039e 0x20fc51683a50091 0x1d644238831106a) (w 0x2bc1f885390f7a 0x16c0bb8a91048a 0x4940b4800f00da 0x4e404d80e9020a)) (q (w 0x280425b81a9033a 0x30643b189048093 0xa7430e85ca80db 0x26e1898b6f17c6) (w 0x182c2d58577091d 0x93c09980a9014e 0x4140d481c9039e 0x18c2e2816901a2))) (q (q (w 0x8a404d8ae10496 0x73c0d480e7033a 0x24bc0438770814f 0x20dc48d88f7102a) (w 0x280433680a70092 0x28ec29789c7096e 0xa40d4819d0272 0x65a024c09500ce)) (q (w 0x204427d80870c62 0x242447989191066 0xa40d480490a46 0x4ac04a8139033a) (w 0x1c6a014ca3b00ce 0x227c3eb80c9056e 0x1265ea8c19120a 0x17f44ad84eb1245)))) (q (q (q (w 0x263450687850a72 0x19c2f882550dda 0x1f9c27587da814f 0x39e5bf87328193) (w 0x39c6298101091d 0xd641a784ad0c3e 0x168430583f1084a 0x2f5451d8049014e)) (q (w 0x14bc25b8067042a 0x165449840e78b0a 0xadc50f892d1582 0x23dc452892f1852) (w 0x12dc500866d01ce 0x8545ea8a3b0a5e 0x21fc01a40e780ce 0x244412a82b7131a))) (q (q (w 0x242447988a11232 0x90c11480e70a46 0xc5410a823d044e 0x69418f8bd5062e) (w 0x28ec033812b012a 0x1e3201ac029039e 0x242447987d9138e 0x39e0d9852b0a4e)) (q (w 0x28ec0958095006a 0x2dcc318895a806b 0x248c420881d010e 0x11bc06241018166) (w 0x4cc2668764824b 0x64e1f880a90a72 0x4140bb8bf3010e 0x106c099875701d2)))))) (q (q (q (q (q (w 0x16543058bdf0152 0x19c036810104e6 0x18ac5008585034e 0x6a425b866d024a) (w 0x21c2178b728153 0x20dc48d88f7102a 0x19b431580a9126e 0x19c29789c7096e)) (q (w 0x2a60d381a91476 0x64c489854f0c15 0x19b42c281250166 0x20cc04381a90cde) (w 0x12441da4177834e 0x246440884fb02ee 0x2a4291890911e6 0xd40d4832f0d8e))) (q (q (w 0x19c09580950052 0x2932014c1cf1476 0xea442340358be2 0xb6c51d89f08153) (w 0x100450840298052 0x20740a0892282ef 0x6763da87308327 0x17c44ad82ff1245)) (q (w 0xfc4172860a83eb 0x93e3ac87b30a72 0xa761f883b70c15 0x14c01182ff0001) (w 0xa741f083e3067a 0x2ec315824f1542 0x8e18d877a8003 0x168c13b800110f1)))) (q (q (q (w 0x65c2c280b303ea 0x4e40118c110332 0x5c41818c11032e 0x14e3c687ca8003) (w 0x19c0248bd50002 0x6c35e87468003 0x284c3ac84a703fa 0x115c1c087390d7e)) (q (w 0x125c18986d512d2 0x4e40bc81971346 0x195c33d401b8802 0xc5c39c817f0426) (w 0x4745e2801b0632 0x65c09c80228037 0x1bb42d18a79110a 0x6c10a8255014e))) (q (q (w 0x195400080c90152 0x12dc336856517aa 0x69450080490b0a 0x5e418c400180ce) (w 0xbec39c88850626 0x12dc2b2800105f2 0x28ec09580950a5e 0x95a000c1a50052)) (q (w 0x1bbc4e183390982 0xe0410d401b8e2e 0x14e429d83c309ea 0x1ccc3b283e107c6) (w 0x20cc3ec84010036 0x242c47988a11232 0x474000852311a2 0x2f5432a8a3b0256))))) (q (q (q (q (w 0x60338095034a 0x2294024c01b0d1d 0x2f5400080a7906e 0x28ec0338095034a) (w 0x28ec095809501ce 0x19b4315806c8003 0x123a036c4b71662 0x41406880a986f2)) (q (w 0xcba05dc169000a 0x2ec52180c98e72 0x168c2d08595100e 0x280433685850202) (w 0x32205dc4b70aca 0x2ec17c82fb0386 0x271c25b856500da 0x2462036ca3b0a5e))) (q (q (w 0xbe418540bb904a 0x1b429188110176 0x2b2c5e6406d9476 0x242441b88f70a46) (w 0x40d481a700da 0x19c09580950052 0x1c2c50540019476 0x1f6448381a50802)) (q (w 0xa648488f30a5e 0x13ac036c2e30291 0x233442b88f90fae 0x2414418889f1206) (w 0x1f9205dc52b1832 0x1d92064c40115ca 0x32606485390036 0x1f44451840105fd)))) (q (q (q (w 0x1b43f340d18192 0x21dc4b089271162 0x1b606888ef128a 0x20a4068cae51089) (w 0x1b65ea806d01cf 0x13ac4928ae51145 0x258457288b08203 0x14ac05d806d0202)) (q (w 0xa42958bd5014e 0x2f5402440299476 0x148c29388a11066 0x2bca014ca3b0052) (w 0x4ec09e80fb07e6 0x28340cb81990a72 0x1c5425084a312d2 0x13ec148806d8e1a))) (q (q (w 0x29bc40880871742 0x228448c8833122e 0x2344485885b11e6 0x20c07a804c814f) (w 0x1c344b48197032a 0x203c17181411742 0x227c48188cd10ae 0x13660c89051062)) (q (w 0xb8c148806d1741 0x247442f88d51026 0x21cc3d6406d924a 0x1b457288eb1282) (w 0x1964457406d810e 0x25f45b9406d80da 0x249c458882105c6 0x1b6043806d12c2)))))))) (q (q (q (q (q (q (q (w 0x1b442386591089 0x29c29189c7009a 0x6a40d38a611476 0x47451d80010052) (w 0x6033812b012a 0x241a014c4070a5d 0x69429388110552 0x23cc3ec84010052)) (q (w 0xa6000812b012a 0x2f544188049113d 0x273a026c0670a56 0x229c3478a790dde) (w 0x29e3c687d080db 0x2f54029806d00cd 0x1cc18b405380ce 0x65c5f9406d8646))) (q (q (w 0x169c376835f14f2 0x177c17d8a0104aa 0xc4c4708885042a 0x4e40a9888f0f62) (w 0x1a2c346864500da 0xc8c026805309ce 0x22442b281b317aa 0x25401484b70a56)) (q (w 0x29a014c00100ce 0x2c7a026c0670192 0x20a442287cb02ee 0x19c3f98bd5009a) (w 0x14e48e84fc809b 0x14c1d28ae50d95 0xcf41e184570702 0xf841f1853b0e6e)))) (q (q (q (w 0x6c39987650f22 0x6e2e686730802 0x286450e853307c1 0x10c43cf83a5132e) (w 0x6c3f287db05c6 0x27aa00dc4e70d1a 0x1ccc3c8896d0e6e 0x228c20087510b9a)) (q (w 0x139c346801b0fa2 0x15743f9804d01ce 0x6cc5ea81710646 0x1cbc58f401b80ce) (w 0x22843ec89170802 0x6c295852711e6 0x409580950052 0x1f4024401b8d46))) (q (q (w 0x30ca014c7dd11ee 0x236c49581f70bce 0x1e94575866e8093 0x5ec24a85a10bde) (w 0x1a8449880490d1a 0x25425b88910052 0x229446d892b00ce 0x14ac0d98323106e)) (q (w 0x4095801b1212 0x2c7c372870c8053 0xc8c0148ab7126a 0x14ac03e81b3106e) (w 0x242447b88a50fba 0x19c09580950036 0x262442e401b8002 0x24344698a0f1072))))) (q (q (q (q (w 0x16142c0890e8053 0x17f40eb81dd06c2 0x2a8456d825707c6 0xcdc3868713131a) (w 0x21c014891307fe 0x23cc450852f1066 0x14e41687b0809b 0x1b60d381a90759)) (q (w 0x1784114809b0d11 0x414061803e80e7 0xc4c18a8169110a 0x2244291818b1522) (w 0x14c346403f896e 0x2a342c280b309ce 0x12dc21882db1402 0x65c276806880a7))) (q (q (w 0x64c4918951010e 0x145a04dc81d1082 0x9cc322860b0836 0x29e37489db0bce) (w 0x26a034c06916e5 0xfc03980a700a6 0x12dc44885230512 0x16145788c30807f)) (q (w 0x2b6c50685fd0a72 0xffc19b87130e2a 0x24ec163895680a7 0x2394420892310da) (w 0x70c18c4073903a 0x14c039409b910a 0x26c17d8a010b46 0xfc190818b0302)))) (q (q (q (w 0x12dc144889100da 0x69c0d4804d0a46 0x13619080a6807f 0x1f1201fc6a3007d) (w 0x14e41b85231596 0x20e4619842b014d 0x224402986a11262 0x20dc29184b7010e)) (q (w 0x242449588db11ee 0xfe0d381a9007e 0x392029c3f30311 0x14da036c4f909ee) (w 0x1ab4036853900a6 0x6640cb86cf01f6 0x1c3438a8969141a 0x20cc4088087066a))) (q (q (w 0x23cc450891714de 0x2344485885b1212 0x23da029cab700ce 0x2adc0d481a7075a) (w 0x1ce4b58b7280db 0x29e043881f124a 0x2b9445180731011 0x2adc0738087014e)) (q (w 0x2f32039c0670a46 0x1cc03640a78282 0x6a40d3803f00a6 0x25403380010036) (w 0xe6c0fc40018256 0x81c25b84ab01c6 0xbdc500810d05ae 0x17c42fe89008037)))))) (q (q (q (q (q (w 0xc7c00d8bfb08ea 0x1d44103879117c2 0x6cc33682d70b0a 0x2d9c25b810d1402) (w 0x23cc47b88cf0a56 0xbdc56b812b012a 0x139c29c403f8002 0x1d440a680570eca)) (q (w 0x694297883302b6 0x2424200891905ee 0x6cc0198a0a80a7 0x24643ec840100a6) (w 0x6c5fd40339212 0x2d9c25b81b30cda 0x4ac04a80330a56 0xfc033800105ee))) (q (q (w 0x694032852e8067 0x13b40eb8a9480a7 0x149c0cf890705ae 0x1f402981b31022) (w 0xa4c48487d90802 0x11d42d5405385ee 0x123c1a186d90af6 0x81c00d83230896)) (q (w 0x28040d9829505ae 0x148c5b384b7021a 0xcc029801b8a56 0x4ac04a8067007e) (w 0x417b8ad70526 0x28ec00d8ab88067 0x2b5c149812b0066 0x27ca00dc00105ee)))) (q (q (q (w 0xb5c3b4866f0006 0xed4074849105a6 0xeec48982f71336 0x6a440882f71232) (w 0x19c0d38833010e 0xa41dd89128067 0x23cc55c852f0066 0xbdc09580951212)) (q (w 0xa600d81a70002 0x12ac2bd844b091d 0x494099803d03f2 0xa5433682d7040e) (w 0x2d9c25b810d1402 0x6c0d480290a46 0x600082f70526 0x6e14a85550059))) (q (q (w 0x1aea000c0010805 0x270c5b940298f62 0xf619086ba8067 0xbcc13a8ad305ad) (w 0x14e5f086ba807f 0x3b202bc14b016d 0x14b429288a30c66 0x3fc4ba87d280db)) (q (w 0x1ce0338b7d00f2 0x1cc4e280ed1135 0x400e806700da 0x24b41f3812e80db) (w 0x8540ee85d90b8e 0x310461d8acf125e 0x1f7449880ff00f2 0x28e435186a1114a))))) (q (q (q (q (w 0x19c108806d147e 0x1b62928001003a 0x6cc0368a1b1395 0xaac405406d8a5a) (w 0x213c45988bf1176 0x115449340739136 0x256033807300ae 0x271c04a87ab1149)) (q (w 0x25600e80671476 0x204c07f813f12e5 0x13b438240b79146 0x1cc05b80570296) (w 0x15e29280670d46 0x10b416d869906e9 0x76431c86271892 0xc1c184893304fa))) (q (q (w 0x28cc37b8a5d1666 0x22f455f86d10da6 0x2364452891b1596 0x25402b892910c6) (w 0x15e292801d00ce 0x210a039c6a308a9 0x2a043f582850c72 0x30d42768073108e)) (q (w 0x20d4401882b0d46 0x6a402b88371052 0x4292852d00da 0x22f46088a6880db) (w 0x1ce0c78bd51136 0x2560c78bd501d9 0x2de44f80dd08ed 0x132c0c78bd5012a)))) (q (q (q (w 0x2ec04a88a48177 0x27ec1b08c068177 0x27842ca8581125e 0x7745288a13125a) (w 0x29a456786d503ae 0x23dc452876b1262 0x1cc05d86a30d42 0x740c7852f17aa)) (q (w 0x2e3c2b940738422 0x1614496836703ba 0x2ee2ec89fb025e 0x30e0ee84291765) (w 0x3265998ae9030d 0x27458a89330c56 0xfc4061892d0b2a 0x2b8c49785d90176))) (q (q (w 0x1f4293891b028a 0x1f7441b8931102a 0x24ac46d88f7114a 0x28e435186a11436) (w 0x19c10880731396 0x1ce0368001003a 0x2024043813f0f89 0x24cc13e838a8177)) (q (w 0x24bc59983070bb2 0x28d4368821d1466 0x24c4043813f178e 0x229441b88150ed6) (w 0x28e435186a111ee 0x69c29789cb1476 0x19c03680730352 0xb8c2eb406d8002))))))) (q (q (q (q (q (q (w 0x23240f087d280e7 0x1f6a061c89b1056 0x2afa039c92500e6 0x149407f80731822) (w 0x315a039c52d01a2 0x228c41487d112d6 0x14b42928ab700e6 0x20dc3f0891a80e7)) (q (w 0x149429680c300e6 0x740368ab700ce 0x2dc45240738002 0x14bc5ea84cb012a) (w 0x25600e8ab7031e 0x1f2c41b84990b15 0x24d205bcbd5108a 0x149c38180c395ca))) (q (q (w 0x228a05bc0b7034a 0x149c068c8091102 0x22944148a73034a 0x19c0398095016e) (w 0x1b455b8001003a 0x232421b880a80e7 0x1494033866112ea 0x45448d409581fe)) (q (w 0x149455b8095117a 0x229453980d0812b 0x256292801d012a 0x20dc41484c71069) (w 0x149404a8803108a 0x1fca04acab7003a 0x2de55b80ff02ce 0x2dc44f80bb1135)))) (q (q (q (w 0x2540738ab7003a 0x2adc03981a9034e 0x1b6000806700da 0x185425e8349023d) (w 0x1ce56b8a8d0c72 0x203a04ac27d1501 0xc1a05bc8f5028a 0x2ee03e82571612)) (q (w 0xe2068c20d04ed 0x1b2429a4039812a 0x22442f94095933a 0x95c43581d7151a) (w 0x8544978a5118d2 0x315c61d8c410daa 0x37646d82f700f2 0x3960248a151865))) (q (q (w 0x260c2f282a70d11 0x191c4488c6310d6 0xbdc41c841501ca 0x3743ee40e791b6) (w 0x19c2928a3f01ce 0x2ed40008a391476 0x24c455b82f70d3a 0x122076c6a30d42)) (q (w 0x28ec345868d18aa 0x80430440fb956e 0x30cc02585a30be6 0x3ec19383250092) (w 0x2adc17b8a3b0a0a 0x4a44f9866e8203 0xbdc16982d10766 0x205409f8b8a820b))))) (q (q (q (q (w 0x23dc29780870202 0x28e4033818f01da 0x24c4082827d0002 0x272c55b86a30d42) (w 0x75c05d40ed80da 0x28fc16b87dd028a 0x149c0cf81a711ee 0x286c41b88150a5a)) (q (w 0x24c4082827d01da 0x28e435186a105ee 0x403389cb156e 0x1e945c8406d80da) (w 0x2ee2ec85c7060a 0xb5a076c7390301 0x95c19c81d705b6 0x22940ec83068203))) (q (q (w 0x41646c88631252 0x75c082810d03d5 0x22940868100822b 0x45455b893515ca) (w 0x28cc528870d04ae 0x1b4436a89691872 0x23dc48d814b0d56 0x19c5ea8b43117a)) (q (w 0x148c294852b0002 0x29c405410180da 0x29e35188b71176 0x116c05c83c718ed) (w 0x5d44bc85390a6e 0x1b3453c8a0d02e6 0x2dc40784ed132e 0x233442b88f91832)))) (q (q (q (w 0x14a4041808700fe 0x308a03fc6a30a46 0x29c291807f1822 0x148c294800100ce) (w 0x1fe08081a900da 0x3941d083f107c1 0x224402489a10b8e 0x20e29488f7096e)) (q (w 0x28ec3508931156e 0x85410e892f132e 0x29e45198a130612 0x21c35586d10daa) (w 0x22f447b891b1596 0x19c08081a900fe 0x1b429185290002 0x45a188368003))) (q (q (w 0x2d6a000c06d0a56 0x1b631c8a8d16b2 0x1fe18987b11109 0x2a2403f882d0e71) (w 0xd241a1857c814f 0x25ec1148962816f 0x22e2053c09d014e 0x134a05cca8d097a)) (q (w 0x2a2c5058aa70782 0x89c18b410189d2 0x1b1c11485c48253 0x4b423480c48257) (w 0x1ce404d40c5826a 0xc5c12081828137 0xc7c0944133863e 0xb5c01380c48253)))))) (q (q (q (q (q (w 0x5ba062c1090766 0x19b209dc003000a 0x74c4358041104e 0x526139872a827b) (w 0xc9409e85130d15 0x19ba09ec2f90c8e 0x536435835f0b42 0x4da0adc5a30cdd)) (q (w 0x5341aa80e3008e 0xdea023cad710d6 0x56c023413780b6 0x5c617b8ad710d6) (w 0x31140b7844d026d 0x276209bc5250276 0x38c62f40cf819e 0x2b5c435814d008e))) (q (q (w 0x11e0b8840b05ee 0x34630580d10c0d 0x18d42d387391305 0x4b209dc2f715ae) (w 0xb3c09a416f81c2 0xd7c31a839d1306 0x21ac337866d0c8a 0x1a320b8c2f715ae)) (q (w 0x5ce19385130bd6 0x19bc336813b1409 0xbdc56b886b1122 0x2a3410385f28277) (w 0xc9402a41758cde 0x1c0dd405581c2 0x2a340ba85f3001a 0x1ce42e040e195ae)))) (q (q (q (w 0xa7c1038c2682ef 0x61409182d305ae 0x5dc20581c500de 0x144c17b8ad701c2) (w 0xb5c102812c80df 0x1bc06f81030022 0x5c430a85f280df 0x73c0e4832702e6)) (q (w 0x5ba06fc2f715ae 0x102c16b8007004e 0x6fc27240e18212 0xb5a084c15902aa) (w 0x2b5c0374123840a 0x4f402a406f85ee 0x4ec070810900de 0x141417b8ad701be))) (q (q (w 0x123c001837880ab 0xbcc60240e18772 0xa5435d410980a6 0x17841938a3c825b) (w 0xbbc1468b6682ab 0x256043809482b3 0x4f441c841501c9 0xe1209ec8db1256)) (q (w 0x2e7436a827d14a2 0x23820b7c0ff14d2 0x2d2a0b8c0c10bb2 0x11d40238513081e) (w 0x1144496404785ee 0xb6c0ee8a5d00e6 0x29a40b78acf0da6 0xc8c09e87dd00f2))))) (q (q (q (q (w 0x63c297890901fe 0x165461381a080e7 0x2b3c16d81dd125a 0x242407f80790662) (w 0x10ac0b880e482df 0x20e420a804d012e 0x2974386816f0fba 0x20543b986d312d2)) (q (w 0x28ec350893100e6 0x4297891b1396 0x236c4958067031e 0x2d0c48488a5126a) (w 0x11f4353892c809b 0x1f74248820107ee 0x168c41c866f0c12 0x2624619807385f6))) (q (q (w 0x24c452e8a130092 0x1a8436986d5141e 0x21c0b38a691476 0x3fc026852511ee) (w 0x24a4033811d114a 0x242446d892b11b2 0x11a026cb43126a 0x103c06840478646)) (q (w 0x237c37480490276 0x1b4455384d109ce 0x11c40a8acb16e6 0x39c21987dd00f2) (w 0x1a8403689311266 0x14bc48d89cb1476 0x24ac033818f0002 0xbdc149890911b6)))) (q (q (q (w 0x11e0268b43126a 0x140c1d789b90891 0x4ec0b2835306b2 0x3144c4804910ca) (w 0x1a8450780651262 0x11c29289cb1476 0x402682f70526 0x2d0c49a88db1256)) (q (w 0x41412b40478d62 0x4f43ee80791876 0x24dc292891b0296 0x265c3508931156e) (w 0x29e45198a510e42 0x44de86d10daa 0x149448d814b00ce 0x24244528047117a))) (q (q (w 0x7a409b404d9686 0x17cc619806f16be 0x1a3404483d107ae 0x4ec1a985130d16) (w 0x24ac17b80df0c2a 0x1c8449b840311b6 0x2d0c023818f0002 0x2ca42684065809a)) (q (w 0x2e2036c4330c2e 0x272c1628ab705b6 0xc1c184893303b2 0x24dc51986f71666) (w 0x1dcc39086d10da6 0x218c494806701fe 0x246c0a5890911b2 0x205402388bd0a4a))))))))) (q (q (q (q (q (q (q (q (w 0x24c2032cb4300ca 0x24ac4e580dd0d42 0x25e292891b117a 0x39c49886a10ab5) (w 0x19c17b80970fba 0x22f4292891b1256 0x2e455b80388173 0x229439089370073)) (q (w 0x149448d814b00ca 0x1965a18047117a 0x1344e58057156d 0x2ac3ee404d808e) (w 0x17cc1008205012e 0x219402d80610756 0x5d4037817d019e 0xbcc20588db0276))) (q (q (w 0x19c19383251866 0x25cc2fb8a8080af 0x30cc1798057156e 0x1c8449b8327064a) (w 0x149448d814b0002 0x1945a18047117a 0x52c01c4057809a 0x15c19585251236)) (q (w 0x11c45e8065009a 0x28840a640399686 0x236c49585030a02 0x30cc0248072809b) (w 0x24a408e8327064a 0x15e46d892b11b2 0x87431c8701125d 0x4fc5998a351266)))) (q (q (q (w 0x13407d8057102a 0x28cc52e8a130e1a 0x1b4c36a89691262 0x2adc34e86a10da2) (w 0x21c0b38a691476 0x252026c8a501fe 0x2adc04a40579476 0xc1c57d825680cb)) (q (w 0x1b4436a8a3314a2 0xbdc40a813f032e 0x236c02b806500aa 0x14bc47b804d010e) (w 0x11c45e818f0072 0x40338b431212 0x144c17d814c8073 0x17bc3468c330a22))) (q (q (w 0x65c40a8139146e 0x22f446d892b16e6 0xe22023c0490ce6 0x4bc215804d972e) (w 0x75c0ee892d15ea 0x11c36a8a5104ae 0x12dc49888910092 0x24ac4e58ab70d42)) (q (w 0x21c291891b11b6 0x229445e852911ee 0x2d0c03380390422 0x14a404a88f6808f) (w 0x27ca02bc06700ab 0x24c409a82d7004e 0x1a8425b82f71402 0x15c013c10d156e))))) (q (q (q (q (w 0x45a18039008e 0x17841dc85c6808f 0x148c29481730452 0x196541843a80af) (w 0x24bc2e68c29174d 0x95a037c09d147a 0xdac37786b9022a 0x1bc49982850d1e)) (q (w 0x21c15b892d0cf2 0x246c0a5852911ee 0x95a037c8a50a46 0x1340974073985a) (w 0x1cc0eb81dd125a 0x12dc44889310092 0x24ac0378ab70d42 0x21c291891b11b6))) (q (q (w 0x1be452852911ee 0x8e4496809d1265 0x24bc45282b70cf2 0x2abc041407395c6) (w 0x8fc40a80bb16e6 0x26846198327048a 0x1a8425b88911262 0x2b8c4978073156e)) (q (w 0x14a447b808700de 0x1be291891b0296 0x4037802700a9 0x2d0c01c804700ce) (w 0x21a451540278422 0x16fc4cf83128073 0x11e51e81cd0bc2 0x15606089951121)))) (q (q (q (w 0x139c2da83f50e81 0x18e451e804f0b9a 0x152c2ba406f874a 0x3140e0845c80e7) (w 0x5740f981c68107 0xc5454888e10aa2 0xa542c48b65005a 0x6fc0e386ba812b)) (q (w 0xa4346409782da 0x1b4268827d09ce 0x702014c4331512 0x574223855103e6) (w 0xa545b283151522 0xc44041406d8a4e 0x149c296815102c2 0x20e08382d30526))) (q (q (w 0x76a05ccc4f0259 0x197437340c187f2 0x37617d815a819f 0x26ca06fc1dd148d) (w 0x4c36e40e590d2 0x11bc09840e7801e 0xbdc435814d0cda 0xdc5a7805081f7)) (q (w 0x146347846d0dde 0x1c92082cb13113d 0x45600680070022 0x68c347807714d5) (w 0xb4c16b830f03ae 0x4de58e845c825b 0x4ee1938325087d 0x38e25e80e30261)))))) (q (q (q (q (q (w 0x3400380110e39 0xa142198618827b 0x1dc09381a2829b 0x9f416b81d704ae) (w 0x49e19982db05a6 0x56e09786350711 0x1a3c3778717024d 0x1d120aec107024f)) (q (w 0x59e56b86810bbe 0x5b62e2823f0469 0x188c31280d30be9 0x188c141862481a7) (w 0x5c61e6835e82df 0x17342a587890d0d 0x30a410e86fb0b76 0x5e631f891b11ee))) (q (q (w 0x17342ec86fb125d 0x5b413f892e82f7 0x5f618188890d12 0x177c2c2886b0cd1) (w 0x1bec498892f0bf2 0x152c0be85cd02f6 0x61c0a682850c56 0x5f644488db1256)) (q (w 0x152c2c280d3184d 0x5fe31c870f01be 0x8740bc89e50b75 0x24b404e892f1852) (w 0x5f4499863902fe 0x1e144d68b2b15ce 0x24244ce8b251492 0x246c181888911ee)))) (q (q (q (w 0x33c1294179914a 0x33e614821d0a9a 0x5f62e183cb0d19 0x24bc2ec816d0eae) (w 0x24b41c381dd019e 0x60649983031112 0x171a01cc5950071 0x191433785ed100a)) (q (w 0x1d7c0264185962a 0xbec5e48c3303ae 0x1ae4044818505b6 0x27ec3cd8b1508da) (w 0x152c2ab814d0bb2 0xa140c085950072 0x242446d892b1266 0x28a4006404d9236))) (q (q (w 0x21ac1dc83f11122 0x20e41d083cb07be 0x12c49787dd0b8e 0x5ec10a821d00fa) (w 0x287459b825304ae 0x1ddc3ba876f0dde 0x24ac1b381dd02fe 0xc0c47b891b11b6)) (q (w 0x2c540974089914a 0x16541d8886b0bca 0x13431c8089125a 0x24ac0bc86a11262) (w 0x2294484888911b6 0x22655b80c2809b 0x14b429588a5009a 0x2d0c01388370a4e))))) (q (q (q (q (w 0x41c0938888809b 0x49e01c892c8187 0x236c4978557019e 0x5f2067c9331112) (w 0x43c0bb416d82da 0x56c0f4888b0ebe 0x41c17b82d70b2a 0x33c1c3816c821f)) (q (w 0x312067c5e50606 0x309c02589f3092a 0xd4c2f2810f019e 0x24c416b80fb03ae) (w 0x30c55b86a105ee 0x24ac000804d020e 0x149c296852b11b6 0x1360138b43106e))) (q (q (w 0x85449781370345 0x9fc2a5813901d2 0x534599832d136a 0x14ac4848433050a) (w 0x2924573868f0d72 0x30e29685271236 0x1b6c49681b90e1d 0xb7c49786a9080a)) (q (w 0x85410e821705ba 0x30c49984630876 0x14ac48488631252 0x2c944d6899d0f66) (w 0x2294444852d11ee 0x28ec49b800100ca 0x2d0c0138837009a 0x20dc444800102ba)))) (q (q (q (w 0x2d0c0268a3b004e 0x1960b0845c809b 0x14449780c3842a 0xe1c0ee8489006e) (w 0x242429688f7125a 0x31629389330a56 0x14461981d70789 0x139c09c88df0f9a)) (q (w 0x155c614874109aa 0x265c0488433125e 0x23dc293891b1266 0x31429589090a5a) (w 0xdc0618050819f 0xcb2061c5270a5a 0x29a07dc2bb057e 0x19aa053c92b0856))) (q (q (w 0x2bd42ce88690cb6 0x33c02a80a705f6 0x10cc5248ae7018a 0x246c46d892b1266) (w 0x2424452852d0a4e 0x37c49640cf8a56 0xbec61385850b3a 0x26b4595806f0856)) (q (w 0x2f044db406f964a 0x77438781670eee 0xc84496854b05f6 0x11c04e80170856) (w 0x18e4037892f00aa 0x242446d892b019e 0x23dc293891b0a56 0x49a037c8a50a5a))))))) (q (q (q (q (q (q (w 0x236c49785570912 0x24cc47b89091112 0x17e42c280e4819f 0x33c06fc9310b9e) (w 0x229446d892f0aae 0x30c07d8332819f 0x246c219868f0e2e 0x39629589090a4e)) (q (w 0x178c0a48b91025d 0x13144358c330bd2 0x318c1d882f905f6 0x3ee46d892b0b2a) (w 0xfec19982df0abd 0x2122087c5f90bfa 0x3ec498810f0b0a 0x184c140862b0c5e))) (q (q (w 0x33c072854b0c32 0x218c49980c50866 0x1e14347871711b2 0x24dc5248ae7133a) (w 0x222447b891b00de 0x14b42938909114a 0x271c33e40c58a56 0xdc02885b302a2)) (q (w 0x1ecc29381dd0e1e 0xde59289ad133a 0x33e46d803901bd 0x94438c849300a1) (w 0x225c1f0836906c6 0x24c42ca860707e2 0x2eac2e685d3043e 0x33c2a585b50b76)))) (q (q (q (w 0x24a46148037125a 0x26743c2809110c6 0x265c50e8b251656 0x23dc48d806f126e) (w 0x149c48488a51112 0x30a01bc52b0a5a 0x26b40ee870f0a96 0x8a40b84051964a)) (q (w 0x18ec0eb883b0f6e 0x24b42aa80170186 0x31401b892f00a2 0x14b447b88db1256) (w 0x14ac48488a51112 0x85409c8b1a802f 0x2bf412984d50c32 0x1dd43b786ef0122))) (q (q (w 0x10cc2a6870f0eee 0x124551403783ba 0x18e46268623023e 0x24b42a880371266) (w 0xde497891b1212 0xbec024842b0d11 0x155c613863905f2 0x30a401b80390b2a)) (q (w 0x23dc44488db125e 0x30cc41c80d0806f 0x1d5c2e182290792 0x236c49580551642) (w 0x168c61340498bb2 0x11e023842b05f6 0x1e5c03e83611589 0xfc430987dd0b02))))) (q (q (q (q (w 0x4bc31588390402 0x165407d80a70e6a 0x11c49983870866 0x1542ec80490a96) (w 0x28ec3508931006e 0x236c4958001002e 0x14b447b85271236 0x229402688bd1112)) (q (w 0x9c41b852b1212 0x152c06b40179686 0xc4c30e8688806f 0x5c04488a4808f) (w 0x153457f40179686 0x4b418b404986ce 0x1d5404b86a1044e 0x42401c8c5b1262))) (q (q (w 0x24bc2ab8049125a 0x14b447b88db1256 0x75c13e82931112 0xa54499843305ae) (w 0x22f408382f705a6 0x14ac48485271236 0xe1c36381088073 0x8cc58e805f0b8e)) (q (w 0x20c0d1802b012e 0xa4c16982950072 0x22f446d892b05ee 0x2e1c499402b820e) (w 0x4e426a842d0866 0xd9c1f280770346 0x24ca01cc92d0aa2 0x96403681390052)))) (q (q (q (w 0x14ac08389090642 0xa60e785271236 0x271c09c827d0df9 0x18b43a084d50c2e) (w 0x1d5419740498866 0x2d9404a81f3063e 0x24dc0248933052a 0xe408481cf0052)) (q (w 0x292450e809115ce 0x24ac4978c29132e 0x23dc293891b1212 0x2adc08388bd0a5a) (w 0x5c01589350a56 0x40138837009a 0x48c09a40299686 0x1b7c029849105e6))) (q (q (w 0xe6495893309c6 0xe414a803d0171 0x8a403240399256 0x185c13e86bb0256) (w 0x24cc1c384330c5a 0x14ac484852d1256 0xf608385271236 0x2d9401681d700e5)) (q (w 0x26b4573803d052a 0x24d40838b251492 0x14ac484892d06ce 0xe449b852d11ee) (w 0x23dc2958909125a 0x41c293891b0a5a 0x138c19080b8805b 0x9f42a585c88073)))))) (q (q (q (q (q (w 0x18b4573861712ca 0x6c4998a490866 0x4241148039126e 0x2adc49a8029005a) (w 0x22f400b81070056 0x149c484891b009a 0x2d0c49588370a56 0x15c2000c001004e)) (q (w 0x13643464017971e 0x9e10e81188037 0x1c7a014c4ed177d 0x1d4a015c21d0f02) (w 0x6da014c0290066 0x111a016c3a50282 0x2dca019c7390022 0x111a01cc4ed1446))) (q (q (w 0xacc312403d8e72 0x165425d4049854e 0x22dc4f088fe809b 0x232c4ef884680a3) (w 0x26c291885c80a7 0x196248848e80ab 0x1b60ea801102ed 0x1be45b80871055)) (q (w 0x26a039c5670469 0x2212041cbc314da 0x2565e1845d14da 0xb441d981030375) (w 0x19041d3409785a6 0x2f0c01e40a7839e 0x1c430403d8022 0x4f2061c011001a)))) (q (q (q (w 0x129448140c5927a 0x247c06140cf8fe2 0x1fbc25288c88187 0x33c1ff897681a3) (w 0x37e29885370a72 0x1b12072c3671579 0x176411a40fb80f2 0x65404384b08207)) (q (w 0x14c49341098332 0x44408981c0821f 0x48e44c83a68233 0xa345e180730e71) (w 0x205c08a40739306 0x49e15c87e8822b 0x4ea094c1570251 0x3c504412d8646))) (q (q (w 0x4ee0e88bd6826f 0x30209ec6a10671 0x4a402b40c18d36 0x4a65558ad480af) (w 0x17ba0a4c3550811 0xbd40ba414d83a2 0x1fe2b3807e82a3 0xdda0abc1d106e1)) (q (w 0x1a8c0ce415b83a2 0x5860e88c7c82bb 0x52209bc013026d 0x1a7c0594149869a) (w 0x5460e581508167 0x5820adc27302b5 0xd545ec4161864e 0x5b6121888482cf))))) (q (q (q (q (w 0x188a0b8c13f092d 0x1e45b94175868e 0x211c3f389271042 0x5e60f785ae82ef) (w 0x241455a807b1579 0x246442387e71002 0xc1c1a081fe82f7 0x13ba0bec9a9145a)) (q (w 0x278c41f417f8396 0x20604089828303 0x2142013c27d004d 0x6160898111059a) (w 0x30020c4c2231109 0x22c118418b852e 0xa545ae8b648117 0x78c12f87d4831f))) (q (q (w 0xc840b2805b0386 0x8b45f48319063a 0x10f4313405b852a 0x67e3bc835e82cb) (w 0x40a0d0c5dd12cd 0x9ea081cb21047e 0x9f427041a38d0a 0x99c1048188834b)) (q (w 0x18fc0b2418984ca 0xa5c222862882cb 0x6a65ea8254834f 0x114a0d9c54d06c9) (w 0x82c0224127824e 0x1892022c60d073e 0x6de3368b7916aa 0x6e649e88e706bd)))) (q (q (q (w 0xd241a380131729 0x70e512860a837f 0x21820e2cbd500cd 0x194c39488591856) (w 0x20fa0e7c0e90226 0x74e41a88310e82 0x1d020ecc14b09a1 0x2e240ec41db885a)) (q (w 0x2c3c41b41e192f2 0x229449787f71852 0x7d634b892683d7 0xa2a0fbc1451461) (w 0x2e2406d41f98ac6 0x23c14b81bc83fb 0x288c056408f85b2 0xf7438f42058802))) (q (q (w 0x9d413980c2840f 0x86e1e78748842f 0x87e1e783d31689 0x89e1e5834b0435) (w 0x1600280cb0151 0x270c5538207021d 0xc0c3478a8b1416 0x2642054c847124e)) (q (w 0x28ec054410f8b46 0x241428e893709ce 0x74a054c7210a56 0x32c16541d383b2) (w 0x81e2b28b568197 0x961e783d50049 0x8a633485770c45 0x152c35c80270c49)))))))) (q (q (q (q (q (w 0xe9406d802b0ea6 0xb8443840278296 0x1d02015c7650e2e 0x28bc38f42318dae) (w 0x8e634e8924846b 0x7da120c6910665 0x24bc40a8c29043a 0x30a438f883683ef)) (q (w 0x2f45e34243925e 0x23e44078831067e 0xf74611883e817b 0xe0c22780bd01b6) (w 0x134c29c85370202 0x29e4506824303a6 0x30d45458997154e 0x11c455b861109ce))) (q (q (w 0x1a2205ec52b0a3a 0x187460489f517fa 0x7bc0bc8bc305b2 0x40ac810d182a) (w 0x29640ca41598a3a 0x74e4cc824282f3 0x246a121c2710f49 0x1e92127c51d1686)) (q (w 0x1ea428b42518bb2 0x94e3dd855507a6 0x299212ac51d0805 0xffc420425786a6) (w 0x17ec09442599062 0x17640d08271168a 0x3a44c081d88253 0x6864cb89750122)))) (q (q (q (w 0x90a010c0211029 0x67449141d98bb2 0x1a844f7424391ea 0x20544988c3502fa) (w 0x32c501425f9236 0x98400040cb8916 0xca417e824513ea 0x123c22f8baf055a)) (q (w 0x147406985790aee 0x8a6114848e84ef 0xca412280250069 0x8a422f8517175e) (w 0x9dc4b882f70362 0x139c2ca825f0d46 0xb6c31c8b790cd2 0x14741818a8d0196))) (q (q (w 0x91410d40258a56 0x145c5d782a50e72 0x154410387a90c4a 0x15945468257004a) (w 0x9628e863916f2 0x246c47b8027106d 0x9c4204035925e 0x2232013c90112a2)) (q (w 0x248a114c13d0d6a 0x19c01a8229004e 0x1a2409182610b9a 0xa9439c832713ea) (w 0x154431280d30592 0x9424a85a10b36 0x2de42b2830309ce 0x19a42c28a8d05b6))))) (q (q (q (q (w 0x147405482550c72 0x21f407040258a56 0x15844bd8ae10796 0x94c10385d9147a) (w 0x2de42b28a8d04ae 0x682013c51d0c72 0x246c49888370d42 0x68412c8a0a806b)) (q (w 0x34c351824281a7 0x2a3416d80350d46 0x9c24a85a10722 0x147429580cb004a) (w 0x18e454685650cd2 0x2a418184e704aa 0xd661a8306804b 0x34e12b8253043d))) (q (q (w 0x23ec56681db1271 0x10e43798a8081c3 0x844968145085a 0x2b0c49a88151262) (w 0x686576892c8043 0x94c0698b430041 0x124405484e7017a 0x119428b8481159a)) (q (w 0x8612780250a7a 0x1efc1c781a11261 0x24d43fb82ed03a6 0xfb205ecab70922) (w 0x144c4c580bd156e 0x12045668021092a 0x2a4012853d0a56 0x1b043fa40bd89ce)))) (q (q (w 0x262c05e89251236 0x2b3455b80210a26 0x2a427384810a7a 0x34a010c0250922) (w 0x189a05ecab10a26 0x1ae4183827d0902 0x20540a280db0ea6 0x18e425788f7125e)) (q (w 0x74e35185368343 0x30d401a834109a1 0x1d6451687650d72 0x684248852b03a6) (w 0x2a401280210c72 0x3589ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033811097),(2,569517707998579937309007175827),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,3837386691972430086158),(13,1139540462795317436),(14,14362820694),(15,1094498417932353582),(16,614091709883532988582043598907),(17,1103484725190959258),(18,601705660287981833731079422011),(19,2821383229231644367572947455870692652276220054),(20,32342344752912628957028366),(21,194070312312857),(22,34156102417216046910119953),(23,1035941177416278159),(24,9335115457474271305909),(25,601707776203323071159241900200),(26,40380047003049465884667221789693927483),(27,70126220897294129324114019),(28,38689205305889981880049678),(29,1139543212648267957),(30,73450656238788712510881960),(31,72845455301567721759752337),(33,991287),(34,4888635183947949998675866315522182),(35,76473524271219437389439146),(36,133605830926517),(37,1139547611231781084),(38,1121528813870170151),(39,1139547611231649980),(40,91282533384974781815054350),(41,86447494099215536037257230),(42,564557181837802967308845678678),(43,9335110965419515945117),(45,5132051337498636936644635561001099),(46,96768768655499),(50,968389381894357081),(51,1425454),(52,32342160285471891861512206),(53,503637179181652529255790942815741739810822),(54,8412544060560386654376),(55,7600896314764337471503),(57,4929207435025917687147930578157736),(58,100949254004974105169363023),(63,76473302694095779991535784),(64,8486331036855090684078),(65,4766906060981850578606932142309532),(66,8892393607397393498168),(68,136354475016247),(69,1058442681200550027),(70,14942313105852063088706),(71,40379235612568879256106859082152009866),(72,3514715),(73,1085463728873529489),(74,71032435610616092207415434),(75,7158165463548002771082),(76,4169450606599229603919),(77,564566551271195428713596698780),(78,9335174031210683621558),(80,129758144053323),(81,9335137983717805637662),(82,1121523315976634537),(83,9335147007963584495797),(84,9298154428528460415035),(86,1288072926217846801),(89,508963939007823951),(91,15571148995),(92,601709891897159250223108923542),(93,626470506330012834728263368848),(94,23112760263494028598821349147520403493307488518338),(96,12987052816778924777545),(97,981883686357368922),(98,1080962878159519856),(100,35063091929836598069747738),(101,76473745663666922091651223),(102,119861331779735),(103,9150512885652569923662),(104,9150422813660022513722),(105,189339732078543082281544492216487145408162798818050204),(106,1508765255978467402),(107,70126220951341723301773506),(108,9335174030106943537182),(109,12765628834750780792858),(110,1121528812863299737),(111,871584749913088801013112774748),(112,73450877649252791389749339),(113,75263491412736369298186390),(114,31133086873890274500878350),(115,126456924520550),(117,9187577559523492823249),(118,626472924476817989062301679784),(123,1562793056464879630),(124,1612413468148555846),(125,284753715345052492021589286929),(126,5030639290387072949238621306814614),(128,576514084724908058),(129,76473450479738993235148974),(130,1117005969499996217),(132,708163969013848120570935500822),(135,1121528812863414441),(138,810742502202245148),(140,1022435325195247754),(141,544997683829112911),(143,9003105606939157643476),(144,3209985700644520189978),(145,9335151511563211866289),(146,134702188167317),(147,7896026205551489114135),(148,2821381867769869707158807065441795733982511249),(149,1058470169796780186),(150,1139514620849135674),(151,1121528814205984976),(153,6899861494274374975636),(155,13087531094),(157,9334993863583336865963),(158,21475762232),(161,9335174031210079281335),(163,1135041812513890484),(164,9187564041576979701936),(166,76473745654648178031829146),(167,1121530463204548777),(168,9335174016363987919017),(170,9335174031210683146397),(171,75264524556531677361733805),(172,626472622245417136849222557849),(173,9187564032778806075537),(174,508960090381475896),(175,3514711),(176,9335137975471669878941),(177,3383607),(178,1139544310817661106),(179,1008923428546789520),(181,4422065477593258662771390460035211),(182,1067478468093370536),(183,9003105606937009897652),(184,24181431293140641192845329),(185,139101979648157),(186,134156727894211),(187,708177872841365309530366246959),(188,2066283055127776673814),(189,5111736737223424341354503776206936),(190,1022612225890252600466632581146),(191,8929061902373466005673),(192,91282533294896197566447630),(194,532370438769445161236358684730),(195,111829918476942290041921591),(196,68915671633582329186009230),(197,1094492919300546707),(199,73450729886136376067539078),(200,1630397080600928354),(201,8855419025868774957083),(206,4722875442960026689592),(207,5132063720829625326867595944067266),(209,626470506071744914045481230512),(210,133605830058035),(211,1094498968694874259),(212,11142761248914890154026),(217,35063092001903540909523014),(219,75264635376617605148623000),(220,1080980472493310064),(221,873790146729820294),(222,873792345753075846),(223,133603750527158),(224,124804368777350),(225,72846414644858892733243558),(226,927837191354318863),(227,873793445264703622),(230,9335174031210683580598),(231,318540521262111692154736077740839455653947),(234,107214464712872),(236,9335137998013335986321),(240,3394610782212584628246),(245,318541518243955759350364316440427875754043),(246,968374537145409671),(250,138553095888986),(251,38884462676264129820563821101253615663),(252,1058471821144867020),(253,963870386016215063),(254,10588913034053053702170),(255,12765561280206010277917),(258,38689205310393031751581713),(259,9187577558973267247304),(264,2064608),(267,8892312527214696603738),(268,8892357580805304238225),(269,132505983885488),(274,1085496717980590253),(275,1085496717645291693),(277,74962256293719262832951494),(280,604188189753312003772203622479),(282,316941969902793790643788800031),(283,1053937981860438154),(284,136354072633434),(285,10588949062300115591190),(288,1441288232415461504),(296,1139543212648112304),(297,344406135391299944708867292377756391194780),(299,1008927827197239452),(300,8855364983771751915550),(308,842269349196734606),(315,1551068092031982467934760809660194002492923447117721338006),(316,1080965627274182828),(323,8892344074404938121361),(324,1139536614840287388),(332,8965991420966902775942),(333,837769598330101906),(337,264950301641537240492568870991),(371,8539496120686536751460354921783334),(372,1508763056686776390),(373,9187573055923462873301),(386,1139543212648169648),(413,576490991423528982),(415,282280555275775397087943393298),(421,129206173704365),(427,9298280542513911234761),(429,4169450606599229636687),(434,35063091988392191936053318),(446,1035945575865442438),(451,16242229475),(452,76473265980763713637466300),(458,136903225057464),(465,2028466291749516073564784185065478),(472,1121530463808970968),(476,981897982156300426),(478,1053962173398212746),(486,129207784546474),(503,76472970648195005167239307),(510,1121523314097201318),(518,8892357563211104788625),(520,1121528814205788361),(521,8892344068353730928655),(529,1089970077414260850),(531,1080987069898670224),(533,9335061411529963667552),(538,2170475350252355925755882562535503),(543,837768498281513018),(544,9298244509318241714317),(545,8412526042313250930856),(549,1089990970819895442),(556,7627107077052457967525339045756980),(563,8744783633163631526082),(566,3547447),(569,11437373169657520209951),(577,133055739748507),(586,9335079443521531822237),(587,2951834874649078087697),(589,157783073046542),(590,1117027414004367540),(596,75264635291046463315312792),(598,1135041812513849524),(622,7158183480145401471146),(623,1026942225639629000),(633,12765709898993713274909),(644,8412728729037172129949),(646,819754099772031030),(680,15705358563),(681,8523269561548874842287),(683,16242262243),(684,9150688575525389566132),(688,139104060121269),(690,16711983320),(710,10551947485558790660121),(711,1080994218401956012),(712,9298244509318241452204),(713,38689205310393034637303825),(724,8264843959344266731547),(726,614088687900872197106937569428),(744,102816753819818),(746,626470808782878213465190285513),(761,8929061902373466046630),(769,14832836705),(775,626472924403031017717950521538),(778,626472924476817976968210743453),(795,130307833077937),(806,1139544311555612853),(808,136355885326525),(815,284758853980834210783664201807),(824,846779546028187787),(826,131955959718017),(827,1288072927291629590),(839,3539072),(840,136351656902713),(842,1544791853705740358),(850,103916131229862),(855,72846377841457033391915177),(857,9335169526511208620205),(859,1932159147697774684),(860,3547451),(863,3481873),(865,1121529911972389045),(866,34759975017706601956188174),(869,9335169524304802873450),(881,15828256725347812728861),(885,842269349196808334),(888,1396182408629731366),(890,1085463727195668523),(891,3449143),(893,109411771653779054783848495),(895,1062978716488294539),(896,1139544862318485724),(900,6510313560),(907,3547457),(908,2028466291749516060052333485178886),(915,1116991675178483832),(916,1053922586415644778),(920,1585329197751697487),(922,1121528814205984944),(924,1026919683100868776),(926,9335169527061703000269),(928,4722848418613416312911),(933,35063091961364546388115530),(939,8707921672962785788108),(941,596756922740528242236312797353),(942,8633918497494601515146),(943,1121528813870096557),(947,576522881220706383),(950,1085494518957662409),(953,10551947485560401289245),(958,32644945174220210128076814),(961,2914918868503522131982),(963,38689574245281106233647133),(964,133605831188693),(965,9150566928848098377817),(969,8560298174177856389209),(970,35063092006408789468790858),(972,3039575),(976,8966203116541158547657),(977,132506990485703),(978,132506990485680),(979,72846340947976033335263408),(980,1139544311555875029),(983,1445725855640420440),(987,127008761258150),(988,1139543212648366256),(989,601710194387062244390360170690),(992,38689205305894379926560790),(993,1058449279075721355),(995,103367400792108542938767439),(999,8264979098123574673466),(1002,1094477526137757862),(1020,69518842685763405895426071),(1030,1139544862318362829),(1041,70730536080009972552138919),(1061,616564265526762257295689056408),(1062,819735405792378934),(1066,9187505488733838868674),(1070,963869287847886934),(1075,1121528812259319953),(1076,70126220951343373106135234),(1077,9187505488733100589209),(1079,1026942225639678146),(1082,616566986015765833424005963970),(1084,1135006073687965820),(1089,824254950418817166),(1091,9150404769024406110233),(1096,1139547609419391129),(1098,2621565),(1135,1139547609687875765),(1162,1121528814205477009),(1201,8929070911221921120426),(1204,3383583),(1207,9150621011627119288416),(1208,1121529912375042229),(1209,70370824765462),(1211,9150666047626010296409),(1212,1288079525166702614),(1213,8707921674059747000488),(1214,19261292600),(1215,3449209),(1218,1139539913106366621),(1219,1094503917638443206),(1222,3383599),(1223,1035925232752582790),(1224,1121523865061089449),(1225,1121523865061040297),(1227,3506304),(1230,3383424),(1234,2891904),(1237,576527280542253112),(1238,3481959),(1239,175929444196377),(1240,626470506330048875623198916802),(1245,1288059732078313497),(1246,1288077325875011610),(1247,1094478076094898330),(1248,1121529911972421813),(1249,3547423),(1252,1544859473737998406),(1253,128),(1254,1058448728514674830),(1256,8892393620597372297385),(1257,35063091929836599076339738),(1258,5132066197314388150353245138157755),(1261,1139544862318100653),(1262,3247018808625449877526),(1267,1080994218401956011),(1268,13208386729564038815814),(1270,1085496714558021771),(1274,139104596893867),(1275,792729752825897095),(1276,230900596260878),(1277,1139543212648366288),(1278,2809912),(1279,2351160),(1281,1139547611231568050),(1283,1121530463808848073),(1285,70375254491216),(1286,3514721),(1289,3481935),(1291,138549069357086),(1298,8744810635517526139046),(1300,1085496716772614289),(1302,3383643),(1305,3416379),(1308,123157785616442),(1309,16913268865),(1310,1139547611231781052),(1316,3440768),(1317,9335079445721964413122),(1324,1292563883072208918),(1325,16980418780),(1326,3449175),(1327,2810143),(1329,14563418204),(1332,1288077325875011598),(1336,9335079443522806939842),(1340,3514655),(1341,1121530462063755417),(1348,16980418748),(1349,3408000),(1350,1139547611231617208),(1352,103366643826827),(1353,194066956730382),(1355,1062978718233223343),(1356,123709286932626),(1357,2176963526167573512214),(1358,1139547611231699122),(1362,8892357580805304344770),(1363,3416411),(1364,27808651550416138681237526),(1366,9298280537558256320614),(1367,2744607),(1370,9298194954321929101383),(1371,16644833409),(1377,16644964481),(1380,1121530463137759433),(1381,8265123215508995563547),(1382,16309330130),(1383,211690075287896078),(1384,1085495067505434797),(1387,16711983288),(1388,132505715417264),(1391,96768768532615),(1392,129206173802669),(1395,3449203),(1399,102816753819802),(1403,12618090910408166268950),(1404,73449401725068866288173190),(1406,3416435),(1413,576491542320398358),(1414,136349642858551),(1416,846824135148410040490903928854),(1418,626472924513747514806054297794),(1420,1400676665629884454),(1424,1139543212648317098),(1427,136352528539703),(1429,3481963),(1430,3984978645767281827866),(1431,139104060407989),(1435,3416427),(1436,31133049948876929690189841),(1437,2066283061724846432270),(1438,1085497268072218825),(1440,3449191),(1441,97),(1442,74962293209726508034818248),(1443,9187505493132019597506),(1444,136351858401432),(1445,76473745654662473696542925),(1446,1085463729074946190),(1448,31435871654542306642878486),(1450,833265998635532440),(1453,1099011913835569335),(1456,8892357587952331268290),(1458,1094477526070509718),(1459,968375087236792473),(1462,70375254491224),(1464,1085497266528559277),(1465,1288079523287638030),(1467,1121530462063894697),(1468,136905573990569),(1469,8265118744350733107257),(1474,1288077324264357913),(1475,1094498968359362743),(1476,2842911),(1480,8265082710607321956496),(1481,13651113095330339184727),(1482,8966135548799832473746),(1483,127007620407462),(1485,3209999204295301636121),(1491,3984978645767281827854),(1494,1121528813870252208),(1495,76473561110659443088392348),(1496,3394610777814538117142),(1497,12322888959833724805134),(1501,8412728726838417309849),(1503,104576031414278396255133725),(1505,124806650757288),(1509,9003020029747459407968),(1511,1121528814205796553),(1513,1099011914909311159),(1514,927828394320977935),(1518,130303873360038),(1522,1085463728873414798),(1524,1094478076094898346),(1525,1094477526137757831),(1527,106393736979071505296719902),(1528,8634121186418619629703),(1530,1139547609755197624),(1532,12618036865013211848726),(1535,284758551638698843234070356047),(1537,1040432681274720431),(1540,1067480117562171565),(1541,1121521114201645228),(1542,1139513522210095258),(1543,75264635254996223537774744),(1545,1053941280395296874),(1549,927840490828922958),(1551,8486430115490425069607),(1552,981870484633411611),(1555,1139547611231748280),(1556,8265123242997524987979),(1557,32342160285471893740576790),(1559,66526963794000),(1561,1008905284121591904),(1563,6862891406993494630427),(1566,9150674997644418801715),(1567,9150620988537844391975),(1568,3948013091778682150929),(1569,1085495067438088337),(1571,100949106358957323512569887),(1574,1139544311555645621),(1575,8966176069101918019757),(1578,134705208270977),(1580,29058932792),(1585,1121530463808970936),(1586,1121530462734844057),(1597,470969739345987537323130502859129507495954)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1093446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12bc01a86031235 0x1d4a01ac0250042 0xb6c1d284cf18b2 0x2b3456b8939085a) (w 0x1254495891f11f6 0x12bc05484e7006a 0xd601280210966 0xc2431386e30e0d)) (q (w 0x2b846198215054e 0x18e44fd85a30b8e 0x19d419b41a1828a 0x5140be870d0342) (w 0x1c2431c84af102a 0x298c48d417d8922 0xf3c1e983cb02fa 0x18e42328baf0a2e))) (q (q (w 0x12bc27380a9006a 0x24aa01ac0250042 0x12cc01a84950e12 0x942488021095e) (w 0x145a010c4e70152 0xd61a783510a3a 0xd3c1a8851d0a29 0x123c24882348153)) (q (w 0xd0c1a38ab7039e 0x4dc4178013001e 0x238c1d288db08e2 0x143c2e188cf11ae) (w 0xd4054867f0c72 0xd1c1a281bf0c46 0x139c18180210692 0x1a5c34e89608043)))) (q (q (q (w 0x1a3c38b8240806b 0x25545df8846826f 0x20c20bec9051042 0x20c20d0c80f09e6) (w 0x2be20dfc80f16e6 0x33c38441cf8ce2 0x61404741d391ee 0x154c130826500ba)) (q (w 0x27da047c27103de 0x7f40cb418583e2 0x7f614c875c83b7 0x2d9210fc4a1067d) (w 0x6f20f9c1f30226 0x2fa44df806102a6 0x8d63a0892e8453 0x2d92108c51d0421))) (q (q (w 0x90e5ad81e90916 0x160a0f2c1e507f9 0xc4a127c37303e2 0x73c14c8153037a) (w 0x1ebc4d741538ce2 0x23dc480889f0fe2 0x302c0f482d0837b 0x3bc33b41cf852a)) (q (w 0x7a645688410ffa 0x9561e983cb152d 0xb9a12fc043113d 0x1fe441e426185c6) (w 0x1bdc58582c103ba 0x221c384427b9492 0x1a4413d88a50fda 0x117c2358b5a84f7))))) (q (q (q (q (w 0x27045bc8c0e84ff 0x1f4a140c45f08d6 0xfcc10f428380f6 0x36c05f85390a6e) (w 0x265c3ac80910182 0x11c44648741133a 0x231445e88bf09ce 0x8c2048ca39116e)) (q (w 0xa205fc8c50aa2 0x30645b882b00de 0x12dc29b802b0fdd 0xae45e84e70922) (w 0x2de433480cb04ed 0x28e444d802b151a 0x215456440db8c72 0x2fc06d8513092a))) (q (q (w 0x139c51c80910c72 0x22ec46082110c22 0x246010851d116e 0x231c059c5870165) (w 0x230427380d3017f 0x230c45e88c9116e 0x36e010821104a6 0x1764463858706b5)) (q (w 0xa6c15386890b9a 0x11ac0b28465000a 0x230c06d851708be 0x844273825704a6) (w 0x24428e88bd116e 0x2002c0211192 0x100406887d303b2 0x1c5450685390a6e)))) (q (q (q (w 0x22f4464869b0672 0x36c0ce88c681b7 0x139c1718005092a 0x24445b88c10422) (w 0x22f4464869b1136 0xe2002c0210a3a 0x1adc18241d980de 0xca419a82450e2a)) (q (w 0xb6c2ec8a3d0ac2 0x95c0158a8d040e 0x28e431c88bd09ce 0x17341ad88c68057) (w 0x19a42b085850b42 0x21545bb8bc3151a 0xac289849502aa 0x22f444d88c109ce))) (q (q (w 0x1404e81cd0c72 0x8445b851d0122 0x1a7407040058422 0x19da015c91f1286) (w 0x1e1c422409194b2 0x31ea04ec81f12a6 0xe0c2508aa701ea 0x2db454589730202)) (q (w 0x3bc3e040e1985e 0x33e3f880cf01eb 0x203c418814101c1 0x23dc47c88f51206) (w 0x2adc308847101c3 0x40628e852b09ce 0x14ac27380430139 0x10e080851d156e)))))) (q (q (q (q (q (w 0xa8420082170fb5 0x25fc50684590a72 0x23438887150f3a 0x161425184a10672) (w 0xf4c10d8607010a 0x235427383bf079e 0x17414c4085923a 0x1f6c0008373042e)) (q (w 0x3a4200878b091e 0xb0c29c853703ae 0x1c540b18a0d0de2 0x2494171891b0e1a) (w 0x119419c828f04fa 0x21428b845f02ca 0x10c492891b05c6 0x19cc30884e70202))) (q (q (w 0x147455b80050422 0x24bc3c388368087 0x2efc40e405d902a 0x282c55383ff04b2) (w 0x6744a840859516 0x274171805d010a 0xb8c0ce405d956e 0x2adc49289231236)) (q (w 0x10c29580e100ba 0x2adc30884e708e2 0xa640b240438a3a 0x98c0c28517045a) (w 0x1f4443d82710436 0xa42c98077010e 0x2024273852b1052 0x21645183a5114a)))) (q (q (q (w 0x22ac042811b1159 0x10c44f88af114a 0x2adc002821109ce 0x97c48140438a3a) (w 0xac12b819e810b 0x1ea428b83cf09ce 0x147410880430aa2 0x227c29580e08057)) (q (w 0x172046cab708e2 0x2cc48d405d8a56 0x17449289211246 0x1474021802b011a) (w 0x22b2021c4e70c22 0x23402188a50ece 0x2adc30884e70056 0x1474129402b8a3a))) (q (q (w 0x161c13040438422 0x236077809080bb 0x25bc38881dd04c1 0xb8c0ae813d125a) (w 0x22a405988ac8123 0x22a04ec8af114a 0x2a5c0b383b904e2 0x6fa045c5d9168a)) (q (w 0x3864e6807712fa 0x3840eb8b190de1 0x9f404589010b0e 0x145c3c481650a96) (w 0x20c4067800104aa 0x203c082889f11fa 0x95c47b88f51206 0x2aa067c2890a56))))) (q (q (q (q (w 0x84c1dc805900be 0x43dc85c70362 0x22c2068083061a 0x59c18e832102ca) (w 0x34c5a283890a2e 0xa2429582570bb2 0xbc24740598422 0xb0c0eb80e9139a)) (q (w 0xce438681630de2 0x9b4041402f85c6 0x1dc3f2826904c6 0xffc0a08039040a) (w 0x207c4ac8845126a 0x9f4147802f124a 0x145c22f816508ca 0x844273822f04aa))) (q (q (w 0x1ff2017c52b04ae 0x24c4420897701ea 0x24d202fc923103a 0x2c3402f809102ba) (w 0x139c01780670002 0x16404e852b156e 0x1410884e7019e 0x147455b802b0086)) (q (w 0xbe3b389588057 0x2a4a02cc9a501bd 0x30fc4228731010e 0x27e202fc959126a) (w 0x20dc0ee808700ba 0x11a02ec92d1262 0x29c003822317ba 0x93c5f885970b3e)))) (q (q (q (w 0xc8c544815303e2 0x1d944e181e8808f 0x11c00081368107 0x8d448d4047956e) (w 0xfc4247842d1416 0x9bc3068ad915be 0x139c35980070b4a 0x22e1b78551189a)) (q (w 0x10b43a0811b12a1 0x16425a810b091e 0x2cc491405986de 0x22401780591242) (w 0x2140a98ab70116 0xc8c5448495008e 0x1401582110a1e 0x42c3f6402f89ce))) (q (q (w 0x10b424884a5091e 0x2294455874116da 0x21401788a3115e 0x125455b815306de) (w 0xac28783231512 0xbe2738211000a 0x1fec02cc1dd0119 0x9ea042c83f1292)) (q (w 0x22655b8741034a 0x248441a80590fe9 0x2162a880850112 0x21445180891155) (w 0x19c000869103a6 0x139c0238551005e 0x2a2424a852b0a1e 0x84401580050646))))))) (q (q (q (q (q (q (w 0x28340cb8bee805f 0x904386871512d2 0xe7c03b8491096a 0x834105842704ce) (w 0xa3c39c826d0402 0xc4c1b785d90272 0x54c54b84dd062e 0x11e55b8323045e)) (q (w 0x261c626859f0129 0xcea042c36d0aaa 0x307c41887f101de 0x26340d44089913e) (w 0x90404a870d04ea 0x1a242e38641042a 0x37a045c5d904a2 0x17c02e80910106))) (q (q (w 0x22940ae88ac80bb 0x1a44044808b00ba 0x11c0338001010a 0xbc3e180570772) (w 0x143c55b851309ce 0xc8c54484950a56 0xae108802b000a 0x145c1e583d30b85)) (q (w 0x16fc2b0402f8f52 0xb441b4047989a 0x205449789310fba 0x1194140402d9236) (w 0x23dc35181bc80af 0x168c4e88c2680bb 0x4bc2a88a9d0e72 0x2d4384802c80bf)))) (q (q (q (w 0x124413c820f00ba 0x18e42ce8b79184e 0x188c2a881e50362 0x17c5bc8481090a) (w 0xc841e783d500aa 0x2ebc28b8685063a 0x18e4273847100ae 0xb628e82890a56)) (q (w 0x88c51e824909b9 0x45bc809b0642 0xa2401684b71122 0x18e4002851d0a56) (w 0x181a016c2110056 0x120450140578b46 0x171c02a830d16f2 0x1a1418e83210796))) (q (q (w 0x18e42388baf0a2e 0x276a02ec52b0a3a 0x2de4103809b0642 0x17422f84651382) (w 0x158c28e852b04ae 0x140168043039a 0xb6108802b0c72 0x15440db84dd0001)) (q (w 0x166c2d0812313ce 0xc8c54488550cd2 0x17445e140438c72 0x10c0e685e10b7e) (w 0x144c287861516ee 0xc8c54484950c72 0x144c288850f13aa 0x844002802b005a))))) (q (q (q (q (w 0x1a743c3882a800b 0x202c45b88c51192 0x8445d84e70a56 0x75c043877c8057) (w 0x16042a580670b9a 0x1db42cb808f167a 0x10fa016c41f06da 0x43401f80010d66)) (q (w 0xb42a887cf0c9a 0x20ac2c987d3083e 0x2314464869d0a56 0x46c463402d917a) (w 0x23141d288c9005a 0xac2878495117a 0x139c46088bb116e 0xae00282110042))) (q (q (w 0xb61d280f7099d 0x10e4df806117d1 0x9ac601856100a9 0xc040c581c680bb) (w 0x4018805507de 0x181c0f9859900ba 0xa54238821b033e 0xf3c295851d04fe)) (q (w 0x464115405d87a6 0x7bc02d8b65091a 0x1a0c121405b8a56 0x17e14a8a9107de) (w 0x5a2030c29501f9 0x17c0fe80610222 0x7cc0ac805b0062 0xf4c12b82890a56)))) (q (q (q (w 0x16e13f851d0a2e 0x19444df804302d1 0x16c2a881a717a6 0xa2412b851700ba) (w 0x9fc108851d0a56 0x2d2202dc0050056 0x7b45f582370002 0xc8c1148be90086)) (q (w 0xac14a805b0a1e 0x19a015c0050422 0x2d1409483f103b2 0x232434e88c10bb2) (w 0x1f4c05f880b1056 0x94c0a088c3040a 0x844273880b04ae 0x1a7445b88bb0056))) (q (q (w 0x22f4295882b1192 0x26202dc0210a3a 0x173446380d10b0a 0x1eec3d08159130e) (w 0x22dc002821106da 0x176010851d117a 0x4345b38621091d 0x1d5c16d82ed0fde)) (q (w 0x176406d80bd0f46 0x2304002821109ce 0x8428e88c9116e 0x125402e88c3017e) (w 0x147445e805b0a26 0x139c46088b71192 0x16e01582110042 0x63a02ec321189d)))))) (q (q (q (q (q (w 0x15408c8b6503ce 0x9542e380310466 0x94c28b83d30796 0x9fc2388289005e) (w 0x1474108800500ba 0x11c18040318a56 0x2fac5b280b903ce 0x7e41148be90226)) (q (w 0x16c01885130646 0xae00282110056 0x2f944b8816d0c15 0xfc4463849104e2) (w 0x220c29c87310a6e 0x19c51680770eb2 0x23040608bbf0052 0xe9441585930fa6))) (q (q (w 0x1dc0164029916e 0x123c05783ff085a 0x28f41268249118e 0x16841c8839d072e) (w 0x19a409680cb01da 0x21545bb8a8d12e2 0xa44058513092a 0x28e441585930fa6)) (q (w 0xe9428e852b117a 0x18e400284e7118a 0x22ec46082110056 0x10fa014c021116e) (w 0x125442a8b7712e2 0x230431c851302aa 0x21bc08c80268063 0x1413883050dfe)))) (q (q (q (w 0x176428e802f0056 0x302c03940278422 0x1bc01c83f11452 0x176448a802700ce) (w 0xbc40588bb1182 0xc428e8253117a 0x20ac10880050056 0xca2013c0210a56)) (q (w 0x12045d78ae10d86 0x9c103846509be 0x20ac0a082050fa6 0x22f451c825704a6) (w 0xc4405851d0a56 0x230445d88b70052 0x18e4002802109ce 0x2f0a013c2110056))) (q (q (w 0x10c18e8321039e 0x11140a181f30382 0xb4a014c63916b6 0x1746058a8d019a) (w 0xa545ad80290aa2 0xac01386390286 0x192002c211000a 0x1a7458589ab01d2)) (q (w 0x2e1c4268343164e 0x9f4004800f0026 0xd1c311862b0c52 0x188c31c88ed0692) (w 0xd241a388b50152 0x2d1a002c021000a 0x77456740219696 0x1a5c4af402780f2))))) (q (q (q (q (w 0x191c10484228053 0x168412486690cde 0x24fc25f8149179e 0x1a2c15684228057) (w 0xd7c3228b790cda 0x23a449f85e50bce 0x9141598422805f 0x182c34686870b46)) (q (w 0x23a4525802f0c0e 0x3c44ee402f927e 0x292c010802e8063 0xa4474893f0056) (w 0xae0c480668043 0x292c32280eb0d0d 0x24fc5b084b9083a 0x86014802111d2))) (q (q (w 0xd7c014c34902e9 0x296c02586390bca 0x302c1048b54805f 0x15442ca8c630c1a) (w 0x2d4201cc5e90bb6 0x22c44a780f305c2 0x1a5c48c8801156a 0x148434b817a8087)) (q (w 0x12bc248840d008f 0x15625f802f0986 0x11a02dc52102f5 0xa34021806704e2) (w 0x130c257849100aa 0x161428f84bf005e 0xe4305812f0c0e 0x189c3118b61168e)))) (q (q (q (w 0xe601484c3159a 0x10e0fd81271051 0x11e2023c6971231 0x1a5c55a894f0d2a) (w 0x21d428f8585008e 0x152c25784910aa2 0x146c0fa40558ac6 0x1cfc59585b5074a)) (q (w 0x22c448280f308f6 0x147c34b89551002 0x17342f48c0b008e 0x1540978c630aaa) (w 0x152c2b18b61168e 0xbc26184af0922 0xe42168029097e 0xe428d811e8073))) (q (q (w 0x1a5c4584039895e 0x17634b880080ab 0x2d8202fc697129d 0x251a030c3490ac6) (w 0x1a5c47840658d2e 0x3cc16a88b080df 0x1dfc52e847d01d2 0x152c30e83610b6e)) (q (w 0x7c2bf8581043a 0x232c43c826f0402 0x1a5c02389551002 0x18f426184af0922) (w 0x12fc01785910cce 0x15a45b086070b9a 0x11f200fc0390cc6 0x3cc170807393fa)))))))) (q (q (q (q (q (q (q (w 0x16043ea836100aa 0x11c40088790402 0x124400f85910d2e 0x199c31e84c3095e) (w 0x12fc01780390cc6 0x2dc5b08b4715a2 0x7e01c86630ad2 0x1a5c43c827500b5)) (q (w 0x1e9c30385e90a3e 0x12bc2488b61168e 0xbc00f806f0986 0x198c31e8569097e) (w 0x1bc43a401f8072 0xe42b48663003e 0xca00fc4bf005e 0x1ba019c11f0c7a))) (q (q (w 0x10745b08039805e 0xe202dc01f0aca 0x281c0174039869a 0x82401e402f8c72) (w 0x924334866f0c7a 0x15940a48bcf0b42 0x17a45e1803280f3 0x1e9c33786070412)) (q (w 0x147428d807906be 0x77400b40838aca 0x19c0408bd500aa 0x1874514815704d6) (w 0x18f42a585511786 0x2254029401780be 0x1bb44c68a790e1a 0x2abc623405397aa)))) (q (q (q (w 0x14c0c080510212 0xb5c07481170356 0xc5c4c78a99172a 0xef403180030016) (w 0x19c1ec8bd50742 0x9141358247079a 0x56c2f48157047a 0x199402f80170066)) (q (w 0x20c2c285a30b2a 0x1524290851f0c7a 0xd7c01781f5008e 0x16c28e851b00f2) (w 0xe00f85650072 0x2e1b382e907c9 0x11fa00bc6971209 0xbe43138043085a))) (q (q (w 0x25ec028cc0b054a 0xe845ea800a80a7 0x56c135834b00ce 0x15bc3ba815f00a6) (w 0x15442ed860b06ce 0x47c02f85850a96 0xec43348b790cda 0x159403c835f0006)) (q (w 0x11c01c85210a36 0xbc00b805b0a3a 0x712001c01f0a3e 0x182c02989ed04e6) (w 0xe842de83b90016 0x152c2b7877502be 0xd2c305400b86ce 0x1445e1401f8bba))))) (q (q (q (q (w 0x1dd40af800b003e 0xd9c2a585510ade 0x15417b805c8017 0x70a00fc0ff01e2) (w 0x75c13586eb044a 0x15cc03b813900ce 0x26b40cc81950cee 0x11fc3a1873f1386)) (q (w 0x10b439c8a17003e 0x2c3128623054a 0x11c00b805f06ce 0x179c15680ec805f) (w 0x1484017804b009e 0xbac1ac835d0a36 0x19b4334858516f2 0x12e428f851d0c76))) (q (q (w 0x25e4141402f8006 0x15bc3bb89c30332 0x19a42c286230a96 0x99403340398c76) (w 0x15cc03b841303ae 0xfc450989ad1766 0x11cc02a405186ce 0x189c01c827d16b6)) (q (w 0x1be439f847f085a 0x7d450b801f00a2 0x17c1b3851b0a42 0x18140258047002e) (w 0x1474017842101d6 0x19b428f858505b6 0x18ec17584b90cd2 0x19b2001c0210006)))) (q (q (q (w 0x14643c4863b0016 0x154411380528017 0xf4c1ac866d023e 0xe634b817c805f) (w 0x170c5e1863d005d 0xf4c1e5822700ae 0x2c31d8b78805f 0x1a5c0bb400b8a32)) (q (w 0x56c13589c300ce 0x154401c80330ea6 0xce0fa806500de 0xcc2e189c9005d) (w 0xf2c10d86070b46 0x139c005835907a6 0x5c02f836700ca 0x18ec233400b808e))) (q (q (w 0x2a00bc6690c0e 0x142400b85850b2a 0x148429f853d00f2 0x8428e851b0a3e) (w 0x2e032806f0006 0x1cb43c48b4101f1 0x11fa00bc3a107be 0x2d1c03c402f94be)) (q (w 0x47c2b180611496 0xa4283850b09fe 0x168452540338c72 0x12bc2b280398cd2) (w 0x2c31c80290066 0x1d5a010c0210006 0x1342014c4170bfe 0x682019c6d1154e)))))) (q (q (q (q (q (w 0x23cc48288f50866 0x6544bc8c36808f 0xd9c279881880a3 0x10cc2388047156a) (w 0x14e03d8198808f 0x191417e82090f4d 0x21c1f14055855e 0x16e24d819880af)) (q (w 0xec202ec5e716e1 0x9245d6405f8c8a 0xe8c2694061825e 0x2d1c5a1893280c7) (w 0x1e61ac88e9127e 0x2060d78bbb0a91 0x17841a582450035 0x1d5c285868c8037))) (q (q (w 0x66a041c51f0a36 0xe1c014402f805e 0x146c39a86090c16 0x21bc33640298a3e) (w 0x21615982ad165e 0x97412d810702d5 0xab435282d3012e 0x10cc5e54089854e)) (q (w 0xaf423d408b885a 0x1ae452e8331060e 0x7fc3a9874d0e2e 0x404488a50116) (w 0x139c46d89090952 0x205448d8145054e 0xab433684910d46 0xe1c2e181ea8113)))) (q (q (q (w 0x29ec243800505a6 0xf5404485290a56 0x19b45fa84df06be 0x30cc48d82ad054e) (w 0x139c53884951472 0x1a24343842b00ba 0x28ec30588db1256 0x181c2d18bcf025e)) (q (w 0x2adc35186a11262 0x20dc5ea8068800b 0x1a6294852b11ee 0x14b44e1858d106d) (w 0x10d430988f70f36 0x246c03489090866 0x139c53887f70a9a 0x19c0008815125e))) (q (q (w 0x9ac0b983cd0d1a 0xe1c499823d048a 0x18e4619835f02b6 0x1431586470c8a) (w 0x2f3c49685850b46 0x2adc305812f0c0e 0x24c446d892b1476 0x19a002c6a30d42)) (q (w 0x1f745a6892f1882 0x10541f5883715c2 0xe1a034c52d07ce 0x7dc08185c7002e) (w 0x14bc1b3809300ce 0x1a84498816711ee 0x145c48d890907e2 0x24ac12b8389079e))))) (q (q (q (q (w 0x1a4351892d11b6 0x161421589f51472 0x21458a8b791866 0x145c1c4805f0c8a) (w 0x24c451d8ab704ae 0x21bc1e7891b0d42 0x14351892b11b6 0xe842a5874a802f)) (q (w 0xb449785c71642 0x9ac219806700fa 0x18e46198933047a 0x8242b087dd0c56) (w 0xe5420f88f7162a 0x24ac20887a5072e 0x23da016c3f111b6 0x2c84552892f0546))) (q (q (w 0x24cc1c386450866 0x24b400b804b0d0e 0xfc43af83270276 0x242448d802d0712) (w 0x28ec55b86a11262 0x1435188db1256 0x1914000884a802f 0x182458a826f0412)) (q (w 0x21400b8c330b46 0x28ec55b802d0712 0x1a8449888db1256 0x1a8c48d8909000a) (w 0x19bc1ca84c8802f 0x182413782090002 0x6cc497402d8b46 0x24b405d858506ce)))) (q (q (q (w 0x9143af823f0c12 0x2a9447b802d1866 0x18ac32284330432 0x1a3459786871266) (w 0x246c00b84e70096 0x236c4958a3b156e 0x242400286a11262 0x5c451c40178d46)) (q (w 0x5841908367102a 0x16543028389125a 0x24ac51d8ab70b42 0xfc4350893111b6) (w 0x23dc41b8909000a 0x149c35187dd0a4a 0x87402d404b802e 0x1fdc0a680f11472))) (q (q (w 0x19c000892f09b6 0x914135801b0d1a 0x1f7403d804b0c12 0x24c446d8a3b156e) (w 0x149c41b89090d42 0x1a8c00b852511ee 0x315404286888037 0x236c4958a3b156e)) (q (w 0x24b2025c0050d46 0x16044528b7b00b2 0x121c242883705ae 0xb43fb88f70a56) (w 0x19c000866f154a 0x80413782090c8a 0x24ac2d18609162a 0x1a8c350893111b6))))))) (q (q (q (q (q (q (w 0x642b6806a805b 0x27c02b83e1125a 0x2bf435f8a13172e 0x2b3c36886d503ae) (w 0xfc443189290cee 0x60a00cc37f00f6 0x123c241844b018e 0x95c0da801901d2)) (q (w 0x19c000886f0f46 0x91c135868d0712 0x18e4499862b048a 0x246c55288f70fba) (w 0x6c29588370a46 0x864025802d1866 0x1455b8a3b0c8a 0x24ac46d86a11262))) (q (q (w 0x30a41f040018d46 0x2b8436a892f1426 0x20541c48b9116e6 0x1ec00081610f4a) (w 0x148c295891b106e 0x2a943ee801b11ee 0x236c49586450432 0x30cc1f886a11262)) (q (w 0x2adc51d8005005a 0x2d32000c6a30096 0x7dc0ed806700ee 0x20dc1c38b21125e) (w 0x14a4295802511ee 0x205448d8017028a 0x139c43781a31472 0x914190875f064e)))) (q (q (q (w 0x4344868713ea 0x14025802d1866 0x1a8449588db1262 0x651d8ab70d46) (w 0x1603b80870055 0xd841b385811259 0x80c16d849100e6 0x30cc17a88a501e6)) (q (w 0x179c437868b055a 0x215448485ff0cd6 0x1794075886b0fee 0x236c51d86a11262) (w 0x5e55b80010ace 0x160403380271259 0xfa441b87dd04ca 0x23dc2968c4307d6))) (q (q (w 0xbd445280f3002e 0x1fdc1568c330406 0x2154435868b1212 0x2adc075866b10de) (w 0x17942f388db0ace 0x17fc51d85d90c6e 0x5e35089310002 0x22f459b819112c5)) (q (w 0x2cec0cc82850da2 0x2294499807b01de 0x30a406a80748033 0x14ac29389091236) (w 0x1fdc2a68019106e 0x43c06e82db125a 0x2b641ca838d0afa 0x24cc2ab87dd11ee))))) (q (q (q (q (w 0x30cc10c8aa506be 0x1a0432386450c72 0xfc431b85ff002e 0x236c2e68567156e) (w 0x176449785e50bce 0x28ec00086a11262 0x1e4c32f892c802f 0x183410082090afe)) (q (w 0x30cc49985570b46 0x242449786470c72 0x66293891b0a56 0x6e2d1814f0c19) (w 0x11b4496804d0589 0x2aa43a9836106ce 0x229427380f3099e 0xa94178868b0116))) (q (q (w 0x1e2012c2db055a 0x1a2c1af865f0092 0x12441cc892d0aa2 0x19b43358c630952) (w 0x6400d8c33004a 0x1a8449888db023a 0x30a448d852b1212 0x6649783db0a4e)) (q (w 0x21ac06e88911865 0x2e244dd402591b6 0x246c40a8acb177e 0x2294538849509ce) (w 0xab417885a10d16 0x9e46d866d0cd2 0x24cc142813f0241 0x205418a86271472)))) (q (q (q (w 0x229428284db09ae 0xab415282f10d16 0x315455b8a3b05b6 0x28e42d480308057) (w 0x1a2c46f8367064a 0xac63184a9125a 0x124442a89090a5e 0x24bc46d8c55004e)) (q (w 0x5c00c883707b6 0x943fb85cd0bb2 0x1a8449885e70bca 0x2adc51d80010ace) (w 0x12440728908804f 0x1f74259892d00fa 0x155c2bf80670cde 0x9bc104827506be))) (q (q (w 0x183432286390402 0x9c61985a30036 0x236c2e68019106e 0x943fb80170bb2) (w 0x1a8449885e70bca 0x2adc51d80010ace 0x19c3c980fa8033 0x1f7413782091266)) (q (w 0x6c433860d0c72 0x14a448487f70b46 0x149448d852d106e 0x14452f8b10804f) (w 0x1a2c46f8049064a 0x318c25484910aa2 0x2424078891b0cda 0xcc5c2402b8fee)))))) (q (q (q (q (q (w 0x78445e8c0d0272 0xa94345808b09ce 0x30cc62a802b055a 0x20dc48d80f1004e) (w 0x14a429685251212 0x943fb801911ee 0x179c2f285d9002e 0x28ec55b86a11262)) (q (w 0x372000c0010ace 0x1a8c000401790d6 0x19a402a866e8003 0x183a00cc5a31322) (w 0x26c200cc0190a7a 0xab434540258d5e 0x1342013c6470cda 0x1b440ef8aa700c6))) (q (q (w 0xae021858d02f2 0xb632385610cd9 0xacc15a84410319 0x14f42a18875028e) (w 0x274c4ab40318a8a 0x240448983a5009e 0x179c4a88ac31246 0x4e413e8739130a)) (q (w 0x146c28e831700fe 0x1a2c31586a10a3e 0x143c3468a5b02da 0x30244a540338002) (w 0x61c2a68067115a 0x2cac57385b50df6 0x10cc26a874f0e9a 0x13c4a88957074a)))) (q (q (q (w 0x2b0c48088c7130a 0x1734350851f018a 0x143c345862b0d1a 0x428e8033003a) (w 0x210449188c70296 0x1a84000851b0a42 0x6b402240338066 0x15242d0837d0356)) (q (w 0x6ec5b0835f0f6e 0x1c0068645168e 0x7545e187270022 0x147401985e50bce) (w 0x1a3452d869d0a3e 0x1e000850f0d16 0x39a006c0170031 0xe943ca80b70a9a))) (q (q (w 0x235c46788e30866 0xc006800911a6 0x147c28d851d0b46 0x1d6c4a6401194b6) (w 0x12743ca83550a9a 0x18ac30884330aae 0x240c1d2891711da 0x1edc1b3894c8067)) (q (w 0xc4c09c861d0f06 0x85402d4045862e 0x1f5445780ff008a 0x19c5ea8ba71192) (w 0x804137820904ea 0x18fc1af85a50f4e 0x240c1d2803312ba 0x245c3658925108a))))) (q (q (q (q (w 0x17942ec801111da 0x147c28d851d0a42 0x173452d86a10d3a 0xce345862b0d1a) (w 0x15344a5859d01ad 0x155c1a983a50f2a 0x7242e6858f12a2 0x255c219890111ce)) (q (w 0x1e6423f40459226 0x16042a583610c26 0x1263378203014a 0x29a44bc8005118d) (w 0xd9c23f87431386 0x80c07f80491296 0x169c4c8866f115a 0x1142ef8b470372))) (q (q (w 0x13c32289570866 0x248c47389011226 0x1c01988411586 0x1484346868b0c56) (w 0x1a8428f851b0a3a 0x16000850f14b6 0x19c3fe80870d89 0x5440bf84910986)) (q (w 0x255c06488ad05ea 0x147c480862b0c72 0x148442088c70296 0x252a003c51b1246) (w 0xd841b3806703ca 0x25444ee83a5165a 0x17343fe85df01e2 0x1a1c24884c3168e)))) (q (q (q (w 0x231c0a5800716f2 0x2b0c49188e71202 0x146c2908841018a 0x7452d86a10a3e) (w 0x2de2003c0010a3a 0x110a00dc01b0a86 0x2cb433480670c02 0x306c6098b47074a)) (q (w 0x173428f801b03aa 0x3fc61e8a9a8097 0x78c41188af02de 0x19c1378a2503ae) (w 0x1b2c48183a5165a 0x147c0a5804b0e4e 0x22d4006404b8b9a 0x2112026c43f1192))) (q (q (w 0x3411c404f81b2 0x13402588d70186 0x146c380880d0d0e 0x147400e8a5b0d42) (w 0x148434e8007009e 0x130c06e400d8002 0x235c06180198032 0x150c4c9404b8a36)) (q (w 0x1362d186070c12 0x181c286866500d9 0x7540a58b610192 0x1914025804d025a) (w 0xc9c2878a5b0006 0x1f92001c6810c56 0xfc42108367092e 0x8342cc860b129a))))))))) (q (q (q (q (q (q (q (w 0x32445740518d3a 0x82431f895d0be6 0x181c3048b610402 0x240c464814b00a2) (w 0xc4768727124a 0x13c006862b0d02 0xc8c193801d000e 0x146c28e8521000a)) (q (w 0x143c52d869d0a3e 0x297c02940038002 0x1ffc3f280f108fe 0xd842a481ab035a) (w 0x25342cb857d10d2 0x10cc2ab87950a9a 0x2d842d883a506be 0x2114481873d12ba))) (q (q (w 0x245c3658959124a 0x191c320864b11da 0xc942e6868b0c56 0x143c52d8003165e) (w 0x147c28d851d0a42 0xe350869d0002 0x15243ff81af0fc9 0x165c434858d015a)) (q (w 0x15343a9894d1386 0xd7c219879509aa 0x192c4ae855716c2 0x23b44a1862b0c82) (w 0xe9401d8141122e 0x88438c40059206 0x28cc553830909aa 0x1b441b4836309e2)))) (q (q (q (w 0x1ec056878303b6 0x2572003c3a50282 0x10b4219854b0c46 0x2a9c59b84d50b6a) (w 0x1ffc2c686d1001b 0x1c3f284210102 0x14345831d1192 0x17342f286cb074a)) (q (w 0x245c4768943165e 0x5044a088731206 0x8540508952800b 0x3c45cd8c2b1762) (w 0x2cf446485ad0ffe 0x1a14158831d0c0e 0xee27381cb055a 0x10cc1b2854d12a5))) (q (q (w 0x25344ae85d506ce 0x2cf431586410b0a 0x240c49286890c0e 0x19c37a85b880a3) (w 0x1ec0438b2b0fca 0x2efc0ed874f00ee 0x1442e686cb074a 0x292c2a0853f0076)) (q (w 0x23b44a1800509ce 0x147c481851d122e 0x249429088450282 0x9bc03340058a36) (w 0x76c2d280870c1a 0xcc2738a4b0a7e 0x1a842f386cb0e4e 0x146c49288ed1286))))) (q (q (q (q (w 0x1a744818521108a 0xd2c4a940338a3e 0x21c3c181db0742 0xf41b3826b00ce) (w 0x181c59e85a5129a 0x139c525853f0f4a 0xcc344868d0ab2 0x147448b88ed1286)) (q (w 0x1484422851b124a 0xce28f869d1206 0x9402e803d0ba9 0x141c525850b0a7e) (w 0x9628f851b0a3a 0x181c305820d0e4d 0x2e4c4ae403b80ba 0x18ac3ab863f0a96))) (q (q (w 0x245c28f80250d0e 0x105c28d89250a3a 0x250c476803b16c2 0xf841d28952804b) (w 0x1b5457e8a13004a 0x1f9403d80ad0da2 0x249401d83f10842 0x240c29088450a36)) (q (w 0x108401f40258a3e 0x1ffc3f280e9115e 0x163405681950ee6 0x1c9c1d2800d0da2) (w 0x173412586cb0d02 0x5040028033004a 0x245c49288451206 0x146c28e8521103e)))) (q (q (q (w 0x16350869d0a3e 0x99c3e881ef0fbd 0x16e42a6821517ca 0x13543a78b2b0b6a) (w 0xe9403b84330ee6 0x65c0438067015a 0x7446f885c801b 0x345c484d4804b)) (q (w 0x9a006c433074a 0x233c60d8033968e 0xcc061403b8a3e 0x304a01ec51b11ae) (w 0xf400688e30066 0x13c00d80250076 0x17942ec86850d02 0x14842b385cd0496))) (q (q (w 0x14010869d0a3a 0xca2019c0010006 0x296c597803f8136 0x1594016803e80a3) (w 0x146c29080510a7a 0x238c0038014805b 0x237446b88cf116a 0x24007801310a6)) (q (w 0x19141af80a3003a 0x105c20e80290d0e 0xc84122853f0842 0x13401681d100ba) (w 0x147c28d851d0a42 0xc00280210c22 0x50401e40078002 0x1a04019804f0036)))))) (q (q (q (q (q (w 0x159c12585e50d0a 0x1434e8521000e 0x132003c0010006 0x206200ac01b0d02) (w 0xab42488c630cbe 0x1a0408a881b004e 0x173412585d90d0a 0x1f246108b388053)) (q (w 0xfc4210880b1032 0xb402e83210ebe 0x204c40880150052 0x14840038803101e) (w 0x8428f851b0a3a 0x1e0008003000a 0x1ca200ac54d0869 0x233c04180e717fe))) (q (q (w 0x3c00988d311ae 0x292c1c385850012 0x14fc5e7812f0c0e 0x146c28e868d09ce) (w 0x2654486110a3e 0x1684525801511c5 0x14f433f86690b0a 0x3e21985d909ce)) (q (w 0x304c006c1410019 0x18ac3238011022a 0x17642f285cd0d16 0x8400485e7009e) (w 0x46290869d000a 0xec44a4800d1031 0x4429e867f001e 0x13c2ec85cd1512)))) (q (q (q (w 0x1401080090bce 0xe2006c5210d3a 0x2d1c04d80250c8e 0x1484469801d0032) (w 0xe2007c51b0a3a 0x645a3803b0cfe 0x17942f3851f119e 0x191c01c803c8023)) (q (w 0x235c0258019168e 0x17940078011001a 0x1c54480090bce 0x428d80050042) (w 0xac45640058006 0x210444882f10ffa 0xb6c489893b10da 0x76c03d87e2800f))) (q (q (w 0x9241268951016a 0x252c00380c50bc2 0x19b41bf859b073a 0x19fc5258b790cd2) (w 0x139c29e85410a7e 0x248c29088410a3a 0x2404473893d0a36 0x2de406240078a3e)) (q (w 0x188c4ab4009804e 0x16d457b842d0a96 0x2a9c59b8a5d09aa 0x254436886d3074a) (w 0x1ff42ef80f10b1a 0x2424884c3168e 0x1484420868b0496 0x239c49e851b1246))))) (q (q (q (q (w 0x1474489851f1202 0x11406240098b9a 0x2fe2006c5df0bd6 0x124369894b14ba) (w 0x264445680ff137a 0xe34057400f8b4e 0x15f403b87e30726 0x270c2cd8197015a)) (q (w 0x13542a687531296 0x25442ab83a50f2a 0x3142f08249049a 0x340dc8b47001e) (w 0x191431c89570866 0x1c004862b0c8e 0x248c29088410b9a 0x2404473893d0a36))) (q (q (w 0x1e28e89130a3e 0x6bc02082f70269 0x3a43fe88ad0fc6 0x6542c68773015a) (w 0x6bc20c85488013 0x1ff43f18a4b0372 0x24f42c680ad0012 0x170c4a8400991ce)) (q (w 0x184c1d083a50a96 0x365538afd09aa 0x163400484c30ff9 0x255c219800d0da2) (w 0x3631586450c72 0x19b400482db13fd 0x3434385070a7a 0x248c4808913000e)))) (q (q (q (w 0x21040c9881d1586 0x14742908003000a 0x1a84000851f0a36 0x165443a83b08007) (w 0x124400f866c800b 0x253c02387c708fe 0x211c28f8905000a 0x10cc032806f0a42)) (q (w 0xd4350895b0016 0xc493851d1232 0x1634b80010a36 0x294021804708fd) (w 0x192443c8017021e 0x176c5a3835706be 0x184c2a585c30bba 0xe944aa80050c56))) (q (q (w 0x2bf452e84d50742 0x241436886d3154e 0x1bc29088470a3e 0x2c219861100ca) (w 0x246401a86a112b6 0x146c00189270a3a 0x4c2002c6970002 0x31940d782d3024a)) (q (w 0x200445887e70986 0x1dcc05680e9003e 0x208400281950b1a 0x1484423851f120a) (w 0x146c493851d1232 0xc01a86970002 0x38c5b08548800b 0x7c07888010356))))))) (q (q (q (q (q (w 0x2464290884701d2 0x18441ab85090a3a 0x1a844ad80350016 0xc032806f0d2e) (w 0xdc30940078002 0xd9c55a8afd155a 0x1f9c05684970da2 0x1a844ad83f10842)) (q (w 0x2634b8919120a 0x2ad42a58aad0af9 0xbc309836106ce 0x1f9c368807b15fa) (w 0x242a481ad032a 0x24141ab8509000e 0x1bc29088470a3e 0x2c219861100ca))) (q (q (w 0x246401a86a112b6 0x146c00189270a3a 0x2600286970002 0x18ac00486630061) (w 0x2c308806500de 0xd434b86a112b6 0x2600280010006 0x2004078823b1709)) (q (w 0xa1a006c4910986 0xbc03d87e7035a 0xec40038509156a 0x14004800d06ae) (w 0x1484423851f120a 0x10cc308806500de 0xd4350895b0016 0xc493851d1232)))) (q (q (q (w 0x1634b80010a36 0x1cfc4aa89ad13d1 0xe1c43c847f0256 0x16145568aef156a) (w 0x6c334866d0762 0x10cc308895b0a3e 0x146c493851d1232 0x8bc33b80668013)) (q (w 0x9f42a6831912aa 0x270c57e86170c26 0x2ad423f87430e76 0x3634b8905129e) (w 0x21e403085470265 0x11bc00685950092 0x243158023095a 0x10cc308851f000e))) (q (q (w 0xd4350895b0016 0x208409c851d1232 0x140a588cb0282 0x1484423851b124e) (w 0x1e00186970002 0x19c03882710161 0x1dc03d80870fce 0x130c5a388010d8a)) (q (w 0x1c24885450a86 0x2c00281411042 0x249c01a806f00ca 0x256c48288471232) (w 0x147c34b86a10006 0x4290851d0a36 0x1396 0x0))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h24 h30 h31 h32 h55 h59 h61 h111
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1093446 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3939,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),Z2020,Z2898⟩,⟨⟨Z315,Z4021,Z315,Z315⟩,Z1239,(R u111 Z2197 111),Z3221⟩,⟨⟨Z532,Z4110,Z532,Z532⟩,(R Z1446 u96 96),Z2361,Z3591⟩,⟨Z713,(R u34 Z1801 34),(R (R Z2645 u119 119) u123 123),Z3806⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3960,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1043,Z2057,Z2958⟩,⟨⟨Z386,Z4039,Z386,Z386⟩,Z1288,Z2235,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z594,Z4127,Z594,Z594⟩,Z1535,(R u127 (R u111 Z2418 111) 127),Z3639⟩,⟨(R u111 Z763 111),Z1852,Z2690,Z3854⟩⟩,⟨⟨⟨Z185,Z3977,Z185,Z185⟩,(R u82 Z1108 82),Z2100,Z2998⟩,⟨⟨(R u65 Z434 65),Z4058,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1363 u31 31) u59 59),Z2267,Z3412⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,(R u34 (R u1 Z1669 1) 34),(R u111 Z2465 111),Z3722⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),Z2736,Z3883⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3998,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2151 98),(R Z3096 u59 59)⟩,⟨⟨Z497,Z4092,Z497,Z497⟩,(R u32 Z1400 32),(R u111 Z2313 111),Z3505⟩,⟨⟨Z658,Z4167,Z658,Z658⟩,Z1746,(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨Z938,(R (R Z1982 u47 47) u55 55),Z2788,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3944,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),Z2028,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z328,Z4025,Z328,Z328⟩,Z1262,(R u111 Z2207 111),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z546,Z4115,Z546,Z546⟩,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2368,Z3596⟩,⟨Z721,(R u34 Z1814 34),Z2653,Z3828⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1058,Z2062,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z397,Z4044,Z397,Z397⟩,(R u82 Z1322 82),Z2249,Z3321⟩,⟨⟨Z598,Z4133,Z598,Z598⟩,(R Z1547 u96 96),(R u127 (R u111 Z2425 111) 127),Z3680⟩,⟨Z814,Z1877,Z2694,Z3861⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3981,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1115 82),Z2114,Z3007⟩,⟨⟨(R u65 Z443 65),Z4063,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1369,Z2271,Z3451⟩,⟨⟨Z633,Z4153,Z633,Z633⟩,(R u98 (R u65 Z1695 65) 98),(R Z2487 u128 128),Z3733⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),(R Z2751 u125 125),Z3896⟩⟩,⟨⟨⟨Z262,Z4006,Z262,Z262⟩,Z1211,(R u98 Z2158 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z512,Z4098,Z512,Z512⟩,(R u32 Z1411 32),Z2331,Z3539⟩,⟨Z666,Z1764,(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨Z952,(R u111 Z1989 111),Z2795,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3950,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1011 82),Z2043,Z2912⟩,⟨⟨Z333,Z4029,Z333,Z333⟩,Z1271,Z2223,(R u63 Z3265 63)⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,Z1490,Z2374,Z3616⟩,⟨Z735,(R u98 Z1828 98),Z2664,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3969,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1065,Z2070,Z2977⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,(R u82 Z1331 82),Z2256,Z3331⟩,⟨⟨Z614,Z4137,Z614,Z614⟩,(R u32 (R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31) 32),Z2435,Z3686⟩,⟨(R Z826 u96 96),Z1888,Z2700,Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1141,(R u34 Z2122 34),Z3016⟩,⟨⟨(R u65 Z450 65),Z4081,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3462⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,(R u98 Z1732 98),Z2512,Z3739⟩,⟨(R u82 Z912 82),(R u98 Z1943 98),Z2757,Z3901⟩⟩,⟨⟨⟨Z288,Z4012,Z288,Z288⟩,Z1218,Z2170,(R Z3123 u128 128)⟩,⟨⟨Z519,Z4102,Z519,Z519⟩,Z1424,Z2338,Z3553⟩,⟨Z671,Z1791,(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z962,Z2011,Z2805,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3955,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1032,Z2052,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z350,Z4033,Z350,Z350⟩,Z1280,Z2229,(R u63 Z3269 63)⟩,⟨⟨Z562,Z4123,Z562,Z562⟩,(R (R Z1499 u95 95) u125 125),Z2380,Z3620⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1839 98),Z2680,Z3840⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z1074,Z2088,Z2992⟩,⟨⟨(R u1 Z408 1),Z4054,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1341,Z2261,Z3339⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,(R u32 (R (R (R Z1631 u16 16) u24 24) u31 31) 32),(R (R Z2459 u16 16) u47 47),Z3716⟩,⟨(R u18 (R u1 Z840 1) 18),Z1900,(R (R Z2724 u55 55) u61 61),Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3994,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2131 34),Z3087⟩,⟨⟨Z460,Z4085,Z460,Z460⟩,(R (R Z1393 u95 95) u123 123),(R u111 Z2304 111),Z3467⟩,⟨⟨Z653,Z4163,Z653,Z653⟩,(R u98 Z1739 98),Z2538,Z3758⟩,⟨Z922,Z1955,Z2781,Z3907⟩⟩,⟨⟨⟨Z308,Z4016,Z308,Z308⟩,(R Z1230 u96 96),(R (R Z2191 u47 47) u59 59),(R (R Z3199 u30 30) u61 61)⟩,⟨⟨Z528,Z4106,Z528,Z528⟩,Z1436,Z2344,Z3577⟩,⟨Z700,Z1795,Z2624,Z3799⟩,⟨Z966,Z2016,(R (R Z2881 u24 24) u55 55),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),Z2021,Z2901⟩,⟨⟨Z317,Z4022,Z317,Z317⟩,Z1247,Z2200,Z3222⟩,⟨⟨Z541,Z4112,Z541,Z541⟩,Z1447,Z2363,Z3593⟩,⟨Z718,(R u34 Z1810 34),(R (R Z2646 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3961,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1051,Z2058,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z392,Z4040,Z392,Z392⟩,(R u18 Z1303 18),Z2240,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z595,Z4129,Z595,Z595⟩,Z1536,(R u127 (R u111 Z2420 111) 127),Z3641⟩,⟨(R Z771 u95 95),Z1854,Z2691,Z3858⟩⟩,⟨⟨⟨Z187,Z3978,Z187,Z187⟩,(R u82 Z1109 82),Z2102,Z3001⟩,⟨⟨(R u65 Z437 65),Z4059,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1364 u31 31) u59 59),Z2268,Z3432⟩,⟨⟨Z625,Z4150,Z625,Z625⟩,(R u98 (R u65 Z1689 65) 98),(R u111 Z2466 111),Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),(R (R Z2747 u119 119) u125 125),Z3884⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3999,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2152 98),Z3111⟩,⟨⟨Z498,Z4094,Z498,Z498⟩,(R u32 Z1401 32),(R u111 Z2315 111),Z3506⟩,⟨Z659,Z1751,(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨Z948,(R (R Z1983 u47 47) u55 55),Z2789,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3945,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),Z2029,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z329,Z4026,Z329,Z329⟩,Z1264,(R u111 Z2209 111),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,(R (R Z1473 u31 31) u61 61),Z2369,Z3613⟩,⟨Z722,Z1824,Z2654,Z3829⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1059,Z2063,Z2965⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,(R u82 Z1323 82),Z2252,Z3325⟩,⟨⟨Z604,Z4134,Z604,Z604⟩,(R Z1549 u96 96),(R u127 (R u111 Z2427 111) 127),Z3682⟩,⟨Z816,Z1881,Z2696,Z3863⟩⟩,⟨⟨⟨Z194,Z3982,Z194,Z194⟩,(R u82 Z1120 82),Z2115,Z3010⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1370,Z2276,Z3452⟩,⟨⟨Z634,Z4154,Z634,Z634⟩,(R u34 (R Z1729 u2 2) 34),Z2488,Z3735⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),(R (R Z2752 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨Z275,Z4008,Z275,Z275⟩,Z1212,(R u98 Z2160 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z513,Z4099,Z513,Z513⟩,(R u32 Z1412 32),Z2332,Z3540⟩,⟨Z667,Z1766,Z2594,Z3774⟩,⟨Z953,(R u111 Z1993 111),Z2799,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1012 82),Z2045,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z334,Z4030,Z334,Z334⟩,Z1273,Z2224,(R u63 Z3266 63)⟩,⟨⟨Z558,Z4120,Z558,Z558⟩,(R (R Z1495 u95 95) u125 125),Z2375,Z3617⟩,⟨(R (R Z746 u16 16) u47 47),(R u98 Z1829 98),Z2673,Z3835⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1069,Z2076,Z2978⟩,⟨⟨Z404,Z4051,Z404,Z404⟩,(R u82 Z1332 82),Z2257,Z3333⟩,⟨⟨Z615,Z4138,Z615,Z615⟩,(R u32 (R (R (R Z1628 u24 24) u30 30) u31 31) 32),Z2446,Z3688⟩,⟨(R Z827 u96 96),Z1892,Z2707,Z3873⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3990,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),(R u34 Z2125 34),Z3017⟩,⟨⟨(R u65 Z452 65),Z4082,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3463⟩,⟨⟨Z650,Z4160,Z650,Z650⟩,(R u98 Z1735 98),Z2513,Z3741⟩,⟨(R u82 Z914 82),(R u98 Z1948 98),Z2761,Z3902⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4013,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1224,Z2172,Z3177⟩,⟨⟨Z522,Z4103,Z522,Z522⟩,Z1428,Z2339,Z3572⟩,⟨(R (R Z694 u16 16) u30 30),Z1792,(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨Z963,Z2013,Z2859,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3956,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,Z2053,Z2946⟩,⟨⟨Z352,Z4034,Z352,Z352⟩,Z1282,Z2230,(R u63 Z3270 63)⟩,⟨⟨Z564,Z4124,Z564,Z564⟩,Z1532,(R u127 (R u111 Z2411 111) 127),Z3632⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1840 98),Z2681,Z3841⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3974,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1076,Z2089,Z2994⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1343,Z2262,Z3341⟩,⟨⟨Z619,Z4145,Z619,Z619⟩,(R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32),(R (R Z2460 u16 16) u47 47),Z3718⟩,⟨(R u82 (R u65 Z859 65) 82),Z1901,(R (R Z2726 u55 55) u61 61),Z3880⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3995,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1156,(R u34 Z2132 34),(R Z3092 u59 59)⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,Z1394,(R u111 Z2306 111),Z3488⟩,⟨⟨Z654,Z4164,Z654,Z654⟩,(R u98 Z1740 98),Z2539,Z3759⟩,⟨Z934,Z1958,Z2782,Z3908⟩⟩,⟨⟨⟨Z309,Z4017,Z309,Z309⟩,(R Z1234 u96 96),(R (R Z2193 u47 47) u59 59),(R (R Z3200 u30 30) u61 61)⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,Z1440,Z2345,Z3578⟩,⟨Z701,Z1796,Z2630,Z3801⟩,⟨Z967,Z2017,(R (R Z2883 u24 24) u55 55),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),Z2025,Z2904⟩,⟨⟨Z318,Z4023,Z318,Z318⟩,Z1248,(R u111 Z2201 111),Z3223⟩,⟨⟨Z542,Z4113,Z542,Z542⟩,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2365,Z3594⟩,⟨Z719,(R u34 Z1811 34),Z2647,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3962,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1053,Z2059,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z393,Z4041,Z393,Z393⟩,(R u82 Z1316 82),Z2242,Z3317⟩,⟨⟨Z596,Z4131,Z596,Z596⟩,Z1545,(R u127 (R u111 Z2422 111) 127),Z3658⟩,⟨Z804,Z1866,Z2692,Z3859⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3979,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1113 82),Z2106,Z3003⟩,⟨⟨(R u65 Z440 65),Z4060,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1366 u31 31) u59 59),Z2269,Z3437⟩,⟨⟨Z628,Z4151,Z628,Z628⟩,(R u98 (R u65 Z1692 65) 98),(R u111 Z2468 111),Z3726⟩,⟨(R u82 Z901 82),(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125),Z3885⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4000,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2154 98),Z3112⟩,⟨⟨Z501,Z4095,Z501,Z501⟩,Z1404,(R Z2327 u125 125),Z3536⟩,⟨Z664,Z1754,(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨Z950,(R (R Z1984 u47 47) u55 55),Z2793,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3948,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),Z2031,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z330,Z4027,Z330,Z330⟩,Z1265,(R u111 Z2214 111),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z548,Z4117,Z548,Z548⟩,Z1478,Z2370,Z3614⟩,⟨Z723,(R u98 Z1826 98),Z2655,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3967,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1063,Z2064,Z2966⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,(R u82 Z1325 82),Z2253,Z3327⟩,⟨⟨Z612,Z4135,Z612,Z612⟩,(R Z1550 u96 96),(R u127 (R u111 Z2428 111) 127),Z3683⟩,⟨Z818,Z1886,Z2697,Z3864⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3984,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),Z2117,Z3013⟩,⟨⟨(R u65 Z447 65),Z4079,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1375,Z2283,Z3456⟩,⟨⟨Z643,Z4156,Z643,Z643⟩,(R u98 Z1730 98),Z2499,Z3737⟩,⟨(R u82 Z909 82),(R u98 Z1937 98),Z2753,Z3899⟩⟩,⟨⟨⟨Z276,Z4009,Z276,Z276⟩,Z1214,(R u98 Z2161 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z517,Z4100,Z517,Z517⟩,(R u32 Z1413 32),Z2333,Z3542⟩,⟨Z668,Z1780,Z2610,Z3784⟩,⟨Z960,(R u111 Z1995 111),Z2802,Z3923⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3952,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1023,Z2047,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z347,Z4031,Z347,Z347⟩,Z1274,Z2226,(R u63 Z3267 63)⟩,⟨⟨Z559,Z4121,Z559,Z559⟩,(R (R Z1496 u95 95) u125 125),Z2376,Z3618⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1836 98),Z2678,Z3837⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1070,Z2077,Z2990⟩,⟨⟨Z405,Z4052,Z405,Z405⟩,(R u82 Z1334 82),Z2258,Z3335⟩,⟨⟨Z616,Z4139,Z616,Z616⟩,(R u32 (R (R (R Z1629 u16 16) u30 30) u31 31) 32),(R Z2456 u47 47),Z3697⟩,⟨(R Z828 u96 96),Z1894,(R (R Z2721 u55 55) u61 61),Z3874⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3992,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1153 u24 24) u31 31) u55 55),(R u34 Z2126 34),Z3071⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,(R Z1391 u123 123),(R (R Z2302 u47 47) u61 61),Z3464⟩,⟨⟨Z651,Z4161,Z651,Z651⟩,(R u98 Z1736 98),Z2525,Z3745⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1949 98),Z2767,Z3905⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4014,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,Z2174,Z3194⟩,⟨⟨Z524,Z4104,Z524,Z524⟩,Z1429,Z2341,Z3574⟩,⟨(R (R Z695 u16 16) u30 30),Z1793,(R (R Z2620 u55 55) u59 59),Z3791⟩,⟨Z964,Z2014,Z2871,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3957,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,Z2054,Z2947⟩,⟨⟨Z357,Z4037,Z357,Z357⟩,Z1285,Z2231,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z565,Z4125,Z565,Z565⟩,Z1533,(R u127 (R u111 Z2414 111) 127),Z3633⟩,⟨(R u111 Z754 111),(R u98 Z1841 98),Z2682,Z3848⟩⟩,⟨⟨⟨Z172,Z3975,Z172,Z172⟩,(R u82 Z1103 82),Z2093,Z2995⟩,⟨⟨(R u1 Z421 1),Z4056,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1344,Z2265,Z3355⟩,⟨⟨Z620,Z4146,Z620,Z620⟩,(R u34 (R u1 Z1666 1) 34),(R u111 Z2462 111),Z3719⟩,⟨(R u82 (R u65 Z862 65) 82),Z1904,Z2732,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3996,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1161,(R u98 Z2145 98),(R Z3093 u59 59)⟩,⟨⟨(R Z483 u2 2),Z4089,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u32 Z1395 32),Z2307,Z3495⟩,⟨⟨Z656,Z4165,Z656,Z656⟩,(R u98 Z1742 98),(R u34 (R u18 Z2551 18) 34),Z3760⟩,⟨Z935,Z1962,Z2783,Z3909⟩⟩,⟨⟨⟨Z310,Z4018,Z310,Z310⟩,Z1235,(R (R Z2195 u47 47) u59 59),(R (R Z3201 u30 30) u61 61)⟩,⟨⟨Z530,Z4108,Z530,Z530⟩,(R Z1441 u96 96),Z2354,Z3579⟩,⟨Z705,Z1798,(R (R Z2641 u119 119) u123 123),Z3803⟩,⟨Z970,Z2018,(R (R Z2884 u24 24) u55 55),Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3943,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),Z2026,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z320,Z4024,Z320,Z320⟩,Z1259,(R u111 Z2203 111),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z544,Z4114,Z544,Z544⟩,(R (R (R Z1470 u30 30) u31 31) u61 61),Z2367,Z3595⟩,⟨Z720,(R u34 Z1813 34),Z2652,Z3827⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1057,Z2061,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z396,Z4043,Z396,Z396⟩,(R u82 Z1319 82),Z2247,Z3318⟩,⟨⟨Z597,Z4132,Z597,Z597⟩,Z1546,(R u127 (R u111 Z2424 111) 127),Z3661⟩,⟨Z808,Z1867,Z2693,Z3860⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3980,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1114 82),Z2112,Z3004⟩,⟨⟨(R u65 Z441 65),Z4061,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1367 u31 31) u59 59),Z2270,Z3445⟩,⟨⟨Z631,Z4152,Z631,Z631⟩,(R u98 (R u65 Z1694 65) 98),(R u111 Z2470 111),Z3729⟩,⟨(R u82 Z902 82),(R u34 Z1918 34),(R (R Z2750 u119 119) u125 125),Z3886⟩⟩,⟨⟨⟨Z244,Z4004,Z244,Z244⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2157 98),Z3113⟩,⟨⟨(R Z510 u66 66),Z4096,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1407 32),Z2329,Z3538⟩,⟨Z665,Z1763,(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨Z951,(R u111 Z1986 111),Z2794,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3949,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1010 82),Z2040,(R Z2911 u128 128)⟩,⟨⟨Z332,Z4028,Z332,Z332⟩,Z1268,(R Z2220 u123 123),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z550,Z4118,Z550,Z550⟩,Z1479,Z2371,Z3615⟩,⟨Z724,(R u98 Z1827 98),Z2656,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3968,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1064,Z2065,Z2971⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,(R u82 Z1329 82),Z2255,Z3328⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,(R Z1552 u96 96),(R u111 Z2430 111),Z3684⟩,⟨Z821,Z1887,Z2699,Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3985,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,(R u34 Z2119 34),Z3015⟩,⟨⟨(R u65 Z449 65),Z4080,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1381,(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨⟨Z646,Z4157,Z646,Z646⟩,(R u98 Z1731 98),Z2511,Z3738⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z2755,Z3900⟩⟩,⟨⟨⟨Z282,Z4010,Z282,Z282⟩,Z1215,(R u98 Z2163 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z518,Z4101,Z518,Z518⟩,Z1423,Z2337,Z3543⟩,⟨Z670,Z1781,(R (R Z2615 u55 55) u59 59),Z3786⟩,⟨Z961,(R Z2007 u119 119),Z2804,Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3954,Z88,Z88⟩,Z1025,Z2051,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z348,Z4032,Z348,Z348⟩,Z1277,Z2228,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z560,Z4122,Z560,Z560⟩,(R (R Z1497 u95 95) u125 125),Z2377,Z3619⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1837 98),Z2679,Z3839⟩⟩,⟨⟨⟨Z139,Z3972,Z139,Z139⟩,Z1072,Z2083,Z2991⟩,⟨⟨Z406,Z4053,Z406,Z406⟩,Z1337,Z2259,Z3337⟩,⟨⟨Z617,Z4140,Z617,Z617⟩,(R u32 (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) 32),(R (R Z2458 u16 16) u47 47),Z3706⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,(R (R Z2722 u55 55) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3993,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R (R Z1154 u24 24) u31 31) u55 55),(R u34 Z2128 34),Z3085⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,(R (R Z1392 u95 95) u123 123),(R u111 Z2303 111),Z3465⟩,⟨⟨Z652,Z4162,Z652,Z652⟩,(R u98 Z1737 98),Z2537,Z3756⟩,⟨Z917,(R u98 Z1950 98),Z2768,Z3906⟩⟩,⟨⟨⟨Z300,Z4015,Z300,Z300⟩,(R Z1229 u96 96),Z2179,(R Z3198 u61 61)⟩,⟨⟨Z525,Z4105,Z525,Z525⟩,Z1430,Z2342,Z3575⟩,⟨Z698,Z1794,Z2623,Z3792⟩,⟨Z965,Z2015,(R Z2880 u55 55),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3959,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1039,Z2056,Z2948⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4038,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1286,Z2233,(R u63 Z3272 63)⟩,⟨⟨(R Z590 u16 16),Z4126,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1534,(R u127 (R u111 Z2416 111) 127),Z3635⟩,⟨(R u111 Z757 111),Z1850,Z2683,Z3849⟩⟩,⟨⟨⟨Z184,Z3976,Z184,Z184⟩,(R u82 Z1107 82),Z2096,Z2997⟩,⟨⟨(R u1 Z424 1),Z4057,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1349,Z2266,Z3395⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,(R u34 (R u1 Z1668 1) 34),(R u111 Z2463 111),Z3721⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,Z2733,Z3882⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3997,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1176 u95 95),(R u98 Z2148 98),(R Z3094 u59 59)⟩,⟨⟨Z486,Z4090,Z486,Z486⟩,(R u32 Z1399 32),Z2309,Z3496⟩,⟨⟨Z657,Z4166,Z657,Z657⟩,(R u98 (R Z1745 u66 66) 98),(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨Z937,(R (R Z1979 u47 47) u55 55),Z2787,Z3912⟩⟩,⟨⟨⟨Z314,Z4020,Z314,Z314⟩,Z1236,(R (R Z2196 u47 47) u59 59),Z3220⟩,⟨⟨Z531,Z4109,Z531,Z531⟩,(R Z1442 u96 96),Z2358,Z3589⟩,⟨Z709,Z1799,(R (R Z2642 u119 119) u123 123),Z3805⟩,⟨(R u18 Z974 18),Z2019,Z2897,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
