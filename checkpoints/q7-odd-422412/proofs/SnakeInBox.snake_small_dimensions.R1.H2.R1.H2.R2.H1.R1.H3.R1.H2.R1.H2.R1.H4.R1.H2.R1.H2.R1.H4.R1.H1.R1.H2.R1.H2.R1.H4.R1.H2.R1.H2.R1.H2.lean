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
private def s1872410 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1378130076700524562) (lf 139103053766869) (lf 3457387)) (node (lf 114909770817673) (lf 139100905971869) (lf 132506789404841) (lf 128653061865496)) (node (lf 102815008776331) (lf 8634058124478159274122) (lf 1099011914909499570) (lf 1425475)) (node (lf 127005875298439) (lf 14832836821) (lf 3244315) (lf 131955220676686))) (node (node (lf 11208302727) (lf 12416622771) (lf 1794207) (lf 3539315)) (node (lf 7748434236364146507923) (lf 1646787) (lf 130307900334251) (lf 15369207836)) (node (lf 10805829787) (lf 44535523139655) (lf 134706483601589) (lf 1597622)) (node (lf 15637749897) (lf 119311441649815) (lf 3506497) (lf 128657491050586))) (node (node (lf 11476770955) (lf 101167352135830) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 100615985488019) (lf 113812943986823) (lf 139104127639725) (lf 1294437)) (node (lf 1008894837821472912) (lf 62128917192783) (lf 136905574121688) (lf 14362820694)) (node (lf 8633913990596238000266) (lf 136904298930389) (lf 3490127) (lf 16913309820))) (node (node (lf 96216999387275) (lf 136901614182553) (lf 1612345848116068390) (lf 85772107743256)) (node (lf 7969822190145161576596) (lf 15638143177) (lf 132507057660081) (lf 1597603)) (node (lf 1876137) (lf 63228026183699) (lf 139104060407996) (lf 15033983072)) (node (lf 96768768688294) (lf 14832853147) (lf 3375457) (lf 96768768688294)))) (node (node (node (lf 1597575) (lf 102816485367955) (lf 139103322218701) (lf 3375473)) (node (lf 1204243) (lf 2621496) (lf 136905372803241) (lf 138548666662936)) (node (lf 120409073868939) (lf 6241787981) (lf 66528306159701) (lf 14631157850)) (node (lf 3825541159) (lf 14832803989) (lf 3178789) (lf 14362124374))) (node (node (lf 11208417415) (lf 12685090997) (lf 1008926177661403294) (lf 3375481)) (node (lf 86321931657363) (lf 1745097) (lf 129207784521898) (lf 138548935098396)) (node (lf 10671579287) (lf 1504245711217672206) (lf 9150688575524852891828) (lf 15033876576)) (node (lf 96218878664843) (lf 1777753) (lf 3195205) (lf 126458870415456))) (node (node (lf 11476885643) (lf 3825639449) (lf 8929278099347788546210) (lf 12214992912)) (node (lf 118209782210711) (lf 8486430125394151096454) (lf 132507057627309) (lf 16107421808)) (node (lf 417827) (lf 62128917192777) (lf 136904768684216) (lf 1876154)) (node (lf 11611234445) (lf 136903761928345) (lf 3408215) (lf 133056611369066))) (node (node (lf 113811198713999) (lf 103916399583387) (lf 1044962122311188646) (lf 11678187544)) (node (lf 50029725442067) (lf 50033081294923) (lf 132506722107568) (lf 14631067738)) (node (lf 1026919682631073954) (lf 133605361377491) (lf 3227907) (lf 15704342595)) (node (lf 97318524526737) (lf 14698504347) (lf 3490145) (lf 97318524526737)))) (node (node (node (lf 1335443) (lf 133602945163411) (lf 9298167940976811344076) (lf 3482023)) (node (lf 5570256915) (lf 680003) (lf 9150634525732254580904) (lf 11678220316)) (node (lf 1279072873654468620) (lf 14832738507) (lf 68727329169461) (lf 15436464230)) (node (lf 11879653543) (lf 1540279456911474758) (lf 3211559) (lf 131955757547606))) (node (node (lf 40133852274697) (lf 16443154581) (lf 193520556802128) (lf 3187075)) (node (lf 47830433718291) (lf 1876181) (lf 68726792478765) (lf 1491102)) (node (lf 88521357631641) (lf 13893165199) (lf 1693419988130267224) (lf 15704965226)) (node (lf 129204227498123) (lf 53332287348761) (lf 3375433) (lf 136354475212896))) (node (node (lf 24740957888523) (lf 8120639513) (lf 958565) (lf 113259361976336)) (node (lf 1253401) (lf 99135754527527676485877768) (lf 9298240007367613317292) (lf 1425443)) (node (lf 1466531) (lf 132506252353737) (lf 208915598835820) (lf 16241868914)) (node (lf 15906250925) (lf 9150593986187843141784) (lf 3539287) (lf 138554706460786))) (node (node (lf 96217938911367) (lf 103366643826842) (lf 1908841) (lf 13087473688)) (node (lf 87421711769739) (lf 99739700883462732043010058) (lf 1666395641519685682) (lf 15436374118)) (node (lf 96218610196615) (lf 8043744303020015894674) (lf 3350935) (lf 16241279043)) (node (lf 132503030849681) (lf 53332555817037) (lf 3309923) (lf 132503030849681)))) (node (node (node (lf 1543626759) (lf 8929061900174174208146) (lf 1843407) (lf 3391859)) (node (lf 14161207443) (lf 1728707) (lf 1630362445917470762) (lf 13087506460)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 136905641320661) (lf 16644423800)) (node (lf 12416589993) (lf 14564384979) (lf 3350935) (lf 123159932829786))) (node (node (lf 1812062219) (lf 101717107859607) (lf 123709890961569) (lf 3416479)) (node (lf 87421443301511) (lf 56630151028807) (lf 139104396091627) (lf 13825720398)) (node (lf 123705863954585) (lf 62127843434573) (lf 136905641238745) (lf 16912924796)) (node (lf 129205167022219) (lf 136903762043093) (lf 3359055) (lf 16108003440))) (node (node (lf 1171471) (lf 101717107875993) (lf 2007269) (lf 131951059927056)) (node (lf 119307817394327) (lf 13490512009) (lf 202317723697232) (lf 1523747)) (node (lf 1417379) (lf 50033618231379) (lf 139104664527037) (lf 14362001475)) (node (lf 97318524510375) (lf 1558296054712582170) (lf 3473755) (lf 97318524510375))) (node (node (lf 7600770206283894702214) (lf 139100906021045) (lf 66527500755017) (lf 123155503644696)) (node (lf 102814874558603) (lf 129207314800843) (lf 134156727894226) (lf 16644333688)) (node (lf 127004935774343) (lf 102762974726248130400632852) (lf 3383707) (lf 117661569302606)) (node (lf 1080961229026328720) (lf 68725987057749) (lf 3457383) (lf 1080961229026328720))))) (node (node (node (node (lf 1138823) (lf 102816619602099) (lf 139103053766861) (lf 3506539)) (node (lf 6493974569610265067656) (lf 139100905906333) (lf 136904835915977) (lf 131951596797976)) (node (lf 120407194820747) (lf 1679437) (lf 133605831098546) (lf 1597614)) (node (lf 6715398561535624495238) (lf 16443449557) (lf 3326235) (lf 138552290541646))) (node (node (lf 10134610055) (lf 12685058227) (lf 1761487) (lf 3277173)) (node (lf 15944596496403) (lf 1679555) (lf 129758144512202) (lf 126454307012636)) (node (lf 10805829783) (lf 1504246261309063238) (lf 139104933028053) (lf 13825917006)) (node (lf 8560118009301034123400) (lf 14430134471) (lf 3522881) (lf 133055537627226))) (node (node (lf 10403045515) (lf 101167352037526) (lf 133606435250403) (lf 10604380176)) (node (lf 118208171532435) (lf 127007486173319) (lf 130307900154029) (lf 1876126)) (node (lf 1008894837687255184) (lf 53331750412305) (lf 136905574121656) (lf 14631256154)) (node (lf 7315234859) (lf 136903762026649) (lf 3342675) (lf 128658296356966))) (node (node (lf 87420906365063) (lf 833265998702641304) (lf 1612345298024710182) (lf 10604445720)) (node (lf 7969822186296669536392) (lf 14564270217) (lf 132506990739664) (lf 13825761358)) (node (lf 1482925) (lf 102158438020455122562727954) (lf 1139544861982818492) (lf 1597541)) (node (lf 96768768688270) (lf 121510733439131) (lf 3408225) (lf 96768768688270)))) (node (node (node (lf 1204363) (lf 133603213615283) (lf 139103322218653) (lf 3408241)) (node (lf 1812127763) (lf 1597507) (lf 136904835670185) (lf 10604478492)) (node (lf 8043492070650799079562) (lf 7315529805) (lf 68727329415221) (lf 15033811040)) (node (lf 7046766631) (lf 16443416725) (lf 3195173) (lf 15369683030))) (node (node (lf 13355901063) (lf 16443187381) (lf 1843297) (lf 3408249)) (node (lf 954862087250813074) (lf 1876169) (lf 1941613) (lf 1294371)) (node (lf 10671579279) (lf 14027448519) (lf 9298262528114529304756) (lf 1491045)) (node (lf 129204361732267) (lf 53332287348821) (lf 3260741) (lf 128657893703776))) (node (node (lf 13624369291) (lf 8120639541) (lf 827491) (lf 12483428368)) (node (lf 118209782145159) (lf 8486466154191170060422) (lf 139104127393965) (lf 16241639538)) (node (lf 811043) (lf 62128917192721) (lf 2072701) (lf 15436562534)) (node (lf 15906218155) (lf 9150593986187843240136) (lf 3424599) (lf 133057014022256))) (node (node (lf 96217938911371) (lf 102816351084699) (lf 1044962122311188646) (lf 12215058456)) (node (lf 50029725442059) (lf 58829979639883) (lf 1990771) (lf 15033720928)) (node (lf 1368103) (lf 133605092909203) (lf 3260675) (lf 15705071722)) (node (lf 132503030849709) (lf 990912328639266970) (lf 3514795) (lf 132503030849709)))) (node (node (node (lf 1597587) (lf 133603213598867) (lf 8265136760400524181660) (lf 3506545)) (node (lf 12013707411) (lf 811075) (lf 9150666052578913616040) (lf 12215091228)) (node (lf 121506572230797) (lf 15906480331) (lf 112434676543674628493180980) (lf 15704899690)) (node (lf 12416524455) (lf 1540279456911474710) (lf 3162419) (lf 133055269191766))) (node (node (lf 900812294115631238) (lf 9002857885867424759956) (lf 193520556769360) (lf 3219847)) (node (lf 47830433718279) (lf 1026937276964864194) (lf 59930564993069) (lf 1523870)) (node (lf 88521357631633) (lf 936862535504150670) (lf 1693419988130267192) (lf 16107618416)) (node (lf 102816082649227) (lf 66526426882073) (lf 3162443) (lf 138553498501216))) (node (node (lf 24740957921293) (lf 11511308765289616048152) (lf 1876195) (lf 117657408552976)) (node (lf 48929945346069) (lf 14027399367) (lf 1974385) (lf 1425571)) (node (lf 1859747) (lf 132506252353681) (lf 208915598835804) (lf 16644522104)) (node (lf 12684992653) (lf 1794139) (lf 3359067) (lf 12684992653))) (node (node (lf 113810124955783) (lf 103366643761306) (lf 66528037642343) (lf 113259898847256)) (node (lf 102815008792731) (lf 99740291233316286277107722) (lf 1666395090623021106) (lf 15704809578)) (node (lf 127005338443943) (lf 8929206032956583854226) (lf 3416479) (lf 16241942642)) (node (lf 132503030833297) (lf 68725987057755) (lf 3342691) (lf 132503030833297)))) (node (node (node (lf 4764852231) (lf 1482805) (lf 1843359) (lf 3424627)) (node (lf 12013756563) (lf 1859779) (lf 1630362445917274154) (lf 117658213859356)) (node (lf 8117414157133615939724) (lf 15906611405) (lf 136905641320629) (lf 16912859260)) (node (lf 11879653513) (lf 119311441748119) (lf 3375425) (lf 14630559834))) (node (node (lf 2885804043) (lf 100617327796375) (lf 1859683) (lf 3473789)) (node (lf 100615985504407) (lf 56630687948871) (lf 132507057873101) (lf 14362591318)) (node (lf 123705863954577) (lf 53331750412361) (lf 136905641238713) (lf 1523779)) (node (lf 6862972516324592599178) (lf 136904298930391) (lf 3408207) (lf 16241279077))) (node (node (lf 43431850270727) (lf 136901614297257) (lf 1892455) (lf 133050571571216)) (node (lf 101715631349909) (lf 14564335817) (lf 202317723664464) (lf 1523875)) (node (lf 1482915) (lf 63228026200147) (lf 139104597410012) (lf 14362894422)) (node (lf 97318524510351) (lf 1558295504352788506) (lf 3490139) (lf 97318524510351))) (node (node (lf 1187857) (lf 103916399599773) (lf 66527500754985) (lf 10201374744)) (node (lf 120409073885339) (lf 129206509461643) (lf 134156727894194) (lf 16912769148)) (node (lf 100617059360903) (lf 14564368595) (lf 3211535) (lf 119860592590926)) (node (lf 1080961229026295952) (lf 53332555767837) (lf 3506535) (lf 1080961229026295952))))) (node (node (node (node (lf 1204359) (lf 100617462112403) (lf 139103053766813) (lf 3539307)) (node (lf 7674638256168252850316) (lf 851282596235411612) (lf 136904835915945) (lf 133051108442136)) (node (lf 120409073901723) (lf 5436448843) (lf 2007157) (lf 13825851470)) (node (lf 8486285992611741450374) (lf 14564368533) (lf 3490077) (lf 119861129461846))) (node (node (lf 11208351879) (lf 12148170901) (lf 1761439) (lf 3309941)) (node (lf 29139004497941) (lf 1745091) (lf 129758144512170) (lf 128653330300956)) (node (lf 10805829775) (lf 1504246261309063182) (lf 139104933028021) (lf 14362787926)) (node (lf 1400875) (lf 14430036119) (lf 3547567) (lf 138553095848026))) (node (node (lf 11476787339) (lf 100617260679318) (lf 8634112179769926238370) (lf 10939924496)) (node (lf 118209782145171) (lf 8486466157489772093634) (lf 139104396091597) (lf 15436333158)) (node (lf 1335331) (lf 62127843434513) (lf 136905573990584) (lf 15033909344)) (node (lf 11879686315) (lf 136904298930377) (lf 3424597) (lf 133056342933606))) (node (node (lf 96216999387271) (lf 1116994424494424216) (lf 127558852821190) (lf 10200834072)) (node (lf 7969822190145161576584) (lf 15638012041) (lf 132506990739632) (lf 14362632278)) (node (lf 1876141) (lf 133605092925651) (lf 3162371) (lf 1876163)) (node (lf 96768768655502) (lf 121510733373595) (lf 3440993) (lf 96768768655502)))) (node (node (node (lf 1335435) (lf 102816619585683) (lf 139103053717661) (lf 3441009)) (node (lf 3422740499) (lf 581699) (lf 9150666052579048063144) (lf 10469269532)) (node (lf 1286173) (lf 100344827939109294114947084) (lf 68727597867093) (lf 1425509)) (node (lf 7046897705) (lf 1761367) (lf 3309861) (lf 126458199326806))) (node (node (lf 13356032135) (lf 12685058197) (lf 1585320401323098192) (lf 3424633)) (node (lf 954862087519248530) (lf 1745101) (lf 68727060930667) (lf 1335454)) (node (lf 10671546511) (lf 14027448463) (lf 9298276040562678857908) (lf 1876150)) (node (lf 102815948431499) (lf 53332287348809) (lf 3293509) (lf 131956428636256))) (node (node (lf 13624500363) (lf 3825541145) (lf 860261) (lf 9664225296)) (node (lf 7895918115861830975622) (lf 5436416071) (lf 8855504637150434525356) (lf 16644292728)) (node (lf 1368227) (lf 132505178595533) (lf 68727329366109) (lf 15704997994)) (node (lf 12685025453) (lf 8265118743802991411352) (lf 3473751) (lf 138554572243056))) (node (node (lf 113810124955787) (lf 846779546229620890) (lf 127558852591782) (lf 12483493912)) (node (lf 1270030489893355530) (lf 50033081278475) (lf 1666395641519816786) (lf 1335397)) (node (lf 1324080283297005574) (lf 133605361344659) (lf 3293443) (lf 16107044931)) (node (lf 97318524493969) (lf 1810525) (lf 3539297) (lf 97318524493969)))) (node (node (node (lf 873787397950750854) (lf 6863008549520194945170) (lf 1843419) (lf 3539313)) (node (lf 10403111059) (lf 1630403) (lf 1925227) (lf 12483526684)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 112434676557187076642734132) (lf 16107552880)) (node (lf 11342766217) (lf 1540279456911376406) (lf 3277107) (lf 136353804124246))) (node (node (lf 900812294652502150) (lf 101717107957927) (lf 1585320401323098192) (lf 3375485)) (node (lf 87421443301523) (lf 1630279) (lf 68727060930637) (lf 1294403)) (node (lf 123705863954589) (lf 1712209) (lf 1693419988130136120) (lf 16241836146)) (node (lf 129205167055019) (lf 66526963769369) (lf 3342667) (lf 15436914790))) (node (node (lf 918828891648401546) (lf 101717107974297) (lf 1908965) (lf 123154966773776)) (node (lf 10330573028832560988180) (lf 14564270279) (lf 1657386792527921232) (lf 1490979)) (node (lf 10773348927599370633250) (lf 8265082710607389065360) (lf 208915598770268) (lf 16912957564)) (node (lf 15906349229) (lf 1558296054712647754) (lf 3391835) (lf 15906349229))) (node (node (lf 113811198697607) (lf 102816283967642) (lf 62129454243913) (lf 117657945423896)) (node (lf 102814874558611) (lf 129206509478091) (lf 134706483716275) (lf 16107462768)) (node (lf 100616656707719) (lf 1744981) (lf 3482023) (lf 16644595832)) (node (lf 132503030800529) (lf 53332555816989) (lf 3359079) (lf 132503030800529)))) (node (node (node (lf 2617434119) (lf 7852171315) (lf 1794263) (lf 3473779)) (node (lf 14161240211) (lf 696397) (lf 1630361895557480490) (lf 119857237147676)) (node (lf 8117414155484147122316) (lf 15906480269) (lf 139104664576213) (lf 1523894)) (node (lf 15637815465) (lf 14564384967) (lf 3440961) (lf 15369715802))) (node (node (lf 5033287691) (lf 828762948696850582) (lf 63229100089443) (lf 3506557)) (node (lf 100615582834823) (lf 47834057990151) (lf 132507057873069) (lf 14631026778)) (node (lf 123705863905425) (lf 62127843434569) (lf 136905641107641) (lf 1597626)) (node (lf 8633913991695816810658) (lf 136903762043081) (lf 3440975) (lf 16242221170))) (node (node (lf 1215980696489771014) (lf 136901614297241) (lf 1612345848116297798) (lf 136349106503696)) (node (lf 101715631349897) (lf 15638077641) (lf 132507057856721) (lf 1597475)) (node (lf 1417385) (lf 63228026216531) (lf 139104597409980) (lf 14631329882)) (node (lf 96218744414351) (lf 14832853203) (lf 3539291) (lf 96218744414351))) (node (node (lf 88520417992841) (lf 139100906021037) (lf 136905372803303) (lf 15369175064)) (node (lf 102815008776339) (lf 129207314768011) (lf 134156727763122) (lf 1491118)) (node (lf 127005875364007) (lf 14832804051) (lf 3326223) (lf 123159127523406)) (node (lf 1080961228892078224) (lf 68725987057693) (lf 3359083) (lf 1080961228892078224))))) (node (node (node (node (lf 1335431) (lf 133602945179827) (lf 139103322218709) (lf 3285391)) (node (lf 7674638256168252850312) (lf 1135011022027194524) (lf 136905372803273) (lf 136349643374616)) (node (lf 120409073868947) (lf 6241755211) (lf 68727597867123) (lf 14362722390)) (node (lf 8486322021408760414342) (lf 16443482325) (lf 3522845) (lf 123159664394326))) (node (node (lf 13355835527) (lf 16443154611) (lf 1695903) (lf 3252619)) (node (lf 46731190542357) (lf 1679561) (lf 129758144315562) (lf 133051376877596)) (node (lf 87421577519247) (lf 1504246261309030414) (lf 139104664330421) (lf 14631223386)) (node (lf 102816082665643) (lf 972895731106496662) (lf 3178821) (lf 15369764960))) (node (node (lf 13624270987) (lf 1515577) (lf 8929260084949279064226) (lf 11678122000)) (node (lf 100615985488007) (lf 7896134315035445444742) (lf 139104396091565) (lf 15704768618)) (node (lf 319523) (lf 62127843418129) (lf 1121530463204868280) (lf 1523813)) (node (lf 12684992683) (lf 136904298930329) (lf 3359063) (lf 138553901154406))) (node (node (lf 96217938927759) (lf 103916399648939) (lf 127558852821158) (lf 10939990040)) (node (lf 1269787) (lf 1663051) (lf 132506990543024) (lf 14630469667)) (node (lf 1876149) (lf 133605361361107) (lf 3195139) (lf 15436636262)) (node (lf 96218677297294) (lf 14698569883) (lf 3473761) (lf 96218677297294)))) (node (node (node (lf 1597579) (lf 133603213631667) (lf 139103053652125) (lf 3457393)) (node (lf 5570224147) (lf 614467) (lf 8855486620552901755048) (lf 10940022812)) (node (lf 1279072873654468628) (lf 14027432139) (lf 68727597867061) (lf 1876142)) (node (lf 7046766601) (lf 47834326425623) (lf 3326245) (lf 128657222615126))) (node (node (lf 7305658333200028598407) (lf 16443220149) (lf 193520556802136) (lf 3449251)) (node (lf 1237015) (lf 1876173) (lf 62129722712109) (lf 1425566)) (node (lf 720663361889681550) (lf 13893197967) (lf 2039929) (lf 15436529766)) (node (lf 129205167038635) (lf 66526963769431) (lf 3342661) (lf 133055940280416))) (node (node (lf 15944059559947) (lf 8120639529) (lf 893029) (lf 13087408144)) (node (lf 7896026202252887867526) (lf 7047028745) (lf 9298226494919463764140) (lf 16912728188)) (node (lf 1400995) (lf 132506252353741) (lf 1711436585663037532) (lf 16107651184)) (node (lf 11879686285) (lf 9150593986187843240088) (lf 3490135) (lf 136355683172466))) (node (node (lf 113811198697611) (lf 103366643826858) (lf 127008761233574) (lf 10201096216)) (node (lf 87421711769747) (lf 58829174300683) (lf 1666395641519816754) (lf 1876131)) (node (lf 100617059377319) (lf 8929206034056162730178) (lf 3326211) (lf 16107724912)) (node (lf 132503030849705) (lf 53332555817045) (lf 3162467) (lf 132503030849705)))) (node (node (node (lf 1105927) (lf 8929043885775664726162) (lf 1843415) (lf 3359091)) (node (lf 12013723795) (lf 1663171) (lf 1630362445917470794) (lf 10469531676)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 139104933028083) (lf 16241770610)) (node (lf 15637749927) (lf 1540278906820018198) (lf 3211577) (lf 138552827412566))) (node (node (lf 1138699) (lf 101717107957911) (lf 15101305049) (lf 3391869)) (node (lf 100615582834835) (lf 47834058006599) (lf 68727060930605) (lf 1597598)) (node (lf 88521357598865) (lf 53331750412365) (lf 1693419987324829752) (lf 16644489336)) (node (lf 129204361715851) (lf 66526426767385) (lf 3440973) (lf 15705350250))) (node (node (lf 918828892453707914) (lf 136901614297269) (lf 1941733) (lf 15369109520)) (node (lf 10330573028832560988168) (lf 15638012103) (lf 202317723697256) (lf 1491107)) (node (lf 1384611) (lf 1728595) (lf 139104664527069) (lf 13826023502)) (node (lf 8707709976289488486540) (lf 1558296054712647706) (lf 3440987) (lf 8707709976289488486540))) (node (node (lf 113811198828687) (lf 103916399665309) (lf 62129454243881) (lf 119856968712216)) (node (lf 120407060603027) (lf 129206375243915) (lf 133605898215603) (lf 16241680498)) (node (lf 127005875314855) (lf 7852433491) (lf 3547567) (lf 16913031292)) (node (lf 797232803100295312) (lf 68725718605853) (lf 3408231) (lf 797232803100295312)))) (node (node (node (lf 4765048839) (lf 7852204085) (lf 1794255) (lf 3506547)) (node (lf 14161436819) (lf 11953940565911115726914) (lf 130307900334283) (lf 123155772080156)) (node (lf 8117414157133615890572) (lf 1695823) (lf 139104664576181) (lf 1491011)) (node (lf 15637881001) (lf 14564384919) (lf 3473729) (lf 126458467762266))) (node (node (lf 5033517067) (lf 101167352135846) (lf 106994141352965631956762658) (lf 3539325)) (node (lf 118209782161559) (lf 56630151012359) (lf 139104127639757) (lf 15033679968)) (node (lf 1008894837821505680) (lf 44535523123217) (lf 136904835801273) (lf 13825949774)) (node (lf 8633859947400709554314) (lf 136903762043033) (lf 3457359) (lf 16644874360))) (node (node (lf 87420906365067) (lf 136901614280857) (lf 1612345848116297766) (lf 138548129792016)) (node (lf 6789122479188201341064) (lf 14027399305) (lf 132507057856689) (lf 1335363)) (node (lf 1482921) (lf 50033618214931) (lf 139104597278908) (lf 15033172035)) (node (lf 792729753094504590) (lf 14832853195) (lf 3318163) (lf 792729753094504590))) (node (node (lf 97317584773257) (lf 139100906021021) (lf 132506789404873) (lf 126454038577176)) (node (lf 120407194820755) (lf 8043708269824413548682) (lf 1099011914909499570) (lf 1523886)) (node (lf 127005338427527) (lf 16443416787) (lf 3522841) (lf 15369617486)) (node (lf 1466419) (lf 139103322218715) (lf 3391851) (lf 1466419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaca3e9c3410645 0x19042fa47d585b6 0x15de2bb85a28faf 0x16742d1c62f0c59) (w 0x18b4317860c8fb3 0x11923edc4db0c1b 0x6d43a247dd8886 0x18bc2f247df8e16)) (q (w 0x10cc3f1c62d0fc3 0x136a3f3c5350fcb 0x11cc29847e988e6 0x1fb632086288fd7) (w 0x11743f7c7d70c51 0x17e23f8c4730fd6 0x1fce23185f98aea 0x1fd612281930481))) (q (q (w 0x128a3fbc2110029 0x124a3fcc2970536 0x190430447fb832e 0x15e42f084328ffb) (w 0x20060da81e68fff 0x200e05e817b0485 0x1a6a402c34b0865 0x1e1433a83f50262)) (q (w 0x10cc21883af076a 0x5441098014900f 0x164e31885929013 0xd2405c22b0a59) (w 0x1ff42fa480d8042 0x11c253480f89aa 0x6ac0f584bd03c6 0x71c0e5855c9023)))) (q (q (q (w 0x205625c84e29027 0x13f240bc17d08cd 0x18e42f148198a2e 0x2076218881b8c6e) (w 0x207e3ad86e50029 0x208637e80770e45 0x1b5c411c06b0029 0x1c6a412c6fd0e42)) (q (w 0x208e37d87771046 0x17a2413c5790c69 0x18442df48298bd6 0x15e42dc83268b7f) (w 0x17ac2e0482b8bc2 0x20b632085d28b83 0x1ba400a482f8bc2 0x20b431a46e98eba))) (q (q (w 0x1bec3bb80149063 0x1bac3b080148df7 0x1cf436d80148dd7 0x1d8607780f10db7) (w 0x163c14f85710b5d 0x102420382b28eef 0x20d60be81e09067 0x5241bc6370aa5)) (q (w 0x11642ad46ef8dde 0x18bc2e5483988ae 0x20f632085c69077 0x20fe29a83950c52) (w 0x1b5e39086d70029 0x912420c83b0b79 0x100c159484382fa 0x1c941d787368807))))) (q (q (q (q (w 0x20f42f048458e52 0x21262188395108f 0x1512425c6390c6d 0x18cc2c5484d877e) (w 0x5a22cbc1550b2e 0x1572372c78b0dca 0x163a3c5c45708b2 0x79a2b8c1550ae2)) (q (w 0x79a2c7c1b300de 0x8d400a884f8086 0x69c139826f0136 0x214e28b854490a3) (w 0x114c42ac45909f5 0x1b4035870490af 0x40407e86e890b3 0x6d40f0485b820a))) (q (q (w 0x217e0da84a690bb 0x13ea430c81b0869 0x110c25248638a2e 0x219e32085b890cb) (w 0x18e42ea48698bc2 0xf5c435c5c90bab 0x1f1c23e87cc90db 0x21be28b85408f8f)) (q (w 0x1184438c5f90b99 0xa541654873872a 0x21de0be846c90eb 0x5243cc17d03cd) (w 0x163e35b86b30b1e 0x21ee14a829b08dd 0x9ca129c59704a5 0x522cbc1b3109e)))) (q (q (q (w 0x52427c6d30e06 0x1b1a371c7570dc6 0x2b243ec6cb087a 0x6cc0f1487f844a) (w 0x612441c06f1103 0xb742484185829a 0x150a442c4e709ca 0x902443c45508b2)) (q (w 0x2de05b8889841a 0x222e16d82e109d1 0x1c62446c5750c1d 0x1e62447c707075e) (w 0x224634f87b307ee 0x224e0e381d5094d 0x20da2fec6410bf9 0x15ce29a862b0ae6))) (q (q (w 0x185a30dc62f0c35 0x12ac27248378c82 0x225e41b8608912b 0x14da413c8270c2d) (w 0x115c26748998c52 0x8841148270899f 0x159631885649137 0x22760aa80010b12)) (q (w 0x1b3244fc5090a69 0x18e430c48a18a0e 0x13bc41b86289147 0x15e430b84ee914b) (w 0x186431c85f6914f 0x22a627984630c33 0xca455c3850159 0x228436748ad85c6)))))) (q (q (q (q (q (w 0x31c06080149143 0x22c6425860a915f 0x154a459c1c50381 0x114c22348b58a0e) (w 0x11c254444782a6 0x1f8c29b48b7808a 0x12e42524435886a 0x1ff63fe85b89173)) (q (w 0x15d630785750b3d 0x100a45dc4b90ab5 0x14142af44018802 0x1844300440387da) (w 0x71c0e681e2917b 0x23060c881e2917f 0x138a2ffc6390bfd 0x11cc21a48c38956))) (q (q (w 0x141429a44358696 0x169c31885b2918b 0x213a178c29f05e2 0x1552039c07300ee) (w 0x20f430445b3895a 0x232625684d8918f 0x16e2465c3810565 0x67424847ed8fda)) (q (w 0xaca248c4e309ce 0xaca466c38305c6 0x57413248cf878a 0x15e430b84ec91a3) (w 0x234e1be82b28c2f 0x15042a4822b0a55 0x235e1d9853491ab 0x7e60fd815d03f1)))) (q (q (q (w 0x15042a2819f091d 0x23660ce854883f7 0x119a46dc1b703cd 0x64c0c248dd8306) (w 0x238612288df8482 0x199e33886670029 0x15e62bc86350aa9 0x169a471c60909b1)) (q (w 0x159614f80010aca 0x52472c19902d1 0xd44159415782ae 0x150422c88d486a3) (w 0x23a6107824491cf 0x552475c20f04e9 0xe0c2ad47778eee 0x1116229844491db))) (q (q (w 0x184a477c2d5058d 0xe1c27c48f18bd6 0x23d61ff855e91e7 0x23de2a0819f0a89) (w 0x5247cc55f0e35 0x140a47dc0c50196 0x81412048fd841e 0xba4176856491ff)) (q (w 0xb74169846c9203 0x8a40ea81689207 0x24162a288f70ab6 0x174a483c10504e1) (w 0x24261ea85798af2 0x13e423885050a61 0xd74392490b88ca 0x243621084250e4e))))) (q (q (q (q (w 0x13a2487c8690859 0x211c219491188fa 0x239248ac3951227 0x15042a488d50a36) (w 0xd7c1ac856491cb 0x233e1e088ce8acb 0x17621a7c34f06a1 0x12741ea86010c22)) (q (w 0x9ba300c2eb06a3 0x14da48bc227045e 0x1f9623983b50fca 0x10ba460c8c103cd) (w 0x246e1eb8919905e 0x176c27685eb0c3d 0x23c647885e8923b 0x135248fc20f09f5))) (q (q (w 0x13421a4c4750692 0x64413984e90ab2 0x89c0c1821502ba 0x248e260852c9243) (w 0x5dc11a81690a92 0x13e428182271242 0xb5c169837108ce 0x129416388ef0552)) (q (w 0x12f424949218886 0x148428c8169124b 0x5a42a28924924f 0x13ec1bd8207046a) (w 0x65c159892709f2 0x249e21286ae924b 0x5a2494c70306e2 0x13e428182271246)))) (q (q (q (w 0x249415484831252 0x119423781970306 0x110c381870f0da6 0x248c49389209247) (w 0xbec17e82f70096 0x1c3c36984a9094a 0xbde00584430e06 0xbee02f8137025d)) (q (w 0x10cc17ec8690645 0x248e25c871a9243 0x17d2492c3431229 0x5a22fac45d0ffe) (w 0x7ec11087ff897a 0x1c52494c54511ee 0x1f8421749239246 0x1f861ca85cb8b96))) (q (q (w 0x119a495c1b911d5 0x13440bb892d8902 0x6c4290851d02d2 0x1b4c22182f709f2) (w 0x10ba0d8c2ad0e1e 0x24ac37f492f876a 0x6440c2492b8dfa 0x17c4220845c830b)) (q (w 0x24ce10786fe9263 0x109c357493589fa 0x24d628c8934926f 0xf6400e84791201) (w 0x174c231845d072a 0x17ac32085fb0b8e 0x246c2f485e106be 0x1c2434883f5085e))))))) (q (q (q (q (q (q (w 0x223c357842101e2 0x39c38686d10e02 0x1c6438387050576 0x24e620d86ae8ba7) (w 0xdd42e9893b8e16 0x1c4402484a90876 0x24ac49b89350362 0x1a420d8c6fd124e)) (q (w 0x12c495411d823a 0x178c21741b18362 0x153c1bac6370c72 0x72c0dd45d387e6) (w 0x24ae28184a91012 0x108c47d82c9074d 0x8fc0c284e891f7 0x91c38a8471066a))) (q (q (w 0x14d43f58531085a 0x18dc31c862b0bc6 0x61638883f30a9e 0x1c24315c4210d5d) (w 0x1c644478185126b 0x147438d88fb1276 0x13f428283830a32 0x24ac22186fd0422)) (q (w 0x1c0c0d880150956 0x202437f41858da6 0x6c40c2849f0a06 0x9fc34841858e06) (w 0x6c61f983f50e36 0x127e1f683f311f2 0x9bc290889302d1 0x23a425084fd02ea)))) (q (q (q (w 0xa7a47cc8fd041e 0xd0449145af8b5e 0x23ee217843307e6 0x10a445788f90dfd) (w 0xc381870f0da6 0x24ec31586fd0856 0x22be0c28937124e 0xab4381893705fd)) (q (w 0x61400188af0c56 0x13440bc892c830b 0x1ffc0fd417982d2 0x203c22e462b91ee) (w 0x17ac31e85548fff 0xd043ff480f8bd2 0x17ac2e748af88e6 0x203e407842e8b9f))) (q (q (w 0x23c626a88f10859 0x1c1447cc3410861 0x108c16583329247 0x24ae49986fc8597) (w 0x18e42f189371245 0x13f4282854f0c6e 0x1c5425583f31256 0xacc25f871b0976)) (q (w 0x24ec3878703030a 0x18de23887fe830b 0x23c20c2c1851269 0x20bc21846398682) (w 0x18442f384308fff 0x24b626a89238c1e 0xaec26a88c70721 0x179c21948c78682))))) (q (q (q (q (w 0x183e26a860f0c22 0x171c32085e111f5 0x184638282bb0722 0x23ee1a089130721) (w 0x17c42a484410c6d 0x16b40b485df04c2 0x7ec334829f0a36 0x17c61d683b10756)) (q (w 0xa7c2f786310b4d 0x17be17389088b4f 0x24b2318c9330481 0x14140fd871908e6) (w 0x1c6c1f9881d0a9e 0x1c241598341097e 0x10741b283990e0a 0x12ac381870f0846))) (q (q (w 0xe6638a8711030a 0x23ec1d485f1111d 0x24dc38283410576 0x1b4438083030986) (w 0x13ac387870d0da6 0x6141ab84ab092a 0xe6438387150e22 0x16b42ef86248be3)) (q (w 0x1c12289c29f0a26 0x11cc46385ad926e 0xdfc0fd8719111e 0x1c1c2f882b306f6) (w 0x12ac381870f0732 0x1c54388818506ae 0x17c6239845c8733 0x24ea312c1990485)))) (q (q (q (w 0x9bc37f43998732 0x24a411484fb0942 0xdec36985450c56 0xe6425d82b306fe) (w 0x18ae0c2870f0e06 0x18de2f2883b0725 0x223c35784270c21 0xd9c38483570c56)) (q (w 0x12ec15983650e0e 0x61438787030732 0x9021ccc93b0e22 0x64c2a446118132) (w 0x5a2315c48508ce 0xdfc28d82b30986 0x110c3158545103b 0x244e1108168918f))) (q (q (w 0x18e2494c1bb0951 0x108c232870508e2 0x5dc23346398746 0x13ea499c485125b) (w 0x157a49ec51b040e 0xacc1bd837d120a 0x12a2482c4bf0a2e 0x1bf22f7c1cb0bde)) (q (w 0xe64221881d1266 0x1b4c3878703030a 0x12ac28285d29267 0x1c0c0c289050e36) (w 0xf522e9c6d30e1e 0x12a4173893f9232 0xdc415684d10396 0x174c27d809f0c72)))))) (q (q (q (q (q (w 0xe6422183570956 0x1c6c1f983d30e2a 0x1c3c3818185120a 0x17bc0b445d38da6) (w 0x18ac46384fb0442 0xfcc2e983a91266 0xe6422183570956 0x1c0c0c289050e36)) (q (w 0x20722e9c6d30e1e 0xb1c27d8465090a 0x17be2218005013e 0x12a417f800305ed) (w 0xdc415684d10396 0x1c2c20c84170bde 0xe6422183d30ba6 0x1c3c3818185120a))) (q (q (w 0x88c08e42f78da6 0x5a41fe84fb044a 0x11c424288f1103a 0x12ac47d82b508ca) (w 0x1c6c1cc844306ae 0x1c3c3818185120a 0x5a208ec3410da6 0x18ac463866904be)) (q (w 0xc7408e83a90762 0xacc38587050986 0xf7420a841f0e0e 0x1c241f3836906ce) (w 0x1c0c38786d305ee 0x1c541cc8443030a 0x119c01682c6823b 0x1fec23742f788ca)))) (q (q (q (w 0x11c426a436988ca 0x24dc38282f70682 0xe442e386410c12 0x1c0c1d18707111e) (w 0x1c540c283570956 0x110c08e8369056a 0x612268c70f0732 0x99c10a43a38746)) (q (w 0x5e427d84a90abe 0xab41bf837d05fe 0x57c0ae824306e2 0x67c00180050056) (w 0xbdc1638493032e 0x1b4c1e983a30832 0x4741b481850e06 0x1c2c38783990886))) (q (q (w 0x1054384411d89a2 0x476268870b023a 0x11ba0bcc2ff1251 0x5e400182c70306) (w 0x12040b482070416 0x13ec49b844305ee 0xacc1b3836506fe 0x1b4c08e84bd0976)) (q (w 0x110c0c287030e1e 0x14142a9411d8732 0x145c2ad417989fa 0x85617384a6830b) (w 0x15b423a85df1261 0xd7c00c80010aca 0xc9c1c8839505da 0x17ec2dc85c70fa6))))) (q (q (q (q (w 0x17a42f085eb0c82 0xd961a082bb085a 0x18c21b3c197091d 0x1bfa1ccc25d0176) (w 0x13f21d1c6af020a 0x90a268c51b040e 0x97405d854906ce 0xea41d886690dfa)) (q (w 0x1c2c21483f306ca 0x1c3c38686d10e02 0xf4c38387150e22 0x24dc49c85658e0a) (w 0xacc181849509d6 0x24d4493870f0e06 0xc02282ca8ba7 0x99c1b281bb0e0a))) (q (q (w 0xea425387090e16 0xc5420084091126 0x13f40fd83ed0622 0x1c6c28b81850aba) (w 0x1c0449387070ba6 0x13ac38686d30da2 0xc0c388811d092a 0x1c5438787030566)) (q (w 0x17ac30984da86cb 0x11cc21684098bd2 0x89c29645d38682 0x14c2296c4f90a06) (w 0x10ec27c85050fb6 0x1c541a0871108e6 0x1c4423985f48bdf 0x17bc318c7150682)))) (q (q (q (w 0x223c49b87050576 0x249c38387190e22 0x5a21b2c3651276 0x88c44984e30912) (w 0x13f42ae8311062a 0x10c22f7c517030a 0x90a31cc32510d2 0x2bc27c86fd0a76)) (q (w 0x11841ca843b02d6 0x19042fd85c708ba 0x11c42f485e10bd6 0x5a426886fc8fb7) (w 0x10b41a1864703e6 0x138c27384890fb6 0x1fee15d870f0da6 0xf340b482610485))) (q (q (w 0x118c47284d102d6 0x13942fd81c50dfa 0x17a43ed843b0bd6 0x10b425184a7015e) (w 0x1fec19a830f1092 0x17bc38d870b07e6 0x1c3c08e87030566 0x17be38382bb0da6)) (q (w 0xec433483990df9 0x1c1c21485ef0733 0x1c2c49b8705124e 0x24e41b283d30e22) (w 0xd7c1ac89008bdf 0xc8c1c88479003a 0x16e42e3845d08c6 0x17842f586410bf6)))))))) (q (q (q (q (q (q (q (w 0xaec21688490bd2 0x158413f86fe803b 0xfcc1fa871b0d22 0x249c383888f003a) (w 0x1c14251870b0876 0xd34187834f062a 0x17bc38c8491066a 0x47438686d10e02)) (q (w 0x1c3c38182b30e22 0x20ac219434d86ca 0xd361a6893486cb 0x1f4a2e3c5eb0bb5) (w 0xaec1a082e9121e 0x1abc21387050aca 0x1c3c38a81fb0752 0x1c1c28c871109d6))) (q (q (w 0x244a174c3f30856 0x13942a181f5038a 0xcd41aa842d0fb6 0x13f438786d30ff6) (w 0xe6438282bb0856 0xfcc38886af084e 0xcd417e842c8acb 0x10a41cc82bb0ff6)) (q (w 0x129c17389370e0a 0x47424a82e90aca 0xf4c1a68519055a 0x10ac38889270e0e) (w 0x1bfa174c93b07e6 0x88c47b816904fa 0x1c6c0c2855d0702 0x47438786d305d2)))) (q (q (q (w 0x24d41a6851909fa 0x1f4c3f687ea85d3 0xfcc2f2842e85fb 0x22bc2a687f08733) (w 0x18c22a6c2bb0ba6 0x1c4415d84f90876 0xfcc2ad871a8acb 0x1b44380801d07da)) (q (w 0x11c42fa401d8e1a 0x24d22e9c71109ca 0x15942488335003a 0x1c1449c870b111e) (w 0x1c1c38c87110e1e 0xba449b84f90876 0xb9c251401d823a 0xaec2a682fd0876))) (q (q (w 0x128c173892085fb 0x7d40f981688a9b 0xd542a6843b0ba6 0xbf438a8491066a) (w 0x1c3c36987050576 0x24e4385888f0e22 0x1414290851d0e36 0xab438c8707003a)) (q (w 0x24dc174811d069a 0xaec191401d924e 0x7d615d87d283e7 0x8440ae849311b9) (w 0xb0c40480150376 0x99c0e381ba85d3 0x223c23885308377 0xbf638c870305ee))))) (q (q (q (q (w 0x16e43208629083a 0x1c0c38282ff0fa6 0xda415a871505ce 0x1b4c1b482e90e1e) (w 0xba602687030e1e 0x179427383350865 0x18b40b4862f038a 0xbdc44782fd0902)) (q (w 0x1c0c38782ff083a 0xba4369804d044e 0x141438582ad0a32 0x1bf2174c50309f2) (w 0x18b448582c30fee 0x1b4c44783990c5e 0x108c38c85030e06 0x1c6c17482f90e12))) (q (q (w 0x2194026851d0a32 0x47422184a309f2 0xba649c870b003a 0x12140b481af0dfd) (w 0xbe6113870f0da6 0x5431582110305 0x119c17b802d073a 0x158429682f908ca)) (q (w 0x140c02681bb09f2 0xbd418886d310ca 0x1c3c38182e90566 0x7408e84430946) (w 0x47623e84e2803b 0x8fa0c1c2b5064d 0xbfa0ddc2410052 0xba625382750096)))) (q (q (q (w 0x203217ac29b088d 0x24c43f42f9832a 0xd360a9844485fb 0xdc210cc1510431) (w 0x116429443698532 0xe6622c852a86e3 0xb121cec1530891 0xa5416342c5852a)) (q (w 0x85e0a88216858f 0x6f21b9c29906e5 0x53c0e041bd829e 0x6fe0a781be8383) (w 0xdba17fc29705fd 0x5340c3436f8532 0xb2614a82c8830f 0x1332222c4591015))) (q (q (w 0xa5c180444788ae 0x112622a848c8603 0x124a246c455091d 0x1b4039448f88aa) (w 0x1ce22c88cc80db 0x23ba248c14f1165 0xa3c1794493852a 0x1336228851485e7)) (q (w 0x5b20a4c1490401 0xa441b1416d828e 0xd8e0a5843e8403 0x236a0a5c14b0881) (w 0x1ab42c7443f80d6 0x145614789008883 0x20acc15910a1 0x15bc00045198ada)))))) (q (q (q (q (q (w 0x14862b380008a3b 0x2294c5690001 0x16240aa40018ad6 0x14b62c581548a57) (w 0xa7a0aac58d02a9 0x16ac14f45318b52 0xb462d882d0853f 0xde2186c5b70619)) (q (w 0x16121bcc62f0b8a 0x16942bf454d8bd6 0x159e2d285868acb 0x14b2290c6330a41) (w 0x18cc298452d8c66 0x14a631385288a63 0xa7a000c6070001 0x177c28c429f8c0e))) (q (q (w 0x15a62cc857c8a33 0x14722b5c5990b05 0x53400a451d8b32 0x56e0ad8014829b) (w 0x520a9c1530029 0x53c00a4145828a 0x5460a88014829f 0x522b6c6df0029)) (q (w 0x1ab400a456f8dda 0x15fe37880148afb 0x522c1c6f70029 0x1a3c00a45858dea) (w 0x162637c80148b0f 0x522c5c6f30029 0x1c0b440158c8a 0x360068168800f)))) (q (q (q (w 0x5a2008c01102d1 0xa4c1b141698dc2 0x52e149814a86c7 0x52a1b1c44b06c5) (w 0x1d94377414b8896 0x163e14d834c8b1b 0x54a1cec4530739 0x1b740a241538536)) (q (w 0x15b6145856c828b 0x5a22b7c7630add 0x1adc2be41698eca 0x15fe3b3857e8afb) (w 0x16122c1c7730b05 0x1a642c345858ede 0x16263ba85888b0f 0x522c5c76b0b15))) (q (q (w 0xbac0f940158c9e 0x16662ea85ba83e7 0x1696006800702a1 0x11ee23c847b0eed) (w 0x6fa2a8c84b0aa1 0x71c14345a98092 0x9c40e381be8b57 0xdf447945b184ea)) (q (w 0x13ec1bf85028b6f 0x171643583da8b73 0x138c27481d1099d 0x157c0ea8446899f) (w 0x176e07982708ba7 0xf622a8c5510c15 0x3040a945df9062 0x15d414445e9818e))))) (q (q (q (q (w 0x17ae43388e28aeb 0xda22f7c09906d1 0x154426c45f5813e 0x44003884e8aa3) (w 0xd5c27e4607801a 0x189e3ec82888c17 0x304120462b8a6a 0x30c0a7462d8422)) (q (w 0x13b430d85bc8187 0x16c15f83268b7b 0xd861b08514857f 0xf5a2ccc59907a9) (w 0xbac484462f9062 0x171c2fd4631895a 0xbac15d845d07aa 0x19062bb82888c67))) (q (q (w 0x30442746458c7e 0x9fc2af468f818e 0x1b4e012814c8d5b 0x15ce28383f70ae5) (w 0xaf436ec2b70a29 0x125c45e85cc8dbf 0xbac15d843d0722 0x12d43bb46e186ba)) (q (w 0x12b426a46ed896e 0x148c2e9855a89ab 0x1bbe15d845c8ba7 0x175a378c22f0ac1) (w 0x24741ea46f38c36 0x1bde18884a28deb 0x1582303c70f0c0d 0xaca37cc3ed0362)))) (q (q (q (w 0x23b2206c40d081e 0x12b42a7440f8702 0x1d8e45a871a8a9f 0x1c4a3b2c4711185) (w 0xb74272477785d6 0x147c27d47d389ce 0xc2418383228fb3 0xf400c851c860f)) (q (w 0x8042e183270646 0x8061c88395011e 0x154a184c3410865 0xb9c192437586ea) (w 0x1f6e41e83928b87 0x1fae23782d708cd 0x85a31bc637085d 0x1fb613a82730446))) (q (q (w 0x1fc616d82e11029 0x213a3fbc2bb0721 0x6bc139406380c6 0xa9c23f84ce8ff7) (w 0x133e1a284da88ff 0x181a405c20f047d 0x14142a1480d84fa 0x90c1108218902b)) (q (w 0x31c0c0881d848a 0x20c624382b29057 0xee61de83b90565 0x214623282d505ed) (w 0x21fe1e483c30565 0x1f561c083150fa9 0x22be154848711a9 0x22ce29282570a85))))))) (q (q (q (q (q (q (w 0x230e260827d0ac1 0x231e29282790abd 0x9bc139809b042d 0x23562388464919b) (w 0x151246dc20d0489 0x80c13848dd84ae 0x1522472c27711c7 0xd82476c48504b6)) (q (w 0x834427435b86b6 0x10bc41783d886c3 0x23be0158492905f 0x2372478c35d0fed) (w 0x7542af48dd8a36 0x23ee414860291e7 0x1352480c20f04e1 0x169c0a544d58682))) (q (q (w 0x2416263855c8b4f 0x13ea406c2291019 0x12322fac4f90bea 0x874266490b833a) (w 0xaca266c4ed09e6 0x25c13845d38ba6 0x185e21d86169227 0x10ba48ec83d0721)) (q (w 0xaa420947e38fc6 0x232e18888ca924f 0x12e43f8840f0565 0xa9c15683ca8fe3) (w 0x24c605d82409253 0x902499c21304e9 0x24d610784fd088a 0x522469c31111a5)))) (q (q (q (w 0x69424e45958b2a 0x24ee2e7861e9273 0x250624282610a91 0x111a4a1c3170565) (w 0x10244024945855a 0xd741c949478696 0x252e1ae83909293 0x25361ea886b072d)) (q (w 0x15124a7c3b30e31 0x14942af49518a4a 0x1f563ea854092a7 0x2556175859903e5) (w 0x203a4abc5c10c05 0xe0c1cc480f87fa 0xdd24adc54312b3 0xec4383437587fa))) (q (q (w 0xa404c814c92bb 0x1ce413f869292bf 0x9ca4b0c3f307ea 0x13f439a49638366) (w 0x259e128873692cb 0x9d226cc34509b1 0x9441444969836a 0x25b6105800692d7)) (q (w 0x1cca4b7c1b904e9 0x25c61a0864903e2 0x9cc4b9c22304e9 0x4400686d692eb) (w 0xd0c32449778e5a 0x3ee07d827292f3 0x25da4bdc3f51235 0x10ec46a497d800e))))) (q (q (q (q (w 0xe0c1bd84f891ab 0x260603281e492ff 0x1c9c34980f707d5 0x9ca07bc3f307fa) (w 0x110c4bf43eb836a 0x26160f581e29307 0x157a4c3c37b06d1 0xd7443649898446)) (q (w 0x12440f3486d9296 0xdec2f7449183ca 0x226641e88988bdf 0x23c24c5c39308e2) (w 0x1b5a2e2c35d0b8a 0xbfa4c6c10101fa 0x263e25484a50626 0xc924c8c2e710bd))) (q (q (w 0xaa41e8499390d2 0x1cb44be43cf879e 0x9fc07a811887a3 0x14dc3f7846081eb) (w 0x25f612884730fdf 0x9ba4cac17303c1 0x25e24cbc2730136 0x25e637e882100ce)) (q (w 0x45c08c81d300a9 0xd2c43085b2822f 0x118c30c84ec83a7 0x85e113821690c3) (w 0x26660ae81eb1109 0xa1a30cc61909dd 0x26760e6899b8446 0x5424cfc23b04e9)))) (q (q (q (w 0x6cc3f649a1812e 0x26960be82429347 0x269e0a7814d03cd 0x104a4d4c2e108d9) (w 0x26ae2af855d0636 0x15024d6c8870f7d 0x17fc2fb49af8752 0x11ba2ffc463093a)) (q (w 0x207a4d8c025004e 0x33a4d9c0c70182 0x26824dac0030016 0x26de121823f018e) (w 0x22724dcc47d08cd 0x43a027c04f00a6 0x12a2029c0e90146 0x194244ec4a50626))) (q (q (w 0xd0430749bb8682 0x264e4c984328c1f 0xf624dec1990a85 0x160a3ffc3f50ffe) (w 0x26fe3de800d000e 0x1d2400680070db5 0x53c0a681e09383 0x270e0b4800d000e)) (q (w 0x1b4a4e2c3af1235 0x1b4e0f181e10086 0x246a0c1c8670305 0x444e049c786ba) (w 0x116415885f49393 0x40413949cb88a6 0x273e4cb86d2939b 0x9ca4e1c0111385)))))) (q (q (q (q (q (w 0x270c0d389d1939e 0x5624e9c6b70d86 0x264419249d5839a 0x166c25688670d8e) (w 0x141c1a282890aa2 0xf8c1be83729323 0x1c006857c86e7 0xf8e36180110d86)) (q (w 0x19161fb86450b65 0x1d435c80591321 0x15741c383709323 0x264436789d78ac2) (w 0x5ec10781e70d96 0x1adc123815904de 0x7ac32186c90d9a 0x7140e681d103d2))) (q (q (w 0x169a4c8c3e30d66 0x22842868347095a 0x14cc26d84d7059a 0x168c446846108be) (w 0x166c2ce859f0fae 0x1b0435a854b0512 0x5f4362847302d6 0x1b341f181a703c2)) (q (w 0xd1e13e8158859b 0x143617585df0b65 0xba417a82ad1269 0xfdc28686c7094a) (w 0x39c083809d0d7a 0x9ec0ea868b04ea 0x18435c857d13a6 0x1adc166864300d2)))) (q (q (q (w 0x7840be817b03c6 0x1a636783e3034e 0x1b2444281d513a5 0x8d40bd834700d2) (w 0x26440f0817d0472 0x69c36186b7048e 0x14ca034c6b307c6 0x21f445082cd914a)) (q (w 0x1b340ff820f0d96 0x95403486ae85d3 0x1a6358825904ba 0x11121a3c1eb0da5) (w 0x154a222c4fb0b72 0x14ce1fb85050bbe 0x167617583430ffd 0x7940d48071029d))) (q (q (w 0xf622cfc1eb03c2 0x21822d3c4ef0de6 0x14d22efc2bb06ba 0x71c13846f38fc6) (w 0xbac31c47e384ea 0x1fac16346398686 0x2296114826e90c3 0x24d60cc819303c1)) (q (w 0x23124c8c3f51245 0xd744e249d98b46 0x1fce3f985d8938b 0x276e02c86391041) (w 0x276a4eec27d1199 0xdf41b449df87ea 0x79c0d5849086fb 0xc9444f86de93c3))))) (q (q (q (q (w 0x179443385a3064e 0x192c1a184330bc2 0xebc4f0805900ce 0x1d043a2873f0e86) (w 0x109420d84270842 0x1d4c37f87510022 0x8443a487470db2 0x9540348247041a)) (q (w 0x224005825904ba 0x1f8c30346df848a 0x8d412c82550dfe 0x104c2ad49e38dbe) (w 0xabc1588457050e 0x44210813108b2 0x9c40ee81a7025e 0x1fda4f2c41b04ea))) (q (q (w 0x1d441b58741075e 0x178c41e884b116a 0xd5c1fe84310bc2 0xebc15d891c93cf) (w 0xdac40387410bc2 0x26621b5c35706da 0x1304252436d898e 0x1d3448ec1ab100f)) (q (w 0x18243eb845f087a 0xdb43a7847309b6 0x1d541b582f50ea2 0x1d4c3a4834313ce) (w 0x1a5432580a10e96 0x4c409b80db0e8a 0x109c39f812f0836 0xd0c1b240db80d2)))) (q (q (q (w 0xebc4f3c2bb06d7 0x109420d87410e8a 0x164033864b13d3 0x44213873f01b6) (w 0x27943a487530e96 0x5ac11a89e302fa 0x97412a80690dbe 0x10d43a740db84b2)) (q (w 0x1a540f583af07ea 0x78c3a087450e86 0x109420d84210262 0x6a417d812f0c96) (w 0x1c44f0443580d6 0x1d2a36fc6db02f6 0x1ac0d4843510f2 0x10d63a989c10dbe))) (q (q (w 0x1b7e0d388bf04e5 0x278e13a823503cd 0xaac22a84670589 0x5ec003802f08a6) (w 0x5a44f181b3134e 0x109421380dd0dbe 0x37612c8255025e 0xaec23888770afd)) (q (w 0x168c1938537056a 0x10cc2f085e510ce 0x207c3758343075e 0x162400a84250836) (w 0x1ac033806d0dc6 0x10d406e805900e2 0x97412a8069048e 0xd9206ec0db04b2))))))))) (q (q (q (q (q (q (q (q (w 0x10d6383888f0576 0x203438b88b51045 0x1a413a8273041e 0x213c0d6825d0e32) (w 0x96412a86070dfe 0x1414236849f0302 0x14dc29a82b508e2 0x219c42585a3064e)) (q (w 0x1c442f085e30bca 0x1bfc12384350866 0x1a4036870500b2 0x97438c8707075e) (w 0x18e17d8062886b 0x18c32383430869 0x106c210870b0e12 0x1a40368705084a))) (q (q (w 0x1c5a031c0dd01b6 0x83c406806d8ec6 0x1c5206dc27504e6 0x1c4c272871b03a6) (w 0x6bc0e281cb1026 0x14d4238850501b6 0x179442585a30a6e 0xfd41a184310bc6)) (q (w 0x1c243488647075e 0x4dc383870b0e0a 0x106c21384210262 0x1c64031812f084a) (w 0x96406e86ff0c0e 0x1a4123825504ba 0x36e31c864880c7 0x6d402c80670e62)))) (q (q (q (w 0x6640c981e103ca 0x109c391871d0dfa 0x37603484210e4e 0x178442f88670b85) (w 0x19244ed84310e62 0x164033897903aa 0xf440d386df04e6 0x109c39186fd01ba)) (q (w 0x226c03484210e4e 0x19c02a41d38e3a 0x4c408d831d025e 0x1a4c0d381b30ac2) (w 0xfcc1fa82730e72 0x1c9c0e983ed12c2 0x1c7403486fd0842 0x106c394405580c6))) (q (q (w 0x156034806300aa 0x226c36f81990019 0x209436b81b303c6 0x2d437e871d0e5a) (w 0x1a402a80bb0172 0x18e11088a480ab 0x16743ff82150e61 0x7a43998649068a)) (q (w 0x18c1e8834703a2 0x1c8437e80e70da6 0x374213872301fa 0x1c9c079869307ea) (w 0x1ca402a871d020a 0x246208dc0690836 0xbac12f83d9108a 0x6d40d3873107a2))))) (q (q (q (q (w 0x1c8c1fa80dd0236 0x109420d84270e52 0x41439386fd01ce 0x1a438e80f30d26) (w 0x64c0ef40dd80aa 0xd2c3c0411b8332 0xfd435441d38686 0x5ec0f342fb87e6)) (q (w 0x1d0a21ac0dd063b 0x1cfc32586950b3a 0x404081849f8e9a 0x3fc24f45c381ce) (w 0x216a24fc0e701fa 0x1b8c2c386db0b3a 0x170c24f80150b16 0x3f4375449f81ce))) (q (q (w 0x136a2e1c7450202 0x11cc1a583f51246 0x1d2c32586950e86 0x3bc07f87530e9e) (w 0x26443a146a981fa 0x3c408184db0d2a 0x192c36d84730696 0x1aa43a9874f0e96)) (q (w 0x5f420d85c304de 0x22fc0f581e9046a 0x15421a81e303ce 0x4ac03480dd04ba) (w 0x223a081c06900aa 0x13f21a5c91b084a 0x1c5c2f2820f13b2 0x1c1c447835d085e)))) (q (q (q (w 0x1c641238357084a 0xe8c38483f504ba 0x1a4406e841b0e16 0x15403486ff01e6) (w 0x1c2c1fa834b086b 0x1c2407986910836 0x39c08183a30dfe 0x1a406e825d00aa)) (q (w 0x3f43a480108207 0x1ef41fa89c48697 0x1efc35087a70f3a 0x5ec00388e90836) (w 0x9121d1c6070176 0xe8c0a884db829a 0x41407984250dca 0x5a41a589c10202))) (q (q (w 0x95402a80e70206 0x37405d825904ba 0x3cc1d1410380d2 0x1b940a789c1020a) (w 0x12407381690696 0xfd4447891a8697 0x39c20d84350e16 0x3cc34881050e12)) (q (w 0x964081834b034e 0x15406e825504ba 0x1c40f243a380d2 0xe8c37f817b086b) (w 0x97412c834b038a 0x1a402a80dd04aa 0x231427f43a38206 0x163c2f287510b46)))))) (q (q (q (q (q (w 0xfd40be842f138a 0x106c2e189e1075e 0x1d043a980e7048e 0x9641a586ff0356) (w 0x26c06e825504ba 0x1d0c0778695013a 0x1241d186db01fe 0x3fe02a80690206)) (q (w 0x26c07f81dd0489 0x12405d86ff0db6 0x40c034805501ba 0x69c42740ff8746) (w 0xd2c1d180ff01fa 0x96412e825500d2 0x154081804901ba 0x10ca034c069084a))) (q (q (w 0x13a207fc8051376 0x36c3944103869e 0x1a5206dc7310e46 0x139212ac74507ea) (w 0x17cc1b1434b8972 0xbac19143638ae2 0x19c03580148747 0x23ec24e457180e2)) (q (w 0x170e1fa82eb085e 0x17fa350c17b0489 0xd0c21946a9887a 0x1e0603888248ec7) (w 0x1e922ccc5990651 0x1e9617d869d07fa 0x1efe2eb861b09e1 0x2522411c5170ab9)))) (q (q (q (w 0x10f439745cb8b96 0x231615d872e914b 0x11e4193886705a1 0x15a018c33f0062) (w 0x21e04180870632 0xb4607288ab01bd 0x38218cc31b088d 0x8b41e8433f9252)) (q (w 0x79c010817101be 0x4bc06e88bf04d2 0x11e637e80710172 0x76406f822504dd) (w 0x25c43ff48ab8042 0xb422cec2eb0b3a 0x6d40f380211156 0x374002859d0e62))) (q (q (w 0x109c391812f01ce 0x1ca434984210e4e 0x1bf403880b90836 0x17144b242d188f2) (w 0xbac1d489870462 0xf4407280df0e5e 0x840b8817f0e62 0x7940da81a704d6)) (q (w 0x1c9423c82d1139e 0x109407387230e4e 0x37409784270842 0x1bf4038866b0172) (w 0xb463588009000a 0x108439489df0e4d 0x1bf403386490836 0x78c0d986d688f3))))) (q (q (q (q (w 0x263437e812f016a 0x3844ca88ac8b3b 0x263c04982f501be 0x10840da82751266) (w 0x1dc23c80b50e62 0x16740358067104a 0x11e637e898d00aa 0x25dc0cdc19b01bd)) (q (w 0x73413a82230126 0x76c4128997016a 0x1564c680550dfa 0x9d40c882230b49) (w 0x1b5c0d981e704e6 0x15409780b50dbe 0x1a4c4c6866b08f2 0xb4437e87210e5a))) (q (q (w 0x272c2d240558d62 0x78c0f382230322 0x268c13982750dbe 0x4040d98421084a) (w 0x4ba0edc6fd001e 0x1cba168c0fd016a 0x11b4324872513ce 0x1ca441081950342)) (q (w 0xb8c1d484930066 0x106c05480df01c2 0x19ac06e8425016a 0x19c038805500b2) (w 0x1bf43c086fd00ee 0x2e436b40dd8d62 0x3cc168812f03b6 0x15433580dd0d62)))) (q (q (q (w 0x376486863680ab 0x82c08c873507da 0x3cc13b8271044a 0x24520edc0550762) (w 0x19240e9846d118a 0xf440f681ef033a 0x1c9439183b103b6 0x1b7c015802903ca)) (q (w 0x1ca421380af019e 0x10943c0841b025e 0x3cc02a80d10dfa 0xb460da898e83b7) (w 0x1c9439381f30e45 0x11b42f088670e5e 0x7f40e9819d0862 0x1ca403d84270842))) (q (q (w 0x140c39a44798836 0x170c1ab890d0876 0x1c9c39183b10c6e 0x1ca421384210e4a) (w 0xec406e459d8836 0x106c39487250e6a 0x7bc10585a481bb 0xfd423c80dd0b3a)) (q (w 0x1ca4210872d0e4e 0x1cc40d281e50836 0x11e63c081e7036a 0x7b406e896d0b39) (w 0x1cb4393864907ea 0x6d4398869308f2 0xa40f281e7034a 0x1b7c39480090056))))))) (q (q (q (q (q (q (w 0x106c21080af019e 0x1bf42128781025e 0x11e60ed805501a2 0x110c0b584630e5d) (w 0x6d425481e70876 0xbac28a8731056e 0x20b43eb83d905ce 0xd7c1ac85e10e6a)) (q (w 0xfd448d842f121a 0x109c39487230762 0x5c39586d50836 0x1544c687250e4e) (w 0x1bf4212810501ce 0x76c37e87810d26 0x6d425441db88f2 0x1716282860a88f3))) (q (q (w 0x182e155845505ed 0x1cc42ce83f50e4d 0x1a4c210841b0e52 0x694057842500aa) (w 0x4bc04b8275036a 0x167637e81db01fa 0x374218881b02f1 0x106c394842703a6)) (q (w 0x3de1f680f682f3 0x140c0f281730699 0x6d40bc80dd03de 0x140c06e417984ea) (w 0x7b40f28173069a 0x1ce407b81790c92 0x9fc13b872907a2 0x9d40da83010b3a)))) (q (q (q (w 0x26404b86df04e2 0x106c2108427015e 0x4c02a86fd025e 0x76c21280fd0016) (w 0x1c9c4b080da80ab 0x36e20d84210e52 0x36a06ec9db0e4d 0x3f41388275036a)) (q (w 0x19c03b805903b6 0x217a06dc6fd00aa 0xc9417385550956 0x17842f188671096) (w 0xfcc06e84310e62 0xd0c39380590e72 0x37603386491042 0x10c423681830bc1))) (q (q (w 0x5cc4ca83f5033a 0x9f413f80110d26 0x263c139845305ea 0x3de393800b036a) (w 0xfb41fa80f50d25 0x37407b873113b6 0x108439487270686 0x82404982130836)) (q (w 0x3f4410864901b6 0x1dc033805903b6 0x224202ac6fd00aa 0x6d449a40db8f4a) (w 0x157418c855e81bb 0x3de20b86be81eb 0x5e64d8817f03c9 0xf8c0c1c1711301))))) (q (q (q (q (w 0x1adc0d381b3029e 0x194030814c83b7 0x1adc0ed81e303c2 0x15602a86b083b7) (w 0x84e011802903c9 0x150c0d1831700e5 0x12240b7854909ca 0x72c1f1407384b6)) (q (w 0x1adc270807303c2 0x68e10989a080e7 0xf8a180c243047e 0x104a18cc1ef03d6) (w 0x103418a88330802 0x58c4e9434d870e 0x13860ea81d102ba 0x41c27e85330d79))) (q (q (w 0x1b4c04e868b0d9e 0x73413d827d01ce 0x1adc107826f04ea 0x151417083668a67) (w 0x117c362459d8a86 0x1e9615683548f03 0x89c48b81d9047d 0x1ac435786b30632)) (q (w 0x20860be85969037 0x20960e581d103c1 0x7060f280450381 0x6640c9815d126a) (w 0xe4442083229123 0x3ee13f80fa9083 0xaa4150834f08fd 0x12e437888ba88ff)))) (q (q (q (w 0x15741a685608de3 0x22ae23e84e4869b 0x22b629282790ab9 0xe042a282570d61) (w 0x43421583d30826 0x22ec41986be9177 0x100420686bd0d16 0x1b0c35b84e9090e)) (q (w 0x22b4463831b0a4a 0x1adc26e87d49177 0x22cc35844dd8d86 0x22b426e88bb09be) (w 0x13a226ec525118e 0x7bc0b784e500e6 0xf8c24486b10d5e 0x12e42ae407389ba))) (q (q (w 0x1f5603986b289bb 0x27141ab85010d95 0xf8435e45019236 0x17f424c843b0a02) (w 0xfb41d9842f0bc2 0x912280c0e70d8e 0x40c08581d9012a 0x1afc47a84070816)) (q (w 0x9c40d281b30a02 0x1abc358820304de 0x157c2ae84ab0972 0x1adc35d86b304f2) (w 0x198c3ea86cd0d86 0x101e17583d88207 0xf8441686b90d7a 0xfb421785e10846)))))) (q (q (q (q (q (w 0x105c35f83b501ce 0x198c3ea86cd04e2 0x157425c86c70abe 0x1f72081c2790206) (w 0x119a280c2e105aa 0x164c29546b7890a 0x164e1f685608a57 0xea41d785490d99)) (q (w 0x103414185628fab 0x1f761ae894c8ac7 0x382447c88f0e15 0xecc33648ad80d2) (w 0xecc33548bb8ea6 0xecc2c448c58e6e 0xebc4d648f58cce 0xecc33c48fb8f4e))) (q (q (w 0xec43d84919875e 0x19d248cc9190d0e 0x7ca491c787076a 0x16f621e835d0b7a) (w 0x1e5648c89230f29 0x1a0248cc227047d 0x140a340c7ab0762 0x1140f049238b1e)) (q (w 0x8fc04b82189253 0x2fc35d494d8486 0x24a649481e492cb 0xd744a4893b09e5) (w 0x6740cb81e492db 0x2226060888892e3 0x9c2440c06b1101 0x258a4bbc0fd0412)))) (q (q (q (w 0x76413949798202 0x26b615d89149323 0x26ee1d485490f29 0x182e0b9860b1385) (w 0x114c2c781731385 0x38417e8240938b 0xea41d8867100d2 0xfd447e877310da)) (q (w 0x1b8c15d8299054a 0x1bac0a9881f0b0e 0x1094213857f029a 0x40442d80fd0836) (w 0x4bc0be80e701e6 0x80c0b449cb80aa 0x4c36b816f0482 0xaec17586a88027))) (q (q (w 0x1aa639287230e6a 0x1cbc0d281b50e62 0xf440c8817303c6 0x10940b588090412) (w 0x1084393814d084e 0x1784422842e939f 0xf541bd882d0a8a 0x13ec050835706de)) (q (w 0x1cca050c22f045a 0x255419a834109d2 0x1cbc354850306ae 0x2841e8860b032e) (w 0x2584392872305d6 0x1ca4213842502d6 0x9c421087270836 0x6d439881d9034a))))) (q (q (q (q (w 0x1c8a050c88904ea 0x13f406d83570c02 0x271413c822f04ee 0x1cc4050843b073a) (w 0x9d40d281b503b2 0x222439389cf04e2 0x108420d8013029a 0x272c09086df084e)) (q (w 0x10f443884628027 0x26fc3db82bb11e2 0x5f410784a50f6a 0x115c3ce877f11f6) (w 0x169437283d108a6 0x220413a82230322 0x3c00581b312f2 0x109c09086df0026))) (q (q (w 0x5ac20d8421084a 0x1fcc1ed40139396 0x1daa050c2eb087a 0xd7415d80a105a2) (w 0x23f40be87730afe 0xa642138757131a 0x10940a68153103e 0x414080885b01fa)) (q (w 0x1502116c16b01ce 0x11641588455079a 0x7644e1836f8556 0x226c1e8826513c6) (w 0x4c36f80690326 0x4e116841b084a 0x9c413981b31341 0xa9c15683cc8c17)))) (q (q (q (w 0xe7614d839c8d53 0x17ba372c29912bd 0x2741b9439b8736 0xd9e22a836686e7) (w 0x232a2f7c0c91365 0xa6446947b5852e 0x169600885a48f6f 0x1a821b6c16506d9)) (q (w 0xaac45746a18196 0x20ae002882a8fe7 0x158a2cec8870b39 0x113c376456382ca) (w 0x1136226847a889f 0xbfa018c2b90061 0x13625184a5009a 0x266215cc1690b49))) (q (q (w 0x2c4d1416582ca 0xc61db803088f7 0x27221dbc1cb088d 0xd744bd45a58e92) (w 0x7544e186068ddb 0x22be27484e708aa 0x197a465c3430e09 0x11823c1c7830686)) (q (w 0x30447f48d38576 0x23fe18782fe91f7 0x257e15784570099 0x115c272498d88a6) (w 0x5bc442499988aa 0x5f42ce488582fa 0x30410882449347 0x3fc0e986589367)))))))) (q (q (q (q (q (q (q (w 0x12436940ff8866 0x119c3f5848e938b 0x226644c83948fd7 0x26b24e4c2bb08e6) (w 0x23ec00849cb8682 0x273e20f86bc91f7 0x5324ecc59102d9 0x20ba4edc9b702f6)) (q (w 0x31c4d3482f87ea 0xd143be49df8182 0x1bc2be46558caa 0x89c120406f80ea) (w 0x21dc36240758a86 0x269a3bec2b50576 0x31c11e49e38022 0x2184237423d82f6))) (q (q (w 0x2796175849c90c3 0x7824f3c50509fd 0x2fc12049eb8356 0xebc4b2866293db) (w 0x1b2c4508375076a 0x1b3c366868b0d7e 0x27be25084e492cb 0x13b2222c20f0889)) (q (w 0xff437949f186ba 0xd8412046f3876a 0x34008815286c3 0xae24f9c453000e) (w 0x440a649f58406 0x209e41384f093ef 0x11cc277889709ad 0x141c39b44d7887a)))) (q (q (q (w 0x12c08548978e6a 0x1c924fcc99704e6 0x21f437748c5918a 0x2742377c6bb0d8a) (w 0x29402749fb836a 0x13e088810f0146 0x4460ed81e907c5 0x904121820302de)) (q (w 0x27fe0bd86ae93fb 0x13f43654a018afa 0x1bba501c35706ba 0x11c23883bf10be) (w 0x13942a2817d0d72 0x22840f0888303c6 0x83c10186cb0632 0x1acc35781b300d2))) (q (q (w 0xefe2a586b10a0a 0x9d450181090d79 0x90435d80af0c6e 0x14143eb83bf13da) (w 0x203c1ba85e10956 0x6cc03486b1085e 0x220a1dfc6b30d5e 0x118415d86b91036)) (q (w 0x14142a986350fae 0x1b1436684710a8a 0x5ac0be83af0faa 0x1acc4f6823f0d76) (w 0x1ac41d486af00d2 0xcc15482fc8c6f 0x5bc09f80e501c2 0xc640f081db0476))))) (q (q (q (q (w 0xefc1d486370406 0x1ac4001800b0366 0x1afc08680690d66 0x200c2be43bf8d5e) (w 0x22c44644637816e 0x7c40f147d58b66 0x9dc101826c9007 0x280e107826e9163)) (q (w 0x902502c02b0485 0x281e107880b0052 0xa40ba89f50481 0x8c023857c82eb) (w 0x14cc17a89a510f2 0x138442f84a505ce 0x8fa270c6b3036a 0x1b0c1f189f504ae))) (q (q (w 0x11bc42f839c9413 0xc9c19282b505ce 0x7840f381d100b2 0x12140884a0b834e) (w 0x8fc2a18203041a 0x69c0f0411182fa 0x44412d8a0903d2 0x4460be83450c86)) (q (w 0x13a42a182570631 0x1abc08886c908fa 0x562088c6b3066a 0x69c43c846d004e) (w 0x282a0acc17d10f6 0x190c08884cf0ffa 0x7840e68a0303d2 0x44635981a702fa)))) (q (q (q (w 0x83446d809504d9 0x44435c826d80de 0x734364815908e2 0x5f443c81e10632) (w 0x96c12b83e3034e 0x73413647fd8d66 0x9b60d381e103ce 0x15d61a285751191)) (q (w 0xe9c35e85bd0d75 0xdcc282853d07c2 0x15d436785610aba 0x90c123806904ca) (w 0x1e43638023004e 0x280c3658043094a 0xdce35c8643068a 0x5740b181e704e6))) (q (q (w 0x1aba29ec1a704da 0x9b435c45758632 0x14f2088c6b30222 0x7440f48a0305ea) (w 0x1b1435981a7039a 0x10c2be41118222 0x69c08881e08b7b 0x1b2435984710d5e)) (q (w 0x23260bd853c8223 0x67c0ab820d047d 0x282e233887b1362 0x21dc1d982b5107d) (w 0xf8c12d819f0d9a 0x140c44d85050b1e 0x26404a86bb09fa 0x2bc109857d018a)))))) (q (q (q (q (q (w 0x6d4358820f11d2 0x1acc35781b3034e 0x20fe0348663048e 0x2bc35d83b31131) (w 0x282446d80c50d9a 0x282c238857d056a 0x1acc23389b108de 0x22660348663048e)) (q (w 0x84c2be80951135 0x1b0c1f189f5048a 0x1acc35881a70366 0x139436442138d5e) (w 0x126429b84ab08e6 0x173441e88bd0c52 0x107c35c4a0b8d9a 0xe544a4877d0d7a))) (q (q (w 0x2bc35d83b31416 0x1b1c0d288db018a 0x1b2c0348663048e 0xe7444c86c510fa) (w 0x1ac40d381b303ca 0x20fc35786b3036a 0x2836109819f0d9a 0xdac35e84150d7d)) (q (w 0x1abc358877d11e2 0xd6c4c94a0f8d72 0x107435f86bd0686 0xd6e36086ab082e) (w 0x12ac282855d1141 0x22f431484990a6a 0xd6c279861d106e 0x19435c86430062)))) (q (q (q (w 0x7fc133805900de 0x5c0bd86a103ca 0x1b1c0d981a50afa 0x91c35786b3036a) (w 0x1ac436680690cc6 0xbac20e86bc8063 0x11cc08186c880cb 0x1acc29a85371142)) (q (w 0x8ac3668069048e 0x105e21186b886b7 0x18a42fe849d00ca 0x28340b783e306b6) (w 0x69c0d28031041a 0x1abc35981b50d8e 0x205c36240658d62 0x13ac1ce86b100ca))) (q (q (w 0x19635786b3036a 0x5ac0be87d70f01 0x67c29b82130c52 0x91c35786b108e2) (w 0x8ac27d441d8d9a 0x5bc0be83e30b1e 0x6d4358820f107e 0x1e0635986af034e)) (q (w 0xf8c12b841d00c9 0x1b1443e81a702de 0x1acc0da86b102fa 0x3da032c4eb0d5e) (w 0x1b3403280f7876a 0x69c0b783e304ae 0x1a433186af0d66 0x3dc01840658d62))))) (q (q (q (q (w 0x1a433186cd141a 0x79444c86c510fa 0x69c0d98065073a 0x1abc35981b50d62) (w 0x96c504403189d6 0x1ac4032803101ef 0xc635986af034e 0x190a032c0f70d65)) (q (w 0x1bc0ed8a0b141e 0x28341d9815f033e 0x21f403286cd0426 0x79402c88990d8a) (w 0x6cc0d381a50d62 0x1a433182470d8e 0x1acc0da84eb073a 0x3de01886bb0d5e))) (q (q (w 0x11cc25588850d91 0x1f5c2fe845f0932 0xecc20e835b0c52 0x1b1412b887d0d9a) (w 0x5bc0be823507c6 0x1ac436180f702d6 0x6d436381a7034a 0x1a433186af0d66)) (q (w 0xc601886bb09d6 0x143207bc42f0d7d 0x41c35e41db87ee 0x39c02181db0afa) (w 0x9ec34582750d66 0x41c13a41db8d66 0x1ae403786450d7a 0x1a2c35781a703b6)))) (q (q (q (w 0xbd20edc6b304f6 0x224c25282e70a66 0x7340f0817d03aa 0x10a2109c6b3034e) (w 0x41c04e8353074e 0xcb42be80790592 0x14fc35982750086 0x1b2427287d3115e)) (q (w 0x8e410986c703b6 0x784012817d046a 0x69c0e681d5117e 0x1acc11483e304ca) (w 0x76e3578069048e 0x1acc0ac853b0ff9 0x8d429e86c882b3 0x9bc2ba81d103d2))) (q (q (w 0x56436282f513a6 0x58c0d382651406 0x76c35780690d66 0x1aec1d9862a8427) (w 0x91404a857d0d42 0x1b2c01888a103b2 0x198c123858f088a 0x6cc366854b00d2)) (q (w 0xb2635786b3036a 0x13f431483570fb5 0xecc238839d0a6e 0xac35d887708de) (w 0x2bc04a857d0d42 0x6d4164817d048a 0x1acc13782710366 0x1abc0348663048e))))))) (q (q (q (q (w 0xf8c12b822b0d9a 0x1b0c0ed821313ea 0xc436541db8d66 0x9140ec80318f02) (w 0x84e35986af04de 0x7440f483730d91 0x80c4e981e70aea 0x27d40d3827304da)) (q (w 0x9b635986af0d86 0x8a4164c27d07c5 0x1b1417a826c865b 0x8d44fa826502b2) (w 0x1a4361820f0406 0x76c367832d0d5e 0x137c2ae41598d66 0xd6a081c6b30206))) (q (q (w 0x11bc36284490c4e 0xecc12386cb073a 0x1a433183e30d9a 0xd5c4c5887684db) (w 0x9b43ec84fd0b1e 0x1aec0f283b30206 0x1a84011802b0d9a 0xf8c2be80650456)) (q (w 0x6d404a80af0472 0x9c410981a70366 0x1b3c196815904de 0x91c35986af03b6) (w 0x782032c0690cc6 0x1abc0cc81930062 0x25141b8403180ca 0x1ac2032c0f513ae)))) (q (q (q (w 0xf944fc40318062 0x24007857c8207 0x148c1c0854482b3 0x1ac443c86ae83b7) (w 0xb2c19086b88427 0x171c22e843107b2 0x187430f85f91052 0x84c362887d09de)) (q (w 0x280c365854908e2 0x1acc01881ff0d62 0xbac20b86ba8427 0xea44bd882f06ba) (w 0x141425386c70426 0xc5400180430aba 0x40c35e810b0636 0x103420082b30d16))) (q (w 0x39c13786cb0d86 0x280c1f6899702b2 0x1ac40ed86b304e6 0x21f445342138062) (w 0x40c21784a70bc2 0x280c3658273021a 0x1acc13781ff0d62 0x10387da)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(9,56523739179598271273353350),(10,657604719695413264),(14,1094503916161794222),(24,1515678),(38,8707921672962785788108),(39,386577386038278509654456906192164514570246),(41,10478165015062468829203),(42,12550848672),(49,102816753819818),(50,626472622208523650349258932396),(52,1515673),(54,14020660536177941487708),(55,932341340737519759),(57,9335174030107950284958),(58,9187523484988258820246),(67,435806883542358030672054009992),(80,2332742054721546701969483549163546),(91,842274297670213779),(97,64986920911189875035816070),(109,1135030266030686301),(110,1058448729185837225),(122,9335151511563211866284),(123,1585390224740679768),(125,1139531114798727325),(127,12987588805061455388760),(129,39216708753694265218156207203152494621),(136,616567892894602463990108176542),(139,544755278406032920444406988938),(141,833262149740863630),(142,1121528814205984976),(162,80273610948643),(164,168228769128466),(165,194621209395299),(166,873790146729820294),(167,873792345753075846),(168,873796743799586950),(169,124804368777350),(170,14905419600110310195234),(171,873791246241448070),(172,13087522962),(173,873797843311214726),(178,9150670557827942441133),(180,107214464712872),(182,161630893957126),(186,68915671629080378624761991),(188,1040455770549117063),(193,792729753027223687),(194,1139547611231781084),(195,1035927981128999046),(205,55617118610871343442477204),(209,7158142941701373878410),(216,6973711528656550731867),(221,101167352135815),(222,1053944579064430763),(223,1053937981860438154),(224,70729023428980979902275750),(233,1080977166776803345),(237,1139547609755197624),(249,100949254004974105169363023),(250,100949475365906288218857546),(252,131953275027600),(253,75264635363109006095352008),(256,3813882065134267505692918882532686877061300258),(265,626472923665035133635681042529),(266,129758144053323),(267,1103514961828012178),(268,1089973376486105234),(278,6899870505322054639750),(286,6789226075725204021383),(297,297135834677144667480610062360),(298,1008908581582119003),(335,14794739153262386675778),(348,1026919683100868776),(351,12322888955985366491143),(354,1035945575865450695),(355,963883583378350214),(356,9334903784443024310430),(358,36574286205938771480215602),(360,71032730812578761746538634),(372,41875712484219018030674576063251406904),(376,2028463814962558657141726528421898),(377,12175328519691929477130),(378,16242229475),(379,70126220951341723301773506),(380,109962371203209),(381,1134992874514653275),(382,116560246309013),(383,981897982156300426),(384,58639691477384140665700490),(387,1504253408134668358),(388,1585329197751664719),(390,126941195970631135958482956),(396,1085466478122492062),(398,824254950485901447),(415,5030592243528309458705257524805780),(419,72844938756707061037490322),(420,13577312604388663763017),(421,1139543212648366256),(422,76473265980763713637466300),(423,8892357587952331268290),(424,32342381650910976496189482),(432,56524071293057438420385926),(433,282281160255261575416230772770),(434,3579064711052628901902),(435,1080992019110232231),(436,981902380739747986),(437,3579064710502268674062),(438,9335169526511208620205),(439,1121522216330772632),(440,1117027414004367540),(442,563013731606003741),(444,127243722573444371188432916),(446,995415378779332754),(460,1135041812513849524),(461,119861331779735),(462,16242262243),(465,12322906976431257542726),(475,1080994218401956011),(476,9187505488733838868674),(479,596754804611311966194814910493),(487,1117015867454570648),(488,100067639132328),(497,98967590600862),(501,1058449279075868826),(513,139100838338653),(515,12765628834750780792858),(516,194071386456144),(519,139104060383445),(538,792729752826011783),(543,1058442130840871051),(544,7637740267720613707910),(547,1080994218401956012),(550,2454431560583041301546289728946210),(551,2535581007851665260734022372622370),(572,1058470170803527855),(573,8929066404873044705419),(575,76171219020334487710736585),(582,1080992019110232232),(583,1117024664621220008),(584,8633913992245169733770),(585,977398780709625990),(591,579418203932035384258610643041),(614,921139219441970303187357958226),(615,1657386792259280913),(616,1121529911972389045),(618,111225787599529900205940815),(619,299616552599090953863553671218),(620,1657386792527716369),(621,58639654561363699512197254),(622,1139544862318485692),(624,71031181128433539816341650),(640,1094503917571219657),(649,2515308503280075497729613917339700),(650,2028466290842674116885172300431366),(652,14942159955973048975366),(654,15089733908562725388294),(656,14499438098204019736582),(660,14647012050793696149510),(661,11326751249810657181730),(662,14499591230488700059682),(664,14499591248083033849922),(678,3514653),(679,14020088509751939129436),(680,563013732679909456),(689,76473561164692741804105885),(690,3547417),(691,3547421),(692,3350799),(693,3350811),(694,80273610948675),(695,80273610948709),(696,788217355763310608),(697,37783396492986990253768733),(698,132503232192670),(699,3547457),(700,190773656911964),(702,86871217619078),(703,1035908187906162790),(705,1089951383434608754),(706,1080944184179867760),(707,702641815480746012),(708,1116972981198831736),(709,1053922586415644778),(710,125903880405126),(711,15705358563),(713,139104060145757),(714,219905815633938),(715,846779546028261515),(716,27808651527896491276943374),(718,9187577558973266985127),(719,72844938756707060769087634),(721,3449209),(722,102266662387880),(723,287236849347498364010905354266),(724,1053937981860438171),(725,1135011022027186332),(726,1425486),(727,15052993570294320398402),(728,8633918497494601515146),(729,1711436585461702748),(731,133605831188693),(732,133605831123122),(734,711653963074756742),(735,3481935),(736,3514703),(737,264948790668730163492750180381),(738,133602609111123),(739,3514715),(741,34760196396652087829258262),(743,3514711),(745,5132066196407620016681475903127746),(746,3416411),(749,846779546229530781),(751,287236849531992826346637746214),(756,1022417731398590602),(757,184175781838928),(759,824246153117778006),(760,13208413754460270772294),(762,9003105606939157643476),(764,3481959),(766,3383659),(767,32342566145363964701524006),(768,32342381650910976496230442),(771,98967724851368),(773,58639839069350577686372486),(774,3088753),(775,4169450606599229603919),(776,950360688727310483),(779,1860111448459337810),(780,1616856045618741298),(781,3449203),(786,824256049930616982),(790,1094475876803010707),(791,1715922041670615066),(792,37783101309053563839332431),(793,2170475350252355925755882562535503),(795,56524071293057988713193610),(796,32342344757422828875292686),(800,3547192),(810,8265069165717538734161),(819,684627416971264024),(832,8634085116382599127127),(839,824254399991963786),(852,1008925627905581208),(854,1139544860908806301),(859,1121523315976249510),(873,7158129430352400441490),(875,100065357152390),(877,102264380407942),(878,16617195862012337906097615151594356742),(879,842269349196808334),(880,284758853980834210783664201807),(881,927821796849270862),(882,116009685147786),(884,981864992377716826),(885,1008886590141939808),(886,34760196392146838866862106),(887,886438216774531133961556262991),(888,1139543212648267957),(889,37783396497493886268317721),(890,35063091961364546388115530),(891,1062978719844114637),(892,76473265796096880548749403),(893,1134987379708313724),(944,837756952402681990),(945,1585320401054588945),(946,132505110683753),(955,1053937976423866443),(958,70124449834196271876399175),(961,9298086833846011830353),(965,16980418748),(970,1117015867252736089),(978,8265100726655300206736),(986,1026942225639629000),(987,1026942225236975816),(991,1562812850090164274),(995,9298280537558256320614),(1001,132506990485680),(1002,563012083009683536),(1003,3383655),(1004,1139544311555596466),(1006,34760011924705551143452694),(1007,129207650050144),(1008,3579082729849721765910),(1009,102816283992218),(1010,36574175471427284195803161),(1011,4464634536726706651192),(1012,1657391190909968464),(1013,9150666051479267508390),(1014,8929066404872709161106),(1015,36573843430029008950460454),(1016,76473450479740094625972418),(1017,9298280542513911234761),(1018,100617260703894),(1019,12618036865563303231567),(1020,15839617219),(1021,1058449279075852442),(1023,3579078221851175133210),(1024,1058448728514674830),(1025,1085463728873414798),(1026,1585329197751664657),(1027,1139539913509019818),(1028,8965991420966902775942),(1029,1094477526137757862),(1030,9334903784443359903912),(1031,563009333559492637),(1032,1085496714558021771),(1033,139104596893867),(1034,136904768422005),(1035,1044962122311065775),(1036,1139547611231568050),(1037,1103514412206399646),(1038,8929061901822569136274),(1039,963850593868234838),(1040,8523242541600378052747),(1041,1139547611231781052),(1042,130303873360038),(1043,1715935237420761138),(1044,3514721),(1045,8929264565456209174663),(1046,3383643),(1047,3579078226249221644314),(1048,75264524651118265860980930),(1049,9335079445721964413122),(1050,1040432131049119914),(1051,3383667),(1052,16980418780),(1053,3449175),(1054,3383639),(1056,26599578134329822517215302),(1057,1040432131183337622),(1058,1117015867252981849),(1059,2892119),(1060,29319845722928921377816598),(1061,3416445),(1062,1121530462063755417),(1063,95667310641286),(1064,70126220951343373106135234),(1065,1139547611231617208),(1066,133606032556210),(1067,16309330098),(1068,87420772114510),(1069,842260551895662682),(1070,1058448728581857446),(1071,1062978718233223343),(1072,8523413693231168536710),(1073,1139547611231699122),(1074,1094504467595583658),(1075,3383631),(1076,2892111),(1077,2842967),(1078,34760011924706101771681818),(1079,1139547611231748312),(1080,2941271),(1081,31435871735624143372337174),(1082,1035945575462789254),(1083,1044962120432017583),(1084,1040432130981970062),(1085,15503745190),(1086,1089999763288154211),(1087,9187505488733100589209),(1088,842269899086880907),(1089,932347939015483531),(1090,614091105974070521880817033383),(1091,16711983288),(1092,842274297670262931),(1093,132505715417264),(1094,3481969),(1095,1117015867252916313),(1096,1053944579802652841),(1097,129206173802669),(1098,132506721845357),(1099,1117025760709681269),(1101,102816753819802),(1102,129207784546474),(1103,13872496542212319518776),(1104,1135043456143368307),(1105,3416435),(1106,1035927977571737699),(1108,34760417784597621097512998),(1109,1121528814205984944),(1110,972865490711134356),(1112,6899906541816393212058),(1113,1139547610493149365),(1114,1711436585998639196),(1115,129207784038539),(1116,1139543212648317098),(1117,1116994972370542679),(1118,3481963),(1119,103915594293390),(1120,96218677321870),(1121,1139539913106481325),(1122,1117010367547113561),(1123,1139547609687875765),(1124,2631795579926961223752542788768787086747508839),(1125,927837187260162065),(1126,8929070911221921120426),(1127,9187505493132019597506),(1128,1116994424494465176),(1129,13208337187767973437478),(1130,127006881423459),(1131,13872496542762007986201),(1132,1121515066820534441),(1133,842273746773524627),(1134,1121529912375042229),(1135,69519986937908557633470598),(1136,8486326530506415587462),(1137,846779546565255322),(1138,842273747780214938),(1139,9298280542513307254996),(1140,1094477526070509718),(1141,1094477526070542490),(1142,1121523315305275561),(1143,977398780709626007),(1144,103367400792108542938767439),(1145,1139544862049927341),(1146,74959009283906837427200087),(1147,136905573990569),(1148,1585329197751697487),(1149,68915560944106289157628051),(1150,1094498968359362743),(1151,981899631557959818),(1152,1094478076094898330),(1153,127007620407462),(1154,1139544862318100653),(1155,986391685037965471),(1156,4612172457770786373706),(1157,1080992019110232241),(1158,100066229379155),(1159,1508759207657799760),(1160,1121528813870252208),(1161,846779544618852499),(1162,3579064714900986707990),(1163,134702725243050),(1164,1103483076057931942),(1165,3579082731499056414746),(1166,1139539913509036205),(1167,1099011914909311159),(1168,3579064711052628934726),(1169,1094503367748239538),(1170,29319698144468333356040209),(1171,8265136760399987286172),(1172,96768768655499),(1173,16308920494),(1174,1044962122311065769),(1175,1585333595798208537),(1176,828762948696793241),(1177,1094477525197996179),(1178,101716571013289),(1179,1695918),(1180,1630397080533745738),(1181,3039575),(1182,1121529913046130869),(1183,3579082731499056414794),(1184,1121523315305160857),(1185,8744783628215627874498),(1187,508963939007791121),(1188,12618090910408166268950),(1189,12618090910408166268998),(1190,8929061902373466046630),(1191,1116988371072901145),(1192,1139547609419415733),(1193,1139547609687883957),(1194,264950301641537240492568870991),(1195,2974031),(1196,1135041812513890484),(1197,76171514204269013099806900),(1198,963865984279191577),(1199,1058471821681836238),(1200,6973711533054597242971),(1201,846779546028163211),(1202,623996742129880804165862785175),(1203,136351656124441),(1204,1058448728716075162),(1205,21475827737),(1206,34760233285634986286137366),(1207,1058448728715903115),(1208,128104850071694),(1209,851283146058317978),(1210,102816485294234),(1211,846779546430857363),(1212,846779546028204171),(1213,3579078226249758515226),(1214,36574175471422335722242073),(1215,133605831155925),(1216,792729752825897095),(1217,1094503917571219669),(1218,1085463729074946190),(1219,981904030141407378),(1220,1139544860908757171),(1222,129207985979598),(1223,8670987648019868237962),(1224,6936818042163634167962),(1226,1040428282691272873),(1227,103366643761299),(1228,16175112368),(1229,1135011021960085660),(1230,1135011021960126620),(1231,6899906535768877908119),(1232,873796744135131270),(1233,75264635363083714307678375),(1234,1040432681274695830),(1235,7158124910807975280774),(1236,1040450824424702118),(1237,76473561110659443088392348),(1238,31133418919791602235465750),(1239,136905574121561),(1240,127008760782983),(1241,1094475325906346131),(1242,963870386017198219),(1243,7158165463547197513866),(1244,1121528813870399654),(1245,8560298174177856389209),(1246,1121530463204548777),(1247,8929034874177625145458),(1248,837768498281513106),(1249,8412526042313250930856),(1250,7158129430351393734795),(1251,34760196396652087829258266),(1252,299615645461891783585207615510),(1253,34155954870290006558760982),(1254,846779545692659851),(1255,13892829274),(1256,7158183480145401471146),(1258,480377259350914093897645138054),(1259,9335169527061367193780),(1260,215506963718150),(1261,58639691477383589835980938),(1262,76473487157030168680571050),(1263,58639654547857848767987850),(1264,6862977020473640075402),(1265,4624869764775942602002249773301894),(1266,13355924648408021327914),(1267,1094498968359288949),(1268,56220917221687881323651086),(1269,1058442681200779430),(1270,968375087236792473),(1271,8892389116999019921579),(1272,13651113095330339184727),(1273,124806650757288),(1274,8412557571359201657000),(1275,564559297457987292910505246854),(1276,65893947393870761792094364),(1277,8670843516337842946223),(1278,463045192032731043538280792209),(1279,100616522416263),(1280,824250551634116746),(1281,1094478076094898346),(1282,896317493198766215),(1283,1094477526137757831)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872410,get4 s1872410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a2c20289c70d79 0x1aec28285570206 0xea417083bd0a86 0x1ac450186cb0062) (w 0xfb4359827301ce 0x7a446441038426 0x44c2be81d70d5e 0x44e35886b301f2)) (q (w 0x27d408983e10825 0x121c24585570d92 0xbd408185490a8a 0x280c4cb86c30d8a) (w 0x76c359827304de 0xa9c21580310d62 0x21dc35741038426 0x44e241854905aa))) (q (q (w 0x1ac401882130206 0x21f417585a68207 0xccc25386b90d8e 0xb5c28285570d8a) (w 0x15242a282dd0906 0x27e408583c50086 0xffc419840b0d7a 0x1b0c1f681030d7e)) (q (w 0x1ac450186cb0062 0x9cc073826f03fe 0x40e359899702b2 0x27d40e889d10d5d) (w 0x75e2b0826f0916 0x6740edc6d30d5d 0x1acc36184cb13ea 0x76a109c1590d62)))) (q (q (q (w 0xacc24589f503a2 0xc436185490426 0x56413786b104e6 0x15842af8523132e) (w 0x111a109c6b30206 0x206c1f481d10952 0x9cc01886af13a2 0x1af4359899702b2)) (q (w 0xa9c1de86bb0dda 0x39c3588a030d96 0x40c2b0855f04e6 0x9b6359868b0752) (w 0xd041fa83fb05e1 0x1264219842f007e 0x22f44148349092e 0x13bc30e861f111a))) (q (q (w 0x12fc36486c710fa 0x9b41598303098a 0x1b2c36086b50d86 0x265c0ac826f03fe) (w 0x12ac2af85230a0a 0xbd436281030ac2 0x1a2c35986b11406 0xcca01fc2130752)) (q (w 0xc02186b910ea 0x1b1c35e810b0dc2 0x12fc18b86bb082a 0x233c1dd83c50626) (w 0x84c1d4803f0d7e 0x280c36582730d86 0x12ac4cb81590d62 0x1b1435981030ac2))))) (q (q (q (q (w 0x1ae415d8396807f 0x1aec19985cf06ba 0x8c065802b0c3e 0x21f412184ef015e) (w 0x132c25f831702ea 0xc435986c30626 0x90a065c6cb0d62 0x1522012c0250046)) (q (w 0xcca109c2dd05b6 0x75c2a4426d8582 0x3e42be80cb0566 0xfc07d86bd04e6) (w 0x7fc2b085050d8a 0x5643618a0304de 0x40c2af8523132e 0x75e01886b10d66))) (q (q (w 0x23c4160c93b09e1 0xea41dc86bb06ba 0x56436586c303ae 0x9cc07c857d0196) (w 0xfc07d86bd132e 0x15842af85050d8a 0x280c13781ff0206 0xf6a0ebc6b10d66)) (q (w 0x1aec173835d0f7e 0x75c35c842304da 0x32c15980250426 0x3ec07c86bd0afa) (w 0xc436186c5007e 0x7fc3588a030d96 0x56413980e704de 0x148c2828561132e)))) (q (q (q (w 0xfe35981030abe 0xb0c19989031285 0x3e42be8181004a 0xf5c17383f50d16) (w 0x13c430f85c707b6 0x1afc35d86bd06ba 0x1b0c20c8423083e 0x39c35880310d66)) (q (w 0x44c15940cb82b2 0x3ee35880310d86 0x11ac01583a1058d 0x121447681770486) (w 0x132c25f89f5073a 0xfc06580fb054e 0x157c2b085050a46 0x1b2c0ff81590206))) (q (q (w 0x280c1378273132e 0x1acc35880310d86 0x11b41cf8492807f 0x1214476806f0046) (w 0x8fc121809710f2 0x9f41f186af02de 0x1ac4359803f04f2 0x6740f040cb8062)) (q (w 0x5bc081c54901f7 0x9e413e83e30d5e 0xc435886b3007e 0x1abc0b780fa8227) (w 0xfc13c827d07c6 0x1aea0ebc6b10d66 0x20143be86bf0776 0x187c2df8829064e)))))) (q (q (q (q (q (w 0x21f41a284ef0c3a 0x11c030885f0c86 0x1b2c35886b300b2 0xf1c06642138752) (w 0x201435f826d8776 0x190c277861f1052 0x77c40081ed10fa 0x1cc364857d0426)) (q (w 0x90c04b880b0d96 0x1abc0b7823f03fe 0x1acc13c827d07c6 0x44c1d480cb0d8a) (w 0x75c2a185590a0a 0x1ce01f86b10062 0xc4358802503cd 0x110403986b88197))) (q (q (w 0x90c11f80970196 0x9f435783e302de 0xc4359803f04f2 0x80c4ad403f8d62) (w 0xc4359880b047e 0xe62039c03f0d62 0x22fa065c20f0406 0x280c021c2750086)) (q (w 0xe0c065895907c6 0x245c35986b1007e 0x1abc0b7857d0a86 0x1acc01886b100e6) (w 0x58c0ba823e80e7 0x150c1c189590196 0x1acc3618073140e 0x1ce01f86b10062)))) (q (q (q (w 0x21e40ef85751215 0x27fc11f82030d5e 0x1ac401886b3004a 0x782089c07305c2) (w 0x3ec24641d78632 0x12141f140fb85c2 0x14e40eb811101f6 0xc411f820300e6)) (q (w 0x3ee35786b30d62 0xf041a784c909cd 0x1d8c35f4111919e 0x117c2fd88290222) (w 0x1384441887d0d72 0x80c4fa86430632 0x1b0c12089fd041e 0x56435880310d66))) (q (q (w 0xd1c13a41118752 0x84e0ac86b307c6 0x332161c0f91161 0x1a2c1fe83bf073e) (w 0x1acc35f82130586 0x44411d803f0d9e 0xc44d1817d0d8a 0x5ac0cb86af0a72)) (q (w 0x1cc23881130afa 0x44413680fb0d62 0x1abc4d1817d0d8a 0x15f407d816b032e) (w 0x1cc23885390226 0x1aca039c6b10062 0x8ec0eb40cd84ea 0x5641f18347019a))))) (q (q (q (q (w 0x245c35940cd8d62 0x3ee01880730a8a 0x1b2c43e861908bd 0x5ac12081ff041e) (w 0xf8c0eb80cd09c2 0x141423886b301f6 0x152423e86c50a8a 0x336358803100e6)) (q (w 0x1ac401880250639 0x10e021826e81f7 0x2084088c1cd1251 0x32c154848d02fa) (w 0x15f401f86b30086 0x152435880cd01f6 0x1cc2a2803100e6 0xc42a2403f8062))) (q (q (w 0x1acc01f83e3122e 0x1cc081403f80e6 0xfc358816f0062 0x25413a403f8d5e) (w 0xfc10680738482 0xfe35880310d66 0x32e1fb862f1169 0x33636782790591)) (q (w 0x1ac4106803100e5 0xd7406540738d66 0x1acc07c8a008197 0x8c2de40f98d62) (w 0xf5c255857881f7 0x13f42c7835710be 0x25ac331410389f6 0x1aec31f89ed0aee)))) (q (q (q (w 0x40c36580cb116a 0xfdc02183e3122e 0x1a2c073803f0d9a 0x42435e804b01f2) (w 0x1cc12080290afa 0x5f40b786b304ea 0xc4358823f0d5e 0x8fc357816f019a)) (q (w 0x10e35880310d66 0x198a065c8b71001 0xa243778251017e 0x185430485770fae) (w 0x79c0308643099e 0xc22086b90196 0x1ac40b786b300e6 0x1b34362847305ea))) (q (q (w 0x9446040bf807e 0x1cc05f80cb8afa 0x1ac40b780310486 0xc9c25585ea817f) (w 0xe7415a834510be 0x205c43b8643008e 0x6740f686b90afa 0x265402c806f0046)) (q (w 0x1acc12180bf10f2 0x1ac40b780730062 0x27d40b781d70d92 0x80c10786c304fa) (w 0x2fe35980430d62 0x12ac25684a70d8d 0x18432183450aa2 0x1cc03786b9008e))))))) (q (q (q (q (q (q (w 0x184012857c80c3 0x2fc45086cf0062 0x1b2401f820f0d96 0x1ac4021820303ae) (w 0x135a030c0730d66 0x200436286c7095a 0x75c364806110f2 0x1b3c10181ff0d9a)) (q (w 0x83c36580bf1142 0xfc35986b10086 0x11cc0b286c880c3 0x13bc30e85f908be) (w 0x1b1427081d510fa 0x5ac0b7817d13ea 0x1b0c05f88a100c2 0x1cc01f86cd0062))) (q (q (w 0x10c10786cb03fe 0x22d2021c6b30d62 0x10c35740619096 0x1acc18c89d08087) (w 0x1cc357804302b2 0x1acc101826e80df 0x1be03780430d62 0xfc36684730d92)) (q (w 0x1acc021826e817f 0x1940e889d6819b 0x27d402580ca80cb 0xc436184e10952) (w 0x1acc13980730d62 0x2762065c6af0086 0x17c4257801f0a5a 0x93c2fc84d708be)))) (q (q (q (w 0x13bc166861d0496 0x7fc06586c710fa 0x2fc03786c9019a 0x1b04355845b05ea) (w 0x280c365803f0d9a 0x7e35986b10086 0xc443c80fb1349 0x1abc037c0730d62)) (q (w 0x10c00f86c504e6 0xd74319401f8d66 0x32c03286d2817f 0x134c357806f05ea) (w 0x80c139807302b2 0x1b2c00f88a104de 0x1ac4021803f1406 0x15d40ed401f8d66))) (q (q (w 0x9cc101801f0d92 0x1cc0ac804304de 0x15f200fc6b10d66 0x8fc1208029012a) (w 0xc4359804904d6 0x27d2014c01f0d62 0x5ec012823f12e2 0x10e1068270807f)) (q (w 0xc4361803f0afa 0x1abc0d981a70d62 0xfe014801f0d66 0xa435980430d61) (w 0x10dc1d480f68053 0x1b3c2b0854907da 0x20a424c84ab095a 0xc430e861f117a))))) (q (q (q (q (w 0x13ba021c01f034a 0x1b1c0188043102a 0x1b2400f86b3036a 0x94403282e88087) (w 0x1b2402186cd08e6 0x7940ff82030aea 0x15f40bd8025047e 0x205c362887d0052)) (q (w 0xc431b8663007e 0xe7436581b30d62 0x7c35986af036a 0xc40bd823e8053) (w 0xa413386af0d62 0x273a01fc6b3003e 0xaec2e786b91292 0xea422f88730bf6))) (q (q (w 0xc42a1854508e2 0x15cc20a86bc8087 0x1b344b282510766 0x9dc367868b0086) (w 0x2bc1f18279045e 0x904331816b02de 0x1ac40188637047e 0x99c36581b3034e)) (q (w 0x1abc0da887d0052 0x902021c01f0d66 0x5f411f4065818a 0x1aec02186c500df) (w 0x99c01f857d00ca 0x6cc35880310052 0xa6359801f0d5e 0x9040be86e51245)))) (q (q (q (w 0x6d4014820f1016 0xc435986af0366 0x27d200fc01f0d62 0xa6120824302ee) (w 0xc61eb85c50aa5 0x269201fc2bb0401 0x24d44f940438192 0x96c4f9406580c6)) (q (w 0x9e4138407384ae 0x3040638666818b 0x3400886668197 0x33633e80070cfa) (w 0x3de12c816f0485 0x53a07cc1a7132d 0x5a4081c011000e 0x91412082290326))) (q (q (w 0x3400386e28213 0xd52089c77f0022 0x56627284e9098a 0x150a05fc43d017d) (w 0x444df41658a2e 0x76e10587d883af 0x280a100c1af100d 0x5d41214213835e)) (q (w 0x116422a85408497 0x9be20d801e84db 0x276a161c20f09f9 0x200a164c8811112) (w 0xaec19342cb80ce 0xb5e0b188d0859b 0x79216dc17d1049 0x13ac4a6417182e2)))))) (q (q (q (q (q (w 0x141c287836285bb 0x119c4b887ea85d3 0x526295814885e3 0x24c2181c9b110c1) (w 0x774009431380d2 0xb5e03482d6862b 0x1ada18cc47d0a85 0xc86221831d82e6)) (q (w 0x4ba196c1d908cd 0xda2199c0b501de 0xc21a3c5030b72 0x10fa018c84b0baa) (w 0xb7c274434982d6 0x145c2af434f85ca 0x67c1a5889086a7 0x52e0a5846286b7))) (q (q (w 0x26ba1b1c4b909cd 0x744253437388e2 0x13244184383838a 0x68a1ccc4e709d2) (w 0x5f44d2823f1252 0xe7e114855c8347 0xe7a1adc1ef06b5 0x24a4180439f8456)) (q (w 0xe8621e84f28603 0x242a1d3c7d30699 0xed6429816505c2 0x149424682e10a89) (w 0x67c49643bb9166 0xefe10387d8877b 0xf061118229047d 0x25321e2c19f09c9)))) (q (q (q (w 0x10ec2e143c782de 0xdd444b872309f6 0x1ce434987270e62 0x88c13a81a5036a) (w 0xba21f0c287045e 0x170c258824f03e6 0x203c1ba82890686 0x1cc439586d50e46)) (q (w 0x17b42bb86930e4e 0x1ce421785e110ce 0x9cc0d281b50e6e 0x109c37e86df07c2) (w 0x36c1c688450842 0x5a4164424f8842 0x90410180f70dbe 0x178c425806c85d3))) (q (q (w 0xe344478719085e 0xa1c4c8406d81b6 0x80c03686df05d2 0x93c1208243041e) (w 0x49421081210246 0x9ec1e8406d827e 0x4c400f424f84ee 0x196a036c06d04f7)) (q (w 0x10bc10785e300c2 0x108409180db0482 0xebc32486430262 0x1a4036865f0cba) (w 0x1c00684da80c3 0x1b64fa81690022 0xa1e13885ab04e9 0x754174c1cb04e5))))) (q (q (q (q (w 0xf8e09b801e87c3 0x209c45a406180c2 0x83c3d7850706ba 0x226c12043e583fe) (w 0x1e6439483e5050e 0x1084090812301b6 0x1ecc3d8827b027e 0x129a030c3e300c2)) (q (w 0xea41ba43e58986 0xfee2a185490a0a 0xff434584210d39 0x5ac40042fb85f6) (w 0xaec23086fd0e62 0x1ccc23e872f03e6 0xd0c1fd8471099e 0x1f5c44680690c92))) (q (q (w 0x10c42f085e710ce 0x1c8c39386490686 0x4942138421026e 0x18417d86930d62) (w 0x73445543fb84f6 0xcec48a43fd83aa 0x1ce219dc2b7075a 0x48400f43fb87f6)) (q (w 0x90406c88dc87ff 0x100612e820f050e 0x90411780d90a89 0x36612e828704e2) (w 0x3de36f80f713e9 0x10ec25584a30e25 0x13cc2aa82e705d6 0x20b441b884b07aa)))) (q (q (q (w 0xd0c21885e10bc6 0x1c5c384864706ba 0x4dc17d80f70e0a 0x49421384210246) (w 0x100406c81ff003e 0xbee12e888707fe 0x49409180f70e35 0x36412e8887027e)) (q (w 0xfec17d83ff07c6 0x1ca409fc06104f6 0x1c2c07b80d884f7 0x49409881210246) (w 0x4fc3d3827b003e 0x11f4399406180c2 0xd0432c40d98e5e 0x11b207bc1d30ca2))) (q (q (w 0xb841e6413f890a 0x74e2a285430702 0x19aa13dc1e903c5 0x9340aa42fb92ce) (w 0x7b40b781e487c7 0x5bc31281e487f7 0x5a4006810287ff 0x149412f85448207)) (q (w 0x100628b85f484bf 0x75a202c0ad01c5 0x9f43fd41d78f7a 0xba613e82e88817) (w 0x71429183a70731 0x9f41748273120a 0xe9e0a6823e8733 0x97444380bd0495)))))))) (q (q (q (q (q (q (q (w 0xaa444584048497 0xa417a440582b2 0x83c17489d6881b 0x105e3c582710572) (w 0xabc15884131071 0x105e13e8416855f 0x1c1438981f30e21 0x3fc2f088670e12)) (q (w 0x38c1d4841981ee 0xe640a880210302 0xe1c20980ad0546 0x9cc2b0855d035a) (w 0x2dc13e82e90816 0x90c3578421055e 0x1bf403482410406 0x227443f40ad8e16))) (q (q (w 0x1064427800f0372 0x15241d483c902b2 0xa40c8819705ea 0x2dc05686070496) (w 0x90c3578421055e 0x1a41208203041e 0x105a056c70b0dfa 0xe34447415982ba)) (q (w 0x1c5c47887108497 0x20f4151c7090e0a 0x101412580ff0bc2 0xa40ca8191032e) (w 0x1c2c05681590c0e 0x904121820f0406 0x4840918137055e 0x1abc05b81310842)))) (q (q (q (w 0x24dc03080690dfa 0xd0420488f880c3 0xae40818274815b 0x92e212870681ff) (w 0x1bfc03082e98d5e 0xe1e0bb894c80c3 0x11921ccc47d0a91 0xd1a14ac29b052a)) (q (w 0x10161078a0702a6 0x10261f081af0949 0x39406f838505f9 0x344fa80c481cb) (w 0x9e413e80fe870b 0x105e11382b881ff 0x6ec121802101c9 0x5441d34021817a))) (q (q (w 0x13041418822817b 0x67c0c9846681cb 0x404010884e8377 0x22da010c0b701e6) (w 0x18e43898893081a 0x11c32382730362 0x94427805f008a 0x83c010812f00b2)) (q (w 0x2dc12087050e12 0x1bf421384210176 0x1bfc38786af00d2 0x107c21386bc8043) (w 0x1ae4210877a804b 0x14842bd4025804a 0x860308020808b 0x17e294858101d9))))) (q (q (q (q (w 0x89c2ae40618122 0x10ec231409193ae 0x219c41e803e816f 0xe9e15d8462807f) (w 0xa0614182810b49 0x1612141c2e70705 0x103600680070022 0x106615d843d1151)) (q (w 0x129205bc16b016d 0x84385441d83aa 0xf7e1ef85608043 0x40a20fc4c50239) (w 0x108e0ce81c5838a 0x10ae15c8011068d 0x10aa21bc2b9068d 0x13ea215c421084a))) (q (q (w 0x10aa220c223045e 0x2ec121442b93e6 0x263c4af8102888b 0x74c2af444793e6) (w 0x444f984368893 0x10363dc840c886f 0x2aa235c25712a1 0xec433f44878126)) (q (w 0x126607988e4891b 0xf32257c2b910c5 0x594429897f0916 0xe1e0af83868917) (w 0x340b4800713ed 0x130e28b859c8963 0x119a12ac2550e85 0x1e3a262c177033a)))) (q (q (q (w 0xec43a044c98d02 0xec434d44cb8cda 0x6044db44d78cc2 0xb7c01a44db817a) (w 0x1bca01ac083010a 0x1d443a986950a0e 0x3ea041c66d0eaa 0x2ec0654085824e)) (q (w 0x3ee13f82808197 0xcca093c2ab08fd 0x95c03a42818262 0x5660b1815880eb) (w 0x212084c1c70211 0xaa43d24085812a 0x31c060814e85bf 0x1dc44a587588667))) (q (q (w 0x72c081447f851a 0x138614c84f88397 0x1d02277c43d12d9 0xfdc34a44f19176) (w 0xaec3cf44fb8e86 0x2182286c3951292 0x1c0068011029a 0x8340a8450f82d2)) (q (w 0x14ae0be87ea8a53 0x14ce3a083af0e89 0x68a000c0010b29 0xca0d1c17d10f6) (w 0x57c1e3434f869e 0x7060e081e0878f 0x40a299c5330ea5 0x7842c68539834e)))))) (q (q (q (q (q (w 0x14f610682351252 0xd229fc16f1251 0x236a0e4c1e30392 0x9f41c2455191be) (w 0xfd42e5455784e6 0x155c0d683848ab3 0x9c4106814e870b 0x3cc2c3455784e6)) (q (w 0x83413a457581fa 0x21a41664579836a 0x3f40808588859b 0x154610685508af7) (w 0x5421d0c35d0741 0x6d413a84a9052e 0x7bc29f45818af2 0x7bc0b781e08a7f))) (q (q (w 0x155e4b185568b13 0x26222cac09f0c21 0xb64071459d844e 0x66429c42d985aa) (w 0x9d229cc1e503ce 0x2ec13245a78366 0x5340a880bd048a 0x15ca05ec15b02ae)) (q (w 0xd143ea415b84a2 0x3f408085848ae7 0x16f625c804c8b57 0x104615382a90821) (w 0x125c26a82b511a9 0x219c2fe888d0746 0x12b41a086350c76 0x7ea26ac2eb0b66)))) (q (q (q (w 0x7c40f241fb84da 0x171625c87d28b87 0xae22f5c2a7124d 0x7a304c20b034e) (w 0x16c0304611884a 0xc941ea84070072 0x10c42f08867105a 0x9c201cc2eb0686)) (q (w 0x2602030c2730c12 0x20242d8460982fe 0x4fe0b9813e8b63 0x186613a81b3029d) (w 0x189e18d831110bd 0x12ba1dac1990769 0x12450144af93e6 0x9f410940499202))) (q (q (w 0x27d403182408427 0x24d4121406d80da 0x79a036c06d02de 0x83411d81510046) (w 0x44608885968047 0x4ac164853d04e9 0x7840bd816f03c6 0x138614d84e08593)) (q (w 0x1cc2016c02d1409 0xb9c1ea453d85d6 0x95c48c85448b2f 0x21840d5839c8c57) (w 0x18be0f4860903c2 0xf8a319c829085d 0x74448843e38492 0xddc227411d823a))))) (q (q (q (q (w 0xf6607583d8889f 0x25ba31bc06b1309 0x2c4e246398202 0x89404982188c8b) (w 0xd961a08364844b 0x13041c181cd07bd 0x19461a1843087bf 0x53232cc3570585)) (q (w 0x90c120817b041a 0x77e4ce81de8cb7 0x6cc36f88c10019 0x17242ea83d48cbb) (w 0x13b410e81488cbf 0x5f4237414989e6 0x19fe0bf80128cc7 0x235a340c17b0025))) (q (q (w 0x41c214468b8a0e 0x26f4274410781fa 0x173c4a544898912 0x1aae1ae83da8d43) (w 0xbfa357c2290abd 0x1c4f143118622 0x6ac4c246b3801a 0x171c20346b58d66)) (q (w 0x11f414a46b78c06 0x1aee14a82f68d73 0xe5a1c2c1010709 0x1fe41a646bd86ba) (w 0xc3c026434d8972 0xb4c232404d8946 0x12c18842f785ee 0xc3e1c188c30816)))) (q (q (q (w 0x1fac181897108cd 0xd9e1b385488947 0x9ea018c3f70061 0x88c27e427b8356) (w 0x23bc2a446bf845e 0x120427446c18486 0x1b1601382c68d87 0xda2363c0210799)) (q (w 0x140c2dc809d07ce 0x82e105844104e2 0x821f3c87f10a5 0x149407a44418836) (w 0xb4c36240f582c6 0x5cc36181e508d2 0x19fc0f242d38902 0x226c25c85a888d3))) (q (q (w 0x1c72031c39f00c6 0xeb42d745a980aa 0x4e400f43ab8756 0xce42d743ad8b52) (w 0x211c4a44339867a 0x61a19ec3b10866 0x93402741879182 0x1882027c3f70512)) (q (w 0x243c0f9424d8c82 0x18862d5801e8b73 0x27d420682290481 0x7a362c16f0f72) (w 0x58c0e681c70592 0x155a164c76f0d8a 0x1884164817b0ede 0x188612182c982f6))))))) (q (q (q (q (q (q (w 0x78449a81cd0819 0x25e400f46c58452 0xb240d986210d8a 0x80c03885388c43) (w 0x90c46d82450b0a 0x7c31082c90f72 0x18864d888788593 0x31c2c285ab0b4d)) (q (w 0x161636482c90182 0x79c011806b0d91 0xb243b785850476 0x6cc199801e8047) (w 0x8e164876f0046 0xb264a5835d0cbd 0x190a2c2c1ef1329 0x8340d981e70ae2))) (q (q (w 0x7a2d5c16f047e 0x16ac00a865f818e 0x5bc11f8243041a 0x1b16038801e8b57) (w 0x5446d80c10c85 0x24d429c81b30d8a 0x5bc0af86570b56 0x25604a8912802b)) (q (w 0x6d40f181911001 0x9fc07982728b57 0x38c03e80e08c87 0x176e13f85da80fb) (w 0xae232bc1b91399 0x16240f086c583d6 0x8342be46c98406 0xe4a365c12d0afb)))) (q (q (q (w 0xd741d885050582 0x1b1c37486eb0a8a 0x7fc2c184210836 0xa841078237015e) (w 0x10941068151054a 0xb062be85ef0196 0x7941e688d90389 0x2ec160841b03ce)) (q (w 0xa94365857d084a 0x8340a8858d0542 0x197c11d82370406 0xb0615d86bc854b) (w 0x1c221c9c1af094d 0x1c1c389871109de 0x257438544ef8e2e 0x2184277857d8cd2))) (q (q (w 0x4b432e839d0006 0x40405d80c9015e 0x8ec101820f03fe 0x151a277c427054a) (w 0x11641588455079a 0x32411b84ef0556 0x1c2a158c41b0176 0x6c42e544ef8836)) (q (w 0x106c383870b0afa 0x10fc32b87170e12 0x8ec057820f0562 0x108415280bb0192) (w 0xe9423742a5803e 0x19543d642b190c2 0xf742fa40f781ee 0xc9a1d2c5b709f2))))) (q (q (q (q (w 0x226c08143dd868a 0x146c18c458d8326 0x26c44f0451b84ae 0x16de0be88610006) (w 0x200232ac6b90edd 0x1bb4348465f8cfe 0x1af637f80e701e6 0x1c8a363c94f12d9)) (q (w 0x2002365c01f084e 0x12e43a746818d02 0x1b3e213801e8d9b 0x5ec0f3826b0489) (w 0x1cfc3ab80fd134e 0x1b3c00f85ad0d96 0x196c44d81128da7 0x16b436983ff0dbe))) (q (q (w 0x1b3c39f87570d96 0x16b40ee82748227 0x83412286cf0e7e 0x44c03886e301fa) (w 0x16b400f86cf0e7e 0x44403641138d96 0xc42c81b30026 0x1b2c2d6801f0226)) (q (w 0x446367873f0efe 0x216439f81b303cd 0x44406380c10dc6 0x1b3c00f85ad0d96) (w 0x1b8c08081b3133e 0x1cfc08880c70182 0x7c2d686cb0d9e 0x270c0b781c08223)))) (q (q (q (w 0x16b615282428227 0x71c2c689f310a9 0x8a40c9820f11d6 0x54c14c88fc8d97) (w 0x280c04a86d3829e 0x91436589008ddf 0x2772365c20f0482 0xebc21746f382c6)) (q (w 0x1c8e0f884e88e0b 0x1fa22d6c5ad047d 0x115c0e5472b8682 0x15d608085748397) (w 0xe9239fc51709f1 0x6c437f43a58c22 0x1d5e40686fe8363 0x18da322c00f0c89))) (q (q (w 0x12437746378352 0x16662cc81108ddf 0x15421b5c36b0221 0xf7c1874551800a) (w 0xf7e14a8850861f 0x44237cc6f90dfd 0x8b400f45df8bbe 0x1d8e4d68110845b)) (q (w 0x4423b7c9c90221 0xa5417b47719396 0x5a60b486b285ef 0x442031c16300c5) (w 0x28408846b393d2 0x1976080865c8143 0x722169c1ef05a5 0x6d40f141c982ba)))))) (q (q (q (q (q (w 0xeee12b83ba8ef7 0x1972359c6b3003d 0x7a40e4465d80d6 0x13561f984d48393) (w 0x27ca3bec4850b1d 0x208a3bfc27d04f2 0x1dfc159855f0636 0xc6e28b84850906)) (q (w 0x111e223898d0019 0x129a241c59d0571 0x20440f584e711fe 0x138a2cec4bd0356) (w 0x12ec02684e70846 0x9443a9404d913a 0x23cc2ad44238cda 0x6460c886248977))) (q (q (w 0x138e24881a903cd 0x1e6002800b00f1 0x1f92026c04d0b79 0x50408f455b84a2) (w 0x7540c240ab8156 0x7b40c1411f86a6 0xc0425083c48283 0x7bc14d816f0b12)) (q (w 0x27944ab83288307 0x7560f786c4830b 0xbd427981ff1085 0x192a180c4eb0876) (w 0x224c41143c58266 0xb9407146258982 0x2e4038802e85cb 0xc2442387f6805f)))) (q (q (q (w 0x1240df8a028173 0x9c41c58486837f 0x141418c41198232 0xaec21e85f08633) (w 0xc4602383108717 0x12bc243c51711ed 0x202c0cf846c8be3 0x8ac35746c582ee)) (q (w 0x6c022805c8d5f 0x178443383250746 0x1ffc21880eb01d2 0xc2c24b401b85d6) (w 0x62422f4045860a 0xc5c48840e9831a 0x8a425741899156 0xd4c429848704da))) (q (q (w 0x1d3421e874a831b 0xc16452873084db 0x16f20c6c11f0319 0x74a185c4b90dee) (w 0x145c1f38853119e 0x260c28082b2862f 0x1eec4f88788864b 0xd4e228844b0f36)) (q (w 0x874046c08d0001 0x9140cf89f48747 0x1b2a1f3c4550486 0x23f41a3809d0132) (w 0x266c1f5444b841e 0x12f4253445192d2 0x26c40bf82f088bf 0x12be44d8286892f))))) (q (q (q (q (w 0x12f606080c70b0d 0x182c32e81b312e5 0x12c44f989b88a03 0x123624687a88b0f) (w 0x1a44334815b0e31 0x18d445a871882b7 0xf5438a882d08fa 0x1a4417583f70c62)) (q (w 0xd5c1a845bd8e26 0x10dc10586bf0876 0x135439981ef00c2 0x79c39881a505d6) (w 0x1b7c33f845103ca 0x48409281230e52 0x1cb421283f70836 0x1cd402a86fd0d26))) (q (q (w 0x7c08883d30e3a 0xc643a7460b8a96 0x16cc2a982470846 0x17f42bb86350512) (w 0x1d3427d89e50c0a 0x1ac43c81a50366 0xf4c06380bb02a6 0xe744d9843b0222)) (q (w 0x1d1218cc01f02fa 0x167c20d874f09aa 0x2244103874d086e 0x269442188e90c22) (w 0xf4c1ce89b30632 0x114c14d801f0222 0x2754032431982fa 0x20040da807103c2)))) (q (q (q (w 0x110c21f8751136e 0x182c00f817d0632 0xf0414340658536 0x31c34786ef0202) (w 0x1bfc107801f11d2 0x8bc32c83508633 0x4044758287034a 0xbac107801f0092)) (q (w 0x3f42d840498222 0xc640c08049109e 0x1c5c1fb84430e26 0x10ec03286910dfe) (w 0x182c2a5801f0536 0x1c5c212844a8093 0x81c42140658dfe 0x188401583bd0206))) (q (q (w 0xc7c43085b7005a 0x1154331817d0222 0x8840e24319902e 0xef40f28843086f) (w 0xb431080270056 0x205c22a861110c2 0x19426ac17d0cc6 0x7c1e9860b0092)) (q (w 0x1352024c111063e 0x263a26ac111063e 0xc01583e7035e 0x11bc23388610b7a) (w 0x1bfc088831f07a6 0x12426a870706ba 0x49c3ca815a8b63 0xf7c35d87150fe6))))))))) (q (q (q (q (q (q (q (q (w 0xc7c38985bd0c62 0xfdc383835d09d6 0x12ba093c54b0d22 0x56e31c884f01fa) (w 0x16c40c08235024e 0x12426a86ff00d2 0x12be088854b003e 0x27d21b0c68f06c1)) (q (w 0x18e432b81b9083a 0x1c3c0bb818106c2 0x11bc0168860883b 0xb622d8c111063e) (w 0x2ec18982a905fa 0x16f409386bb08ca 0xd7425785b1083a 0x1bfc088831f0e0e))) (q (q (w 0x109400f804909aa 0x171c2cb4127803e 0x13cc32b861f1126 0xa40c081ff06c2) (w 0x56a16cc2430482 0x1bfc00f8181046a 0x12ac1c9807282b7 0x1a2c2aa82e70e32)) (q (w 0x171c314863507aa 0x7fc279861f106e 0x1a4334815b048a 0x114c21d82d9048e) (w 0xd741ce869107ee 0x49c37f84250e0e 0x1242a5801f09d6 0x7fc15286c682b7)))) (q (q (q (w 0x2ec34786690c72 0x1094383815b015e 0xe7421d801f0dfe 0x56e02484eb024e) (w 0x1d041ae824d0601 0xe7421f85e9048e 0x54a126c01f09d6 0x93440088db00e2)) (q (w 0x184421f89b70bd2 0xa6c1ce815b02fa 0x124275801f024e 0x48c33f81e6824f) (w 0x1520adc1b5024a 0x7c38e824d824a 0x211416442a5824e 0x106c318872501b2))) (q (q (w 0x119c15a890d084a 0x116c152867f08de 0x13ac1ce869307ee 0x56c39882eb0092) (w 0x7c38e80550dfa 0x2182024c111024e 0x79c01581b30186 0x48c024402b88de)) (q (w 0x7c093871d00aa 0xfcc01c87308093 0x4cc394864902b6 0x1bf436a871f026a) (w 0x7c088871d00aa 0x1352061c049021a 0x1c40a840d9873a 0x25a42bc843f1002))))) (q (q (q (q (w 0x215c2808332824f 0x23a410788eb018e 0x21ec079812701b2 0x1c4248415182fa) (w 0x170c32542a582a6 0xca419c805b0e9e 0x17c2b582bd0646 0x17042e3840701da)) (q (w 0x27941ac835f0c06 0x1ac43c81a50c02 0xc6421d82a5006e 0x1d3406c82eb1366) (w 0x1d1c36c817d0222 0xde30887410e76 0xe5a02dc4430631 0xbb402f82bd0166))) (q (q (w 0x173c2e383d507ae 0x54c18080890c3e 0x1354415835d0bd2 0x1a4336805b0ea2) (w 0x1d0401b843f136e 0x21ec0a886d90e76 0x434088817d0c22 0x2cc176805e806f)) (q (w 0x172c49f891b0162 0x110c032405f86ba 0x1c2c2be805f0e2e 0xf4c17484250836) (w 0x19a436887010222 0x1c2c2be863281db 0x10ec4f2841b0c06 0x23ac0328425034a)))) (q (q (q (w 0x110408883d309d6 0xb6638986ff01e6 0x106c385857d127d 0x444175870706ba) (w 0x1c4c16c8717084a 0xdc220810d01da 0x1c2c2be805e806f 0x19a436887010222)) (q (w 0xdc00f40ed8e0e 0x1d1201bc0c30092 0x13bc0a882d98836 0x124061803707e6) (w 0x10dc0f24037803e 0xffc4ed824503ce 0x5ec0388049818e 0x7c07880ef0db6))) (q (q (w 0x122061c73d0e92 0x1cf43a486db02f6 0x17cc0b5814a8093 0x1d443eb851d1366) (w 0x17c2f082ed0166 0x132c21889211092 0x192c1f980390686 0x4bc20d81330e8a)) (q (w 0x22414080c10cda 0x10943a082bb0092 0x1b64086801f0222 0x10c2024c0c30e76) (w 0x4441f98343059a 0x10943a082d90113 0x12402c80670c96 0x1c7401b874b003e)))))) (q (q (q (q (q (w 0x12a43eb80b68093 0x1784173843f036e 0xe421789210e9a 0x4c432584cb0686) (w 0x1cec36c810d0266 0x1f82059c7410576 0x4bc05780bb0996 0x106c3a283f30166)) (q (w 0x109403587410576 0x1d2c38e80c30092 0x12601b801f0222 0x9d40f3823b0025) (w 0x2ce0d9806b0006 0xec402f40b781e6 0x112c1f9858300bf 0x17bc0a2856d0dd6))) (q (q (w 0x30406385e90196 0x30e00f811107a6 0x641d5856900b9 0xd4419b83430076) (w 0x25543ee85990592 0x15bc2c582eb087a 0xd7408882bb0ada 0x14e41b7826480bb)) (q (w 0x1c44ed83ff00d2 0x1094002800902f6 0xc5413a414b8836 0xa0610688db02a3) (w 0x160c37583f300b9 0xb440a58281103e 0x106c06186cb05ea 0xf4c21280b711ca)))) (q (q (q (w 0x43401b8111063e 0x17600f804901e6 0xfac12781251181 0xfcc01c8731036a) (w 0x4d409987290c92 0x44402a86d50e3e 0x7c02480f3021a 0x52c140857e8073)) (q (w 0x434472841b0186 0x12405b842501e6 0xe402e801f006e 0x1261d8893e8073) (w 0x14c0a480e90511 0x15dc2b385f90c36 0x70c2ee85d90bae 0xfdc1a883d51212))) (q (q (w 0x17608882eb087a 0x2de122817b0459 0x162c2c1835d00b9 0x5142b782d10896) (w 0x15fc2f485ef0196 0xdc088831f07a6 0x7c06380c1084a 0x9d411d81de80bb)) (q (w 0x1ac0d981010aae 0x3e00f80c7001e 0x7c007805d0979 0xf52007c0390a96) (w 0xd74175861f0b8e 0x207c2c1858b0742 0x1760ff820d0afe 0xa1c13881670211))))) (q (q (q (q (w 0xbd4168805d04ea 0x44418f83d30d96 0x2da061c01f084a 0x54c47482d100ba) (w 0xf4c06180fd045a 0xe401b8111063e 0x3c2a5801f084a 0x80c122405d87ee)) (q (w 0x7c02e817b0296 0x404059405d801e 0x1a426b82c88187 0x106c32d80db0d3e) (w 0x1a9c16886a505d6 0xc7c1e986cb05ea 0x1a6c15d86990186 0x1a8c2a5801f084a))) (q (q (w 0x142c04640e98222 0xe5c27684f30076 0x20ec30d832913ca 0x17642eb85bf117a) (w 0xd74175843d07b6 0x23a434086a70d4a 0x15d400b817b00e2 0x1a6c15d80e901ce)) (q (w 0x174351868d0d2e 0x444212800f0186 0x3e01c8037003e 0x3c00f812100a9) (w 0x19242b9873280bb 0x20240b8814103de 0x82c36f82870856 0x7c0888425024a)))) (q (q (q (w 0x1cb439080550a96 0x1b7c22887310b1e 0x1542a5801f024a 0x14141b98896811b) (w 0x1ca437a893f017e 0x109420d890d0e4a 0x1cd401b872f003e 0x1cc4182811105d6)) (q (w 0x23439a82f505a2 0x44418f83d300ba 0x3c34983f7006e 0x4c0f3405d8072) (w 0x174001806b0366 0x61c0f3405d803e 0x154091805c811b 0x7a007c01f001e))) (q (q (w 0x81c1a3405d8246 0x11c403a853281d3 0x3a43a880bf0592 0x10943a0841b0576) (w 0x5a400582eb07a6 0x7c035853f0c6e 0x1d63a4871d0222 0x11842aa83350ec9)) (q (w 0x16fc2fc863503e6 0x44415d85d9105a 0x1d441088502817f 0x2fc1ea835706ba) (w 0x5ec21286db0e82 0x1d2c00f849102d6 0x12542c7811105d6 0x154c10889e6817f))))))) (q (q (q (q (q (q (w 0xd5c1ae884b0ea2 0xaec19485990b76 0x1c421286db0e82 0x17403a80bf00b2) (w 0x13ec38e874b003e 0xbac01c800f07a6 0xdc24a858f0222 0x4ec47c874480bb)) (q (w 0x15cc31e864b1052 0x44402e874f0b66 0x3c1e984fb003e 0x3ac28c405d8072) (w 0x12dc027824902aa 0x14c15f828908ee 0x19b41a284cf09b2 0x1d1409d81390c96))) (q (q (w 0x219c446882911f2 0x18ec31e85770ace 0x7c088863f0c6a 0x13e39d87470db2) (w 0x11dc2d7851102a9 0xf8c14440e988ea 0x3a426786150aee 0x3a608885190a3a)) (q (w 0xafc07482ed07b1 0x15342e085c700a6 0x150a029c111068a 0x133c123842308e2) (w 0x14c2d086130512 0x4ec09c864b0cda 0x1d1c36c801f0222 0x155425b84b50e76)))) (q (q (q (w 0x14e02785530a0a 0x11cc23b821f04a5 0x50c26780d10512 0x1d1c36c81110c96) (w 0x11dc22783d481d3 0x129c05682e708ea 0x95c47d89db036e 0x19b410d855b0ea6)) (q (w 0x9ec09b83fb0b4a 0x20b444680e900ce 0x17b42f085e70aee 0x14c3a288f90682) (w 0x15542a984ab096e 0x1d2c00f8111009e 0x1cec36c871d006e 0x13ec34a873d0e92))) (q (q (w 0x1743a6803907a6 0x10ec27f404f801e 0xe44231875106ae 0x178441e87d71296) (w 0x132c10282bb085e 0x5ec21286db0e82 0x1d142d281b702d6 0xb2c2e1813707f6)) (q (w 0x444033813b04f6 0x11c446940538e96 0x44442685430e82 0x81c35a40e980d2) (w 0x1d4c2838751024a 0x90c0b5816f01d2 0x1cf43a4874b0626 0x7c05d80690a0a))))) (q (q (q (q (w 0xd0c21885e10fae 0x192c13787450286 0x7c088850500a6 0xe427d871d006e) (w 0x1d3c02e874d07a6 0x13c2027c00f009e 0x194432540538272 0x17609c81370e8a)) (q (w 0xdd2074c4230511 0x106c3a087450762 0x20a402e866d084a 0x44402785530c7a) (w 0xf4c27d8695003e 0x10aa027c039001e 0x167426884f90306 0x1d24088831f07a6))) (q (q (w 0x16405f405d8e3a 0x163c17580750652 0xdd4282805d0e9a 0x1fdc1ab869510ce) (w 0xe5405788f10ea2 0x13ec21785e1107a 0x1d0415d83d30072 0x132c08880370e96)) (q (w 0x3c38e801f084a 0x13440d585a480bb 0x16417383ff094e 0x12b41b281f50e9a) (w 0x203c255805d0e9e 0x1fdc1ab88670d2a 0xe5405788f10ea2 0x13ec21785e1107a)))) (q (q (q (w 0x1d0415d83d30072 0x132c08880370e96 0x3c38e801f084a 0x10bc2f6857701d2) (w 0x10941e984fb0996 0x1760078039003e 0x20ec08780d3072d 0xf5c2ee85d70ace)) (q (w 0xb6203ac35d10da 0x176007801f00ba 0x7a40e884a7093d 0x6a4322804b0e8a) (w 0x1ac2d2812f0836 0x276c103816f02f6 0xc7c31683130486 0x2ec034873d0222))) (q (q (w 0x89418940bf8e3a 0x1d0443683a9115a 0x1d4400f80bb084a 0x1d14044864a81a7) (w 0x4bc20d805900ce 0x2ec05f80d301ce 0x10943a082bb00ba 0x1d2c38e84fb009e)) (q (w 0x4441e98039001e 0x7a007c037003e 0xcca01cc00f0882 0x23ac365858f0372) (w 0x1c0c37e871700ca 0x211c478404f8dfe 0x106c385857d085e 0xf4c02782e9084a)))))) (q (q (q (q (q (w 0xdc388801f0222 0x3c348803907ee 0x1c1c2fb83a680bb 0x10ec212803102d6) (w 0x1c5c032892b11d2 0xdc388811107a6 0x40434780e70d22 0x1bf400f86ff00ba)) (q (w 0xaec03a4031801e 0x39c018824b0222 0xfdc01c866900ba 0xdc388801f0d22) (w 0xfcc2774031801e 0x3b201cc00f003e 0xba41c680390836 0x4340798441009e))) (q (q (w 0xdc00786ff0062 0x155a007c01f07a6 0x238c0a540318ee6 0x1cd40188003018e) (w 0x5ec1e0814a8063 0x160a01bc003018e 0xe6061801311b6 0x17612883b30edd)) (q (w 0x1f4400784210f45 0xccc1224065803e 0x1cd40d9816f00eb 0x314081801f0e2e) (w 0x9c413a81c700ca 0x2263a887730f7a 0x1d4400f80310e2d 0x2fe044875104ce)))) (q (q (q (w 0x34e038806b0b05 0x2ec3e7805d0d09 0x46c01c85ad015e 0x3643e280d3006e) (w 0x8340b78793024e 0x75c38b8735084a 0x9cc111827d003e 0x2243a88773017e)) (q (w 0x31c0a5403780ca 0x1c5c39a85830406 0x1d4404d801f0202 0x2da032c0370073) (w 0x1c5c39a8583018e 0x1d4400f810101fa 0x1ada01bc065006e 0x12ac24d806587da))) (q (q (w 0x8ac1cf82eb0abe 0x14e43e481a504d2 0x8f43e8868103ce 0x160c00789df02f6) (w 0x40407e87a301a6 0x1cd404480e7020a 0x4443b987bd0e2e 0xe4044c01f0ea2)) (q (w 0xc413381e28073 0x83410180d303aa 0x22400f87510f7a 0x1cd401b87cb0072) (w 0x170c0a140318e2e 0xe62e2834c806f 0x2260ae81970381 0xb4c2c2848113dd))))) (q (q (q (q (w 0x9cc1ce832c817f 0x11f417b40d387d6 0x7bc05f40e9823a 0x3ae1108842817f) (w 0xd8a087c0bb1349 0x3cc1f540398072 0x81c0ea411b84ee 0x19da093c06f0346)) (q (w 0x25209ac689001e 0xcdc216409584ee 0xa5c23c413987e2 0xaec492413b8536) (w 0x29c28483788293 0xadc058838f0a2a 0x116420b4155857a 0x5943be873e82cf))) (q (q (w 0x60e14a876682e3 0xc20c3c8190061 0x3c3aa41c19266 0x7b40f4816883a3) (w 0x75e0f589ea83ab 0x8620efc8650061 0x81c01841f389d6 0x81e28f803083eb)) (q (w 0xc2105c4fd0061 0x13ac1b842198886 0x88e275839c843f 0xc2112c4f50061) (w 0x145c018422d89ee 0x83e1078030847b 0xbd2108c2110061 0x13ac473424989d6)))) (q (q (q (w 0x94e47e80308497 0xc2133c8e90061 0x18b4018426989a2 0x7600e803084ef) (w 0xc213dc5f50061 0x13ac40e428192fe 0xa56275847a850f 0xc214bc8630061)) (q (w 0x247c018429b940e 0xb364058030857f 0xc2173c4eb13ad 0x59401842c38586) (w 0x76e0ed803082cb 0xc2176c8530061 0xc8401842f5877e 0xc56202803085fb))) (q (q (w 0x2332151c4eb0545 0x13ac048431989d6 0x20e27580828123 0xc2190c4eb08fd) (w 0x130c01843238916 0xcde2758386865b 0xc219cc4eb078d 0x394018406180c2)) (q (w 0x84e109803081cb 0xc21a3c3b50061 0x1004018434d91d6 0xd7e270803086b3) (w 0x18ba1b0c86f0061 0x13ac10b436389d6 0xdbe28d8030842f 0xc21b8c3a50061)))))))) (q (q (q (q (q (q (w 0x1b4c018431b8636 0xdd6365803086e7 0x1fb21bcc6ef0061 0x24f4018438789d6) (w 0xe3e27586f2871b 0xc208fc11f0061 0x189401843938d8a 0xe962f88030873b)) (q (w 0xc20dfc1bf0061 0xc5c01843a7890e 0x16e02d8030862f 0x362192c3250061) (w 0x13ac1a940d989d6 0x6360c6803086a7 0xc21d5c44b0061 0x13ac06943b59366))) (q (q (w 0x49e093803081a7 0x2aa018c1710061 0xab4247825d04de 0x21dc18882ff054e) (w 0x1c401383e90216 0x2694143815307d6 0x12940ef81d702ba 0x7840e781cd03d2)) (q (w 0x20942538047065e 0x9e0be81ab03ce 0x13cc218835d0f31 0x166c2d088371052) (w 0x3dc08a80db0512 0x106c21081250e82 0x1e404d8093084a 0xcbc21d802701f2)))) (q (q (q (w 0x12940f481cd039e 0x77c0f381e1094e 0x5f441281d70356 0x2694110824703fe) (w 0x45c04187de804f 0x49416382a70822 0xcc403c84250836 0x72c2738366808f)) (q (w 0x78c0be8235040a 0xcc03f808100fa 0x3840718005032a 0x8404b82350126) (w 0x38c0ca8033027a 0x25c049800501c2 0x24c1724033846a 0x11ac2a481f30066))) (q (q (w 0x42413a403384ba 0x1e9c10680fd04e2 0x1c403586eb0182 0x278400840798e8a) (w 0x90c46d825b04ae 0x1ce2005c0c10016 0x1132008c727001e 0x6dc046407d8386)) (q (w 0x1c7203fc00300d6 0x34c1824081836a 0x15741f684df06a2 0x7944bb82170906) (w 0x9e4090812504e2 0x4442d4871d05d6 0x57c0b180810e62 0x1c941ae81a50e5a))))) (q (q (q (q (w 0x7940f783d08103 0x4940d384250102 0x17fa040c5a90e3a 0x19fc182872f0576) (w 0x1cc4175808102d6 0x6d43928123024a 0x4442d4871d084a 0x137c2334081834a)) (q (w 0x1c6c00787088107 0x25e0e88742811b 0x26e1b7858f0719 0xebc38288471295) (w 0x173c47840ab87ea 0x9b427681110c3e 0x2482069c35d0e96 0x1d1417580e38682))) (q (q (w 0x426088874d0e9e 0xd74313853d07a9 0x1c7408887270826 0x1bf400f842107da) (w 0x178441686110e4a 0xe0421c8729085e 0x42e2d483a907da 0x16ac1fa853d127d)) (q (w 0x49436f81690e52 0x1c9c1ae826f0242 0x1c9437e801f0842 0x16a408883a90e5a) (w 0x42c46386110e3a 0x7a085c71d0d26 0x42c00881158842 0x1cbc32f87308217)))) (q (q (q (w 0xfd449f82bb05d6 0x48c09287290156 0x1084393835d04de 0x16a4088871d0752) (w 0x1ac437e87250e6e 0x42e349810b0c22 0x45e1e881a7071d 0x5cc0f6806703c9)) (q (w 0x610e8000827b 0x1fda0b8c2d51351 0x20f41a0803f06ee 0x4c421283ce832b) (w 0x42c2d4826f003e 0x2041db85928387 0x3cc321805f07d6 0x1c9400f866b0dfa))) (q (q (w 0x9fc0e183b910fe 0x1b5408880110e3a 0x43439687210e3e 0x1c9c13787290216) (w 0x10941e6405f822a 0x42c2d4801f0262 0x17c15682a704de 0x42e4b8816880bf)) (q (w 0x1aea098c4210021 0x128a0e1c2ab08aa 0x197c33f8223006e 0x49420d8427084a) (w 0x1a433640378246 0x244411182f6839f 0x88a01cc47d0072 0x7940f083030356)))))) (q (q (q (q (q (w 0xe41fe858683a3 0x7444e140399332 0x123c0c141d782fa 0x6d411141838542) (w 0x77e0cc81bb132a 0x36e1f686af01b5 0x7a6421826b10f1 0x1520f9c2af01fd)) (q (w 0x36c48d879504ae 0x226c073812101e6 0x36e210841b084a 0x117a102c1df0cd1) (w 0x88c32b81af11fe 0x108408e80e907fa 0x27ea074c427084a 0x19a406c827d061e))) (q (q (w 0x81413180cd026a 0x19c433a835d01b6 0x73c03486790cee 0x108420d8427084a) (w 0x197407c89da81b7 0x19c433e86690cd6 0x36c09a827d02c6 0x121406640f98842)) (q (w 0xea44dd811d92a2 0x47608e8548835f 0xf340b881730cd1 0x11242928523019a) (w 0x265c26d41cf823a 0x88c25086570632 0xb9c10f82a90d76 0x1982102c427084a)))) (q (q (q (w 0x9c42ed80e712f6 0x8161138204842f 0x172c05780290cd5 0x183c341421d8cfa) (w 0x120c10284710902 0x12ac10e83ed0abe 0x73c3ca82170122 0xd74338867d0cf2)) (q (w 0x4d407c86750cee 0x106c06d84270ce6 0x227a048c421084a 0xa42d186dd05f6) (w 0x2bc04585e5057a 0x246c217893f0156 0x19f43ca86870ab2 0x19d41ae867b0cca))) (q (q (w 0x185a045c67907ea 0x150c1ef85e10a0a 0x6bc08e8485085e 0x198406683f50116) (w 0x4d4048827f04f2 0x19dc33a835d01f2 0x109c21286790ce6 0x22e06d84210836)) (q (w 0xf44008805f12a1 0x20f44a582b5027e 0x42048c42f0bc2 0x10ec23784b1118e) (w 0x4fc14f8623099a 0xc841a982b5056e 0x14bc41e88371296 0xfcc1f6872506ba))))) (q (w 0x1f32066c3f107de 0xcd43c187c70e46 0x27cc09e80f681f3 0x152443f83df083e) (w 0x106c0108427084a 0x8ec335110e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,35363515423647906922577926),(3,1026919682631073927),(5,616563055088133962945344462990),(6,1026919682631073931),(7,1024091),(8,16913219766),(9,56523739179598271273353350),(10,6899906538517791113232),(13,17780392065163277254860618160043958288),(14,1058461374576181362),(15,158),(16,15033811097),(17,1080966727188471920),(18,737358),(19,623992812714954037216830398614),(20,69823878640316744065187990),(21,38386042712949807095311728490096812174),(22,109413756493959),(23,59848285179034902077702279),(24,76473745623131776531898482),(25,42041886221535592520729387290466631795),(26,435805674616520401644369838214),(27,5030609566527503263402595626188915),(28,42041886283446196044288802521938722931),(31,562165413741641321675455296180960576946210),(33,8523364137141049614495),(34,1630361895557537869),(35,103679242321787941390587178009591243075657008084564386110176649272),(36,29319845736439720394178585),(38,626470506330030860124707995828),(39,8486484154293343699058),(41,74961702814812763774509145),(42,12550848672),(45,71032915261994104947859570),(46,4464621029226291863574),(47,14564114547),(48,68915708536074926610923634),(49,9335137971623983227054),(50,13393331551860762992666),(52,1515673),(54,68915671624572380950904982),(55,1040432681274720431),(57,1121521114201645228),(58,58639654561375245726638218),(60,8264965599971626836064),(62,20106784478892191798926540709453717538),(63,8671005642625087955083),(64,626470504374437267290714955867),(65,8892398123648451748006),(66,10403111055),(67,435806883542358030672054009992),(68,8634125667475641458857),(69,8523238022605507026968),(70,16913219758),(72,22747195263789406842310964656154422342407353466967),(74,842272646657925267),(75,16913219770),(77,9187564044872695849074),(80,284758551601751306392154980378),(85,36574249231378683204780061),(86,508963939007823951),(89,6899906538517120106635),(91,6899906540167461298326),(92,34155954870290006558785615),(94,74960558977053760920043654),(95,72846451641945226757922985),(97,842273747377578123),(98,1139513522210095258),(101,824246153117777944),(102,20741070672151846148821427896606265694028375827295366843924559),(105,579425458482897086035090145367),(108,1053969318680060019),(109,1040433229419405336),(110,1058448729185837225),(113,4169401058206027432006),(114,9335174026808475754610),(116,75264524642088524000256115),(117,8523229028602338467990),(118,554661821551351293838032068636),(122,9335174029561348718773),(123,1080987069696835665),(124,5111783776525921695298741219369041),(125,139100905865373),(127,9335079425928473149594),(129,1026919682631098536),(131,8265105228604384698515),(132,72544183262012823772528710),(133,8597209658031483486350),(135,8523224525002308313241),(136,78),(137,579424854020289055635369484460),(138,219),(139,76471457992662962645827699),(140,4969735103338358236095075157491864),(141,8670811987291355209885),(142,344407132251449545516508081629608035950673),(143,1139547609687761010),(147,72846304054465343981478002),(152,16912924831),(156,12986944727089064566861),(157,129205704024239),(158,1040427732532715665),(159,1121523314097250473),(160,96218610016391),(162,80273610948643),(164,31133418919791602167889937),(165,463044889690595675988485554311),(166,873790146729820294),(167,873792345753075846),(168,463043378348817688168171225222),(169,124804368777350),(170,2580813044273250942387868984574817165252565617584174735383),(171,873791246241448070),(172,9335169496821240537242),(173,8671010148973494411423),(178,1139547610493157490),(179,134702188298408),(180,8412526041763293757582),(182,161630893957126),(184,127008157278374),(186,68915671629080378624761991),(188,1040455770549117063),(193,1117024662070820966),(194,264948790447315183715521740814),(195,1139547609016713330),(196,1121528813870227632),(198,1139547609688113266),(200,100617193595030),(202,4605263154588083785193258374979610622590205986),(205,55617118610871343442477204),(209,1040432681274704047),(216,851275993594962011),(221,127008761127081),(222,1053944579064430763),(223,70729097265501268822294642),(224,842266599142613106),(225,1040457423172321486),(226,1026919682966642856),(228,52896887902249042893193350),(229,130304208887976),(232,571992983282046357785873268851),(233,75264635291046463315312792),(234,8412526042863006523534),(235,38386083297579681657126075577601949811),(237,1139534963089514610),(239,8523238036900702134387),(244,69822365989283351690920078),(249,626465367767932537615290695834),(250,100617462112370),(252,131953275027600),(253,9187577558973267247304),(256,1139539913509134509),(259,139104664068210),(261,134154512908402),(263,102816619585650),(264,100617327632498),(265,9335110950026084720754),(266,129758144053323),(268,129208120270962),(273,15705333875),(274,134705409581170),(278,124808731189362),(286,139104933027954),(292,15436898419),(293,9298280537014675341427),(294,102816552312975),(295,851283146125410461),(297,1017928977057505394),(298,1008926175781945437),(303,1139547609419391129),(307,842273746773524594),(308,1121511768218574962),(310,1053968769125081187),(311,225),(315,828762947421626482),(317,9003029041347177382002),(320,124259378307186),(321,129204495949899),(330,6899902034917157068915),(331,1139547610090455154),(333,842274297670066290),(337,846820508149536202534379257943),(338,579424551788798115483334361226),(343,1139536614840287388),(344,8523413688830437548166),(348,1026919683100868776),(351,1099002566443196530),(352,103367400792108542871592982),(353,1098993770350174322),(354,1035945575865450695),(356,34760011924706101771714630),(357,1085463728873529489),(358,842274297670320242),(360,71032730812578761746538634),(361,72846304045474638944657577),(363,16644513965),(364,12483551328),(365,1067480117562171565),(366,6863017558368784269427),(367,1008923428546789520),(371,9335169523759611019379),(372,1425494),(374,1139547609419415666),(376,74962256293718159898493070),(377,12175328519691929477130),(378,1139534962821079154),(380,109962371203209),(382,9187537021625127215218),(383,981897982156300426),(384,111834013960417611940257874),(385,8523413693231168536719),(386,1053968768856645731),(387,1504253408134668358),(388,1585329197751664719),(389,76473450479738995382894798),(390,126941195970631135958482956),(391,9335110960471713652909),(392,995415378242396303),(393,100617260621977),(394,539806541559686229030786383986),(395,5132066192780362879432480383238258),(396,6936818044912748806259),(397,42041886263639155932326145372989120626),(398,1121523315976298665),(401,5132066192176010650078611258933362),(402,71032915325061543570718834),(406,76473745650164369412382834),(409,7158160953350030549130),(411,8523233532751855820915),(412,6863017558368448749683),(413,436896997912944662),(414,34760196392146288641253398),(415,5030592243528309458705257524805780),(419,76473745650164368942637170),(420,1058442130370945063),(421,1139543212648366256),(422,842273747041992818),(423,8892123369431062618246),(428,76473745587107379573063794),(429,9335137971074227364009),(431,16376160370),(432,1139547610493419634),(433,571992983282041853086264336499),(434,4169401058206027399182),(436,981902380739747986),(437,436897547064320014),(438,9335169526511208620205),(440,134155587002482),(441,56524034345510701504708722),(442,842273745968218226),(444,6936818045460558168178),(446,995415378779332754),(449,129206173704365),(450,76472970648196653763518603),(451,6899902032168378056819),(453,886401642377635721902182555727),(455,9334894774494520754291),(457,8523287577596651708530),(460,1121528813870317752),(461,119861331779735),(462,9335174026810422042738),(463,139104060121269),(464,111829881547431942942285874),(465,35363515423647907258122246),(466,76473745596113477034147954),(467,1139547609419292786),(469,8338910223695779127410),(470,15100985497),(474,824250001945419890),(477,76473745650164369345388712),(478,1040455771153162409),(480,103916131229862),(482,837758052048543760),(487,1117015867454570648),(494,12322933991431280402446),(495,8560329705974532849870),(496,130304678666394),(498,1058458625931321514),(499,8597025012095827361942),(511,824254950418858126),(513,139100838338653),(516,1058470169796780186),(517,1139539910891774106),(518,1080962878159519856),(519,139104060383445),(524,284758551601733291994249576486),(529,136351925338169),(538,792729752826011783),(543,1058442130840871051),(544,11678245017),(546,828762947891486873),(547,8670951612624034693288),(564,69822365957758154567762062),(565,1139547609419407541),(580,1121530463808782505),(582,8486511163792654278743),(585,977398780709625990),(587,9150666051479267565703),(588,842273747780231325),(593,614090803558139187331616596134),(600,1026919682631073959),(605,139104597278893),(610,1040455771018895529),(612,8634085150470546735193),(613,963872585040011353),(615,1657386792259280913),(621,69822624248208381566926986),(622,1139544862318485692),(625,8633913992245639692430),(631,11678244960),(632,1117010367815549017),(646,846820508149126327687409426454),(647,571997215260455925765106925736),(649,2515308503280075497729613917339700),(654,15089733908562725388294),(656,14499438098204019736582),(660,7158178974346951868550),(661,74962256293718160435437736),(662,14499591230488700059682),(664,14499591248083033849922),(665,1117015867253014617),(668,68915671633582329186009230),(671,1085468127255666827),(679,14020088509751939129436),(680,8486344547653704138899),(684,34760196392146838866862102),(689,76473561164692741804105885),(690,3547417),(696,788217355763310608),(701,9150427321111833264248),(702,1008923975953350745),(703,1035908187906162790),(704,581900129672843494267743715462),(708,1085468127255675049),(709,1053922586415644778),(710,68915671633577930871070874),(711,15705358563),(714,116010826260627),(718,8892389109301029232813),(719,72844938756707060769087634),(722,102266662387880),(723,842270998598467723),(724,1491104),(725,1058448728514699406),(726,1121499123901980838),(728,8523413693229692280998),(731,571996610354788220889556443309),(732,2170472872558667260139255592779855),(735,3481935),(737,1085463728604979342),(741,34760196396652087829258262),(743,3514711),(745,5132066196407620016681475903127746),(746,3416411),(749,1139513522008613021),(751,35063091983885843059892262),(756,1022417731398590602),(757,1008927827197239452),(759,824246153117778006),(764,3481959),(766,3383659),(771,98967724851368),(772,1040428282691068039),(774,3088753),(776,215),(780,58639802135330033620893830),(781,3449203),(789,1121515066753458342),(795,1085463729074856075),(796,1058448728715944075),(800,3547192),(801,1139513521471742109),(802,96768768565387),(810,136904701403248),(813,58639802162356030840946826),(815,71032915140390866084085902),(819,684627416971264024),(831,69822365953250156893880462),(832,71031291808897981134061710),(837,113643639274792352479641625),(839,824254399991963786),(848,15827824379233628250182),(852,1008925627905581208),(853,12765664862997775466522),(854,1139544860908806301),(855,139102986379445),(857,837736058056744974),(860,136905372786883),(862,430851194191650647314119983191),(864,616564265157791339876579729574),(865,1085494517749383337),(868,596756014607177867081553363110),(870,1139541013624733808),(871,207),(875,100065357152390),(877,102264380407942),(879,842269349196808334),(880,284758853980834210783664201807),(881,927821796849270862),(882,116009685147786),(884,981864992377716826),(886,34760196392146838866862106),(888,1139543212648267957),(892,9335115446473114493019),(893,1134987379708313724),(917,13577348635934461796431),(939,1139514621990125736),(944,837756952402681990),(945,3800466176732373319702),(951,36574175471422336863240214),(952,4169428084752198066198),(955,1053937976423866443),(957,1058448728581857422),(958,1121524965713928361),(970,1117015867252736089),(986,1026942225639629000),(987,1026942225236975816),(1001,132506990485680),(1003,3383655),(1006,34760011924705551143452694),(1007,129207650050144),(1009,102816283992218),(1011,4464634536726706651192),(1015,36573843430029008950460454),(1016,76473450479740094625972418),(1018,100617260703894),(1019,12618036865563303231567),(1024,1058448728514674830),(1033,139104596893867),(1039,963850593868234838),(1047,3579078226249221644314),(1050,1040432131049119914),(1051,3383667),(1053,3449175),(1054,3383639),(1056,26599578134329822517215302),(1057,1040432131183337622),(1058,1117015867252981849),(1061,3416445),(1063,95667310641286),(1069,842260551895662682),(1070,1058448728581857446),(1072,8523413693231168536710),(1075,3383631),(1077,2842967),(1080,2941271),(1083,1044962120432017583),(1084,1040432130981970062),(1085,15503745190),(1087,9187505488733100589209),(1090,614091105974070521880817033383),(1091,16711983288),(1092,842274297670262931),(1093,132505715417264),(1094,3481969),(1096,1053944579802652841),(1097,129206173802669),(1098,132506721845357),(1101,102816753819802),(1105,3416435),(1113,1139547610493149365),(1116,1139543212648317098),(1118,3481963),(1122,1117010367547113561),(1123,1139547609687875765),(1125,927837187260162065),(1131,13872496542762007986201),(1133,842273746773524627),(1136,8486326530506415587462),(1142,1121523315305275561),(1144,103367400792108542938767439),(1146,74959009283906837427200087),(1149,68915560944106289157628051),(1155,986391685037965471),(1160,1121528813870252208),(1162,3579064714900986707990),(1166,1139539913509036205),(1168,3579064711052628934726),(1172,96768768655499),(1175,1585333595798208537),(1178,101716571013289),(1180,1630397080533745738),(1184,1121523315305160857),(1187,508963939007791121),(1189,12618090910408166268998),(1193,1139547609687883957),(1200,6973711533054597242971),(1204,1058448728716075162),(1206,34760233285634986286137366),(1208,128104850071694),(1210,102816485294234),(1214,36574175471422335722242073),(1218,1085463729074946190),(1219,981904030141407378),(1222,129207985979598),(1227,103366643761299),(1231,6899906535768877908119),(1232,873796744135131270),(1234,1040432681274695830),(1235,7158124910807975280774),(1237,76473561110659443088392348),(1242,963870386017198219),(1243,7158165463547197513866),(1248,837768498281513106),(1249,8412526042313250930856),(1261,58639691477383589835980938),(1263,58639654547857848767987850),(1266,13355924648408021327914),(1273,124806650757288),(1274,8412557571359201657000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1872410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x47423e84850819 0x10cc32a80f9118e 0xfcc06685e10612 0x108422d809107da) (w 0x840878725084e 0x24644384250836 0x2440d3838f0021 0x106c010810f0842)) (q (w 0x106c010810f0e52 0x8408784210e4e 0x149408b40918836 0xea42a289410022) (w 0x8408784210122 0xb4a048c1110836 0xf2a05fc0bf0446 0x4a406f80e105c6))) (q (q (w 0x8c429380c50242 0x58c20d842502ce 0x8cc1c489aa819b 0x157c20d84210bb6) (w 0x40414a40e184f2 0x84087813081f3 0x20c0bc41178836 0x38410486d702fe)) (q (w 0x45c13c80cd0aba 0x2fc048810f01f2 0x1094213841b0042 0x5fc2cf40838446) (w 0x160028009000e 0x1f8c1c3809301bd 0xd3c0958125025a 0x69c0f582cb130a)))) (q (q (q (w 0x20c00288610962 0x2fc08782230386 0x1094213841b0042 0x269c0bf8800800b) (w 0x111c4ba812b020e 0x142ce813b036a 0x109c2128421017e 0x106c010810f01f2)) (q (w 0x5fc4008222800b 0x7f2041c071092e 0x19c09281cd0336 0x840da880103c2) (w 0x49419f40bf8836 0x12c444986df05fe 0x9d404980bf02e6 0x41c05a899712ea))) (q (q (w 0x26340da82d102a6 0x8421384250842 0x93400940bf8836 0x5cc0c1814d016a) (w 0x20c05f82230946 0x109c22d8091000a 0x8408780f9084a 0x1606d808b0836)) (q (w 0x1406d810f0e39 0x1620d802101a2 0x269c43081b70445 0x114c0e1408390f6) (w 0x1ae40c482b28117 0x50c2d440918796 0x92a05ac41b000a 0x244412b82df0072))))) (q (q (q (q (w 0xe6476839908fa 0x20d431581d10205 0x1e54476857d02fa 0x22c0eb40bf8116) (w 0x1242058776819b 0x1c241fa835d0d7a 0x1c2c3348691011a 0x109406686070dfe)) (q (w 0x14210841b084e 0x68c04640d18222 0x23b4068846b04ae 0x88403a40db8842) (w 0x5f40d188351252 0x80c35e80c480eb 0x1bfc385808d0e12 0x116c068818300ea))) (q (q (w 0x122062c41b0842 0x2ac1ae85e502aa 0x1c34219833d07ea 0x1a4438c87090da2) (w 0xdaa024c70b0cd2 0x1f7c02c8877056a 0x20d406c81e5033e 0x3140bb80490346)) (q (w 0x1421084d3068a 0x1d3a055c1110836 0x1d44e1809706b6 0x36443d81d1036a) (w 0x10840be81a3106a 0x31621284270116 0x31438583430091 0x1420d84210156)))) (q (q (q (w 0x5406640498222 0x193c325864700ea 0x2d405f80db0092 0x1094213841b000a) (w 0xa141738046802b 0x67c0ef809310ee 0x1fd405e82230942 0x4ac18180751386)) (q (w 0x744123833300e2 0x20d449481e510f6 0x22c210817d0346 0x11e0028425084e) (w 0x152411580cd0e0d 0x1e4426784710a82 0x1de432988ed0072 0xe402387068073))) (q (q (w 0xd0c21885e7111a 0x1e1c329877907ea 0x2d400a869b0f0a 0x106c21384250842) (w 0x68c0ef80cc802b 0x10943a084990e0e 0x1d201cc015084e 0x10940be80cd10f6)) (q (w 0x232c3234047884e 0x109c19a86c3008e 0x94420187e68093 0x1c2438c80ed04fe) (w 0x1d637f8669011a 0x142108425018a 0x134c024841b021a 0xd7419380248093)))))) (q (q (q (q (q (w 0x16443b8301056a 0x128c43d819f0666 0x20d449481e5008e 0x109c212817d0346) (w 0x1784433883700ea 0x109402480f70866 0x4340028421084e 0x1e40f240258836)) (q (w 0x106c012870b02fa 0x11ac0e586f8804b 0x1c2c37f80ed0c86 0x23b4023808d0e12) (w 0x109401c80bf004a 0x106c0028421084e 0x11a200ac015021a 0x1c7402a81250246))) (q (q (w 0x5437e8015004b 0xcd448880f6802b 0x12602f80148073 0x222c48882df0121) (w 0x68c12d804680ab 0x5dc20584b0808f 0xf7c459846d0446 0x1af44a382b508e2)) (q (w 0x1c2432387151296 0x11c21086ff011a 0x20f4024808b00aa 0xe41d484330bc2) (w 0x142128015079e 0x11c38384270836 0x109400a8005079e 0x11c385841b0092)))) (q (q (q (w 0x109400a83cf0092 0x1b200ac41b000a 0x10fc0da830f0bde 0x5f400780d90f2e) (w 0x1c943c287410e0e 0x1094213808b0842 0x17a41584039802a 0x1582023c427018e)) (q (w 0x7341c180270622 0x71415c887905b6 0x66402388430442 0x5f421f887b136e) (w 0x109c045842101b2 0x562013c015084a 0x2bc0c881f701d2 0x191c35e8343067a))) (q (q (w 0x19a4385808d0e12 0x9c0fc857d0dfe 0x106c00284250842 0x9e01c8111002a) (w 0x204251831d03f9 0x19fc0f386df0446 0x494090812302b6 0x1c7400887270b52)) (q (w 0x108400a80270dfa 0xda00ac427084a 0x7540f880ff01ea 0x9432f81210266) (w 0x108438e80110b52 0x1421284270116 0x9e00a813d00ce 0x21c02b82a705f1))))) (q (q (q (q (w 0x18240f281c9006a 0xae111802a806f 0x25d40ec81b510f6 0x22c01b81d50e3a) (w 0x5409e8067084e 0x9c4da81290246 0xaa01bc005084a 0x5403384270236)) (q (w 0xdc013871d10f6 0x1094213808b03aa 0x1c72015c01500ce 0x75401581d912ea) (w 0x5403384270116 0xae21280270252 0x4f408180950e39 0x33c01b84270116))) (q (q (w 0x78c09186090392 0x9c00a80670056 0x9e37e8005084a 0x96c12b80730a1d) (w 0xc041402b8116 0x22c005802b13b6 0x1094213836310f6 0x19c013817d03ce)) (q (w 0x277c075400b802a 0x14ac11181b7136e 0x170c0f381690016 0x19c09e887b06c6) (w 0x1094213808b02fa 0x3b2005c027002a 0x1be438983410036 0x3a41f0840b0e2a)))) (q (q (q (w 0x44437f801500f6 0x1af43688701011a 0x15f417484210e12 0x14005870b084a) (w 0xe1434740158836 0xac2d6802902ee 0x1094213808b002a 0x108404680270dfe)) (q (w 0x46435640158016 0xfb40d8869102be 0x1a3c2e58559070a 0x1c2404680af0246) (w 0x1a8430f401b8842 0x11b40ff84f3056a 0x6ec0cf87f50876 0xa444d860702ee))) (q (q (w 0x1af400a81590036 0x1c2c046870906ba 0x2c2be82e90dfe 0x106c0458005004e) (w 0x162108425084e 0x2e178807710c1 0x1aac2c582eb0dc5 0x5607380fd10b6)) (q (w 0x1f0415780fb0ab9 0x11640b0879d001e 0x7c20d842108ae 0xaa41bf81fa8037) (w 0x9e04c839b06d2 0x1a006c01b0019 0x6c2e940078036 0xde00d87f08057))))))) (q (q (q (q (q (q (w 0x1ed201cc01b10fd 0x6c3db40478036 0x15600d89f48093 0x221202bc01b11f5) (w 0x6c0ba405f8036 0xa600d802880db 0x18203ac01b0a71 0x6c0b440618036)) (q (w 0x1e600d838480ef 0x12c203dc01b0225 0x6c36440838036 0x22e00d858c810f) (w 0xe92048c01b0635 0x6c02640938036 0x25600d8316809b 0x49a04cc01b0649))) (q (q (w 0x6c08540ab8036 0x246048858e8037 0xa205ac1ef03c9 0x210c0de81bf0452) (w 0x196a014c1f502c6 0x19bc03480bb0186 0x1c0439d828b0762 0x12743b440bd8e3e)) (q (w 0x22f416581a5036a 0xd0c2e6876d0c9a 0x2f4420839101c6 0x1cec38084250eb2) (w 0xa4c147828d0222 0x9bc00f875f0522 0x2d60b980b4817b 0x38a011c0230e9d)))) (q (q (q (w 0x25d403b40bf856a 0x1de0da85ab0dbe 0x1c409581c10299 0x4ec3bd885d036a) (w 0x3360b78444818b 0x37c2ae80a90509 0x4b409284bf02ae 0xb1401c80c5005e)) (q (w 0x6840ce819712e2 0x8f40b283c906be 0xbf403f8011074e 0x109c0ae815f0c22) (w 0xbe1308021019a 0x9ec0ce80910111 0x8f40b283c306be 0xe61308611074e))) (q (q (w 0xe413080cd0021 0x9bc00f8021005e 0x5dc360846c8043 0x592017c48504b6) (w 0x1bf201cc3230efa 0xcac2148355027a 0xf341c0802b0912 0xe9c354846d02e2)) (q (w 0x67c12d823d06be 0x8413780390326 0xa041ac402b8c22 0xac2c7407f8c22) (w 0x1bf2015c3a700fe 0x103c250825b126a 0x2261d3807f0056 0x22419681e10039))))) (q (q (q (q (w 0xaa41bd840f0942 0xdc04c834700fe 0x8413786a90056 0xe9c11e835f0c22) (w 0x1bf406e871c803b 0xf34170816504b6 0x18441d3802b003a 0x4400ec26f0042)) (q (w 0xc5431c858e8043 0x25c13b83ab041e 0x96c00e8611003e 0x1b3c017401d8042) (w 0x760108611003a 0x2f41f883ef0a25 0x8e01187148043 0x852015c7710e89))) (q (q (w 0x42449081ab0982 0x1d0c3a283410996 0x1bfc26984210836 0x10943a082bb00d2) (w 0x16e2017c111003e 0x1d1412a874d0996 0x108420d87430b3a 0x1d0400f8111063e)) (q (w 0xcd429d85630dfe 0x131c3e984e709ca 0x1bfc017874f03d6 0x1a400f84250e7a) (w 0xa9403584e2805f 0x5f4002805b076a 0x7c088831f0b6e 0xf9203fc71d0dfe)))) (q (q (q (w 0x2542c782e1008e 0xdc40b282ed1026 0x12ea023c23d023e 0x7fc282831303a6) (w 0x1d3413684190bbe 0x9241ae816b123a 0x106c3a1804705ba 0x1bfc00f81110842)) (q (w 0x1d2c38e87410e7a 0x1fc3a5802f00fe 0xbe00f84250b4a 0x1174230834904d9) (w 0x1fdc15d85cd0bf2 0x9a4002835d0e96 0x276c2108743130e 0x95c02b84710752))) (q (q (w 0xbc0b188b308d6 0x1d0439e86ff0222 0xbe38e801f084a 0x12e42e181f100bd) (w 0xd94175874f0e9a 0x1c740888695105e 0x7c37f80670e8a 0x1a41108264808f)) (q (w 0x5ec4ed8057848a 0x11c3b080f101de 0x1cf437f80e70252 0xbc20d85330e86) (w 0x1c742128115012e 0x10401a4047803e 0xac3a782cb03e2 0x2bc06380bb13be)))))) (q (q (q (q (q (w 0x192c0338047025e 0x1d4c39e86ff0d66 0x25c017841b0a66 0x10943a082bb022a) (w 0xd6088801f0e3a 0x24bc29a821b0041 0xdb42f086291382 0x108c3a7883d0676)) (q (w 0x2ec01583950cda 0x1d1c37f80af0182 0x1d143a98743001e 0x25c017841b0a66) (w 0x1d043a582bb022a 0x44400f871d084a 0x90411484dc8043 0x81c17a81f50b1e))) (q (q (w 0x1bfc38e836d0b4a 0x8408a8097005e 0x1abc04e837c8057 0x81c0fa82410416) (w 0xc4c13282408083 0xe0c0844047803e 0xb5c4ed804b0c8a 0x1042d280470422)) (q (w 0x164010812f0056 0x4443a582bb006a 0x1d0c3a0873d0dfe 0x25c017841b0a66) (w 0x7c38e8425022a 0x138c09682428043 0x1bfc38e801f05ae 0x157c1be820a8057)))) (q (q (q (w 0x169410381f50782 0x5f402d83b50056 0x1c7421286ff0042 0x45404b802f003e) (w 0x2794284807c8043 0x9b406986e108ba 0x17e415d86d90e9a 0xd743fb85cd117a)) (q (w 0xae05e874b0222 0x1caa01ac30b0de1 0x4443fb85cd111a 0x86c01a802a8083) (w 0x1043a7836d0b4a 0x1fdc41e85e10272 0x141ae82490e96 0x106c3a285330042))) (q (q (w 0x1d0c04b802f0ea6 0xc7c2128741022a 0x8637f801f0222 0x10bc1a183c504a9) (w 0x178413787450866 0x4441e988f1107a 0xae3a58021003e 0x1d0a017c6410ba1)) (q (w 0x183426740358842 0x1d4c21184730a6e 0xac01a40418222 0x14c299402b803e) (w 0xcc1214035803e 0x132c189825d0176 0x45404b826f0e8a 0x1d0401583a9006a))))) (q (q (q (q (w 0x8438e801f0c22 0xfb405680228057 0x24c0c684710b3e 0x1bfc088836108d6) (w 0x1c7400f83b50e7a 0x16d42a782f28067 0x212c28e829d07f2 0x23c00c8195007e)) (q (w 0x1d8c2f085e3007a 0xd9405c830901c6 0x2f408882bb0682 0x7c12e8444806b) (w 0x1d042658034807b 0x25c1e987550db2 0xfe2108096806b 0x7a019c01f0066))) (q (q (w 0x26c2d24047807e 0x1cf437f859f006e 0xde38e801f076a 0x169402c881303cd) (w 0xdc01183bb06ca 0x1aa415d8047047a 0xf437f81110e82 0x1d1401983a90e3a)) (q (w 0xce308874b0056 0x169431b832d007d 0x9dc4ed824103ea 0x1bfc38e802b0e7a) (w 0x8400f8123003e 0xe742f58048806f 0x163c0c380e50842 0x11c2d28297023e)))) (q (q (q (w 0xcc01b8257046a 0xce38e802b003e 0xe7c23986cd0b1d 0x1a413287ef05ea) (w 0xac3a5871d048e 0xa0c07140378ea6 0x6a4011810903c6 0x9040fa85a506da)) (q (w 0xaec01b827713b6 0x1d042998743012e 0x184421081250246 0x1bfc00f811102d6) (w 0xac3a580210e7a 0xae01987450e3a 0xac09180570485 0x1c74010801f0066))) (q (q (w 0xbe01783948057 0xae00f841b0055 0x48c2d2802910f1 0x184403f805b024a) (w 0xac010871d003e 0xac00f80050dfe 0xad448a82d88043 0x1d04278846d068a)) (q (w 0x10c0ce80af0046 0x1ec4d2810f0156 0x57c08880d91122 0x192c38e816f02ba) (w 0x8437f801f027a 0xef400282188053 0x7c014843f136e 0x1bfc010816f0e7a)))))))) (q (q (q (q (q (q (q (w 0x8942a3402b8e3a 0x1bc021802d0926 0x96c242813f0672 0x44418f802b063a) (w 0x8437f871d003e 0x10fc018803e8057 0x7c12d8339136e 0x1c74010816f0e7a)) (q (w 0x1dbc011402d8dfe 0x14fc211874109e2 0x26dc05780bb0192 0x5bc39e801f0486) (w 0x1d4c37f871d0042 0x1d0a019c74b0063 0x18443a0835d022a 0x14fc21a814e806f))) (q (q (w 0x5bc39e801f0b12 0x11e37f871d0042 0x104057857107fd 0xed402380230ede) (w 0x6642788741006e 0xcc12382590c22 0xac3a5802d0ea6 0x1c74010816f003e)) (q (w 0xed436d402b8dfe 0x6640f280711252 0x7c38e802102de 0x16fc1ee40338dfe) (w 0x11b418082b50c3a 0x192c020874b0016 0x1c403380330666 0x24d40f2892900b2)))) (q (q (q (w 0x18440cc819f09e2 0x7c088825b04b2 0x1bfc010816f0e7a 0x151a005c71d0046) (w 0x89423680290926 0x31c262819d00b6 0x1bc0d18043066e 0x7c088831f134a)) (q (w 0x1bfc38e802102de 0x1d2c01680308053 0xac00580298052 0xa41ad803e8057) (w 0x8437f801f0056 0xccc04f82448053 0x162429f81ef008e 0x840b7873d003e))) (q (q (w 0xae01486ff0e3a 0xd5c015800b0061 0x1054013402d8052 0xe401a40278192) (w 0x32421f80270e8a 0xf419c8243136e 0x1cf400f874b005a 0x8c37f802102de)) (q (w 0xd5c015800b0e3a 0x8b42d840278052 0x9c0378043066e 0xa41ab802b0016) (w 0x1c7437f802102de 0x1084046400b803e 0xb34037817700f2 0xa642ca84db041e))))) (q (q (q (q (w 0x7c002801f0016 0x9e002801e8043 0x8bc4cf81ad0105 0x5dc42783790202) (w 0x9dc14d824100de 0x9c161820f059a 0x86005801f0042 0x1104385857d0171)) (q (w 0x6e445c80230836 0x1c241ae84190e26 0x1c443088707022a 0x7c00582490222) (w 0xc01088e103fe 0x9c08a808c804f 0xe5420d857c804f 0x10f423185fb0b9e))) (q (q (w 0x2ec11d86390e26 0x2c00f8027015e 0x1c4430887070576 0x9e0b581110042) (w 0xd7420c82010e25 0x7fc08a808d0e12 0x1a3c427824100da 0x7c088816b004e)) (q (w 0x1c4430887070016 0x22e2013c0210492 0x108438440298372 0xa438983a10057) (w 0x228c314868b0e36 0x8c1ca85c9107a 0x19a402e82510766 0x1c6405780bb03fe)))) (q (q (q (w 0x16b412189b7047e 0x2c00f8249004e 0x184438382bb0e06 0x9e08880210e22) (w 0x213c0808421009d 0x84005801f0536 0x1c2445e89e48053 0x9c014402d8b9a)) (q (w 0x9c0608550804f 0x9e010800b003e 0x108420c835d0eb9 0x5ac0ff820f0b16) (w 0x243ad87670276 0x30c32d82430482 0x222430880210222 0x2600f800b004e))) (q (q (w 0x1d7423188710581 0x94c21082bb087a 0x17bc2bf89db0b16 0x2bc44481110dca) (w 0x163c0b5801f018e 0x8ec005802712d2 0x2c2d380210012 0xa6004823b004e)) (q (w 0xaec1ae80a10ed5 0x15fc4ed82d104a6 0x216c2f486e50bde 0xa40738101020a) (w 0x84088831f02d6 0x31c00580271112 0x8a014c01f0012 0x32c2bf808700ba)))))) (q (q (q (q (q (w 0x404135857b0bde 0x2bc01388890042 0x16b400f8009018e 0xc6014823f0016) (w 0x108421e896d0eb9 0x15fc2c088f50ed6 0x9c44489a10bde 0x2405d80c7015e)) (q (w 0xb3412485ad003e 0x8fc0ff80210016 0xc405980310052 0x2600f80270016) (w 0xeac160886b0029 0x2142f4885b1002 0xc7c05780c70472 0x40400484250222))) (q (q (w 0x8600f800b020a 0x6401d80b10001 0x27941cb83a109da 0x22f441d861b0652) (w 0x10f42ec85d70b7e 0x162c00a835d05d6 0xc7c42d81450cce 0x7c00580fd0202)) (q (w 0x605e81110576 0xca4276803b0745 0xbac21e89e50742 0x2f41ae81110576) (w 0x109413784c8802b 0x660048069003e 0x16fc45e861b0029 0x1aac0a385d90bae)))) (q (q (q (w 0x44415d82eb0142 0x106c3d5401586ba 0x1a9400c86ed004f 0x5c07980e7002a) (w 0x116c12482d10002 0x2c00f81050202 0x240348111063e 0x1a941fa8026802b)) (q (w 0x17541ed83d705d6 0xd7400a82c10b92 0x92416880f301ce 0x7c082810108b6) (w 0x56088831f0016 0xc1c02284b30619 0x14c4296805105de 0xb3c0b685910a42))) (q (q (w 0x63c05280a70146 0x35c06a846308ba 0x15942df85f9117a 0x14342e885cd1076) (w 0x10f408882bb08b6 0x106c3cc4019817a 0x2403486770762 0x9e005801f020a)) (q (w 0xa600482470511 0xbbc194803b0939 0x62c0b685910a42 0x1f5c2fe846308ba) (w 0x2c4014859b10ce 0x1e8421e80270032 0x1b9c3cd869d0cee 0xb440008017002a))))) (q (q (q (q (w 0x1a4123831f0492 0x3cc08281010012 0xaec22d801f0016 0x2da000c0bd0222) (w 0x2c0108001041e 0x8c1d9897c8003 0x27cc03980630e32 0x5ac0c9858f0426)) (q (w 0x7c21282670756 0x19a408882bb08b6 0x2c046800900d2 0x7c37684ee802b) (w 0x1094137857c802f 0x5c0048069003e 0x1a3c3848691002a 0x41408080e70002))) (q (q (w 0x600f800b01e6 0x400f80050e21 0xbac41787a8802b 0x1f0c3cf86a304de) (w 0x31c038868103d2 0x3cc08280e70222 0x15fa00bc01f0016 0x2c07e8101000a)) (q (w 0x9bc2464019803e 0x31c038801703d2 0x2c00f80150032 0x56000800900d2) (w 0x99c05b81810e21 0x83c1d581530bd2 0x4042128001002a 0x7c00580fd020a)))) (q (q (q (w 0x157c03289e48003 0x79c13c822b034a 0x10f4005811100ea 0x99c3cb878f0f1a) (w 0x5ec007868103d2 0x207c2f7878500e2 0x41407e80010e0e 0x109400580e70202)) (q (w 0x52a000c009003e 0x7c00180c71136 0xe00080090016 0x4c00ac8db103d) (w 0x1c1c001800b0186 0x186200bc01f084a 0x2c00b80c1046e 0x1c1c001875b0002))) (q (q (w 0x5e00f8009084a 0x5c03585ef0029 0x109400587070006 0x413a4015803e) (w 0x1d6c00b806b0a52 0x109438380030016 0x77400a4019803e 0x109438380170032)) (q (w 0xed41b94015803e 0x2c0d98003003e 0x1ba41758184802f 0x15fc21e82bb0842) (w 0x5400f81110b16 0x30446d4019834a 0x7c02c80050032 0x2c0da81b30006))))))) (q (q (q (q (q (q (w 0x226c0054017802e 0x5c03a80010012 0xba00bc0090016 0x2bc0068393056a) (w 0x91c00283751136 0x2400a8001003e 0xe2a00cc00b035a 0x14dc1ba86290fae)) (q (w 0x44402e8473015e 0x400482470016 0xb2010c0150766 0xdd408a82a3087a) (w 0x40058111063e 0xaa013c711002a 0x141415f843d13ca 0x20f445e862911ae))) (q (q (w 0x9c05783950b9a 0x64388858f0576 0x91c00f81110766 0x1a433481a5002a) (w 0x2c0dc87130012 0x95c0064019802e 0x6b400c871904b6 0x3600b80090016)) (q (w 0x9c011804d0e25 0x15f438882490172 0x106c002835d0e16 0x45444d808d0e12) (w 0xc7c006868f06ea 0x7c212800b0222 0x54000800900d2 0x14da006c017034a)))) (q (q (q (w 0x20f4011862908e6 0xc7c04682a30696 0x5400482470222 0x1c641d984210e22) (w 0x181c1f3825b0332 0x1a4334834d003e 0x9d411b889b002a 0x240058001001a)) (q (w 0x341a682490812 0x23200bc0010016 0x7c210827304fa 0x1b8200cc0010016) (w 0x8c08a8709112a 0x66438c83b30042 0x6430383e704b6 0x5408882450406))) (q (q (w 0x2c000800d069a 0x1c4400480690cd2 0x2a00ac0170e26 0x1400a401784ea) (w 0xd3400f8017046e 0x2c0048001001a 0x1dd412d8054802b 0x15fc37d802104fa)) (q (w 0x4ec3b58005001e 0x8c29486670dd2 0x9cc10680870186 0x24034801f04ea) (w 0x4005800d069a 0x3608a80150006 0x8d400f800302a1 0x2c004800d0472))))) (q (q (q (q (w 0x1d5c13840038002 0x8d40c980010016 0x3e0018009001a 0x23448381c70115) (w 0x8d40018017001e 0x7c0048001001a 0x3dc48a40018016 0xeb409b8729108a)) (q (w 0x16a2001c05d0cd6 0x26000801f0246 0x16a418f80030e65 0x109439282bb0e6e) (w 0xe0888001003e 0x76c0f8801b09d1 0x1d8c2c78649066a 0x1ca442280770292))) (q (q (w 0xdb420d81250242 0x16a4088872f0006 0x7c37e84250e4a 0x2c00081150022) (w 0x18412781f2801b 0x4437e812104de 0x42d4800b022a 0x2fc236400f803e)) (q (w 0x3c0f789710e66 0x94398867f05d6 0x56c3948845024a 0x16a4088800d04de) (w 0x1c9c00f86fd084a 0x240058001022a 0x45400e800e8013 0xc62004c009001b)))) (q (q (q (w 0x258445e89531272 0xbac3ee85cd07da 0xc1439882bb0582 0x1439480770e5e) (w 0x44420d81250242 0x1bf421287250b52 0x4540088727003e 0x56004800b0002)) (q (w 0xc0ff808104e9 0x1dc397830512da 0x4940908005108a 0x109439285a90836) (w 0x44393801f0dfa 0x240058001022a 0xeb44224003802a 0x7c0008425118a))) (q (q (w 0x76c0a080068013 0xb2c2e180810026 0x248439983430c92 0x1cbc2c782bb01c6) (w 0xc05784250e4a 0x1b7c20d87290012 0x49403b873105d6 0x1bf400f85a90242)) (q (w 0x1c9c088800b0022 0x2482003c001022a 0x2d423680f7056a 0x9433f897103da) (w 0xbac0038005001e 0x48439480770e62 0xc7c004841b024a 0x7c37e85a90222)))))) (q (q (q (w 0x2c00081150e4e 0x1582001c003015e 0xb2425583ed12c2 0x1cbc17586e10576) (w 0x1ca403b80050e62 0x106c0928121001a 0x109439285a90222 0x44393801f0dfa)) (q (w 0xc0058001022a 0x97c00d8548800b 0x1b7c1d8866b00d2 0x106c09281210e52) (w 0x4400180050752 0x16a42128725022a 0x7c00580010dfa 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h24 h30 h31 h32 h55 h59 h61 h111
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u95 := (R u31 Z1553 31)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1256 u27 27) u29 29),Z2361,Z3806⟩,⟨Z397,Z1545,Z2680,Z3935⟩,⟨Z658,Z1904,(R Z2963 u125 125),(R Z4020 u23 23)⟩,⟨Z963,(R u98 Z2154 98),Z3445,Z4110⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1316 82),(R u127 (R u111 Z2424 111) 127),Z3841⟩,⟨Z455,(R u98 Z1730 98),Z2733,Z3954⟩,⟨(R u111 Z754 111),Z1959,Z3001,(R Z4037 u27 27)⟩,⟨(R u82 Z1012 82),Z2205,Z3618,Z4128⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1390 u95 95) u123 123),Z2513,Z3881⟩,⟨Z550,Z1779,Z2788,(R Z3973 u15 15)⟩,⟨(R Z828 u96 96),Z2019,(R (R Z3118 u123 123) u128 128),(R Z4054 u29 29)⟩,⟨Z1074,Z2261,Z3686,Z4152⟩⟩,⟨⟨Z329,Z1440,(R (R Z2619 u55 55) u59 59),Z3918⟩,⟨Z614,(R u98 Z1839 98),Z2901,Z3992⟩,⟨(R u82 Z909 82),Z2083,(R (R Z3227 u125 125) u128 128),Z4086⟩,⟨(R (R Z1177 u95 95) u119 119),(R u111 Z2306 111),Z3758,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1267,Z2369,Z3826⟩,⟨Z406,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u30 30) 32) u64 64),Z2691,Z3939⟩,⟨Z664,(R u34 Z1916 34),Z2968,(R Z4024 u23 23)⟩,⟨(R u18 Z972 18),(R u98 Z2161 98),Z3488,Z4116⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1325 82),(R u111 Z2430 111),Z3858⟩,⟨Z486,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨(R u111 Z763 111),(R (R Z1984 u47 47) u55 55),Z3015,(R Z4041 u27 27)⟩,⟨Z1052,Z2223,Z3633,Z4135⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1406 32),Z2539,(R Z3901 u27 27)⟩,⟨Z557,Z1795,Z2795,(R Z3977 u15 15)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2028,(R (R Z3122 u123 123) u128 128),(R Z4058 u29 29)⟩,⟨(R u82 Z1108 82),Z2269,Z3718,Z4159⟩⟩,⟨⟨Z336,Z1481,(R Z2643 u119 119),(R Z3922 u23 23)⟩,⟨Z625,Z1854,(R (R Z2910 u119 119) u128 128),Z3998⟩,⟨(R u82 (R Z916 u66 66) 82),Z2102,Z3321,Z4093⟩,⟨Z1211,(R u111 Z2317 111),Z3762,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1277,Z2376,Z3830⟩,⟨(R u1 Z424 1),(R u34 (R u1 Z1668 1) 34),Z2697,(R Z3943 u23 23)⟩,⟨(R (R Z695 u16 16) u30 30),(R u98 Z1936 98),Z2984,(R Z4028 u23 23)⟩,⟨(R u82 Z997 82),(R (R Z2191 u47 47) u59 59),Z3500,Z4120⟩⟩,⟨⟨Z159,(R u82 Z1334 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3866⟩,⟨Z516,(R u98 Z1742 98),Z2762,(R (R Z3964 u15 15) u27 27)⟩,⟨Z804,(R u111 Z2002 111),(R (R Z3092 u59 59) u64 64),(R Z4045 u27 27)⟩,⟨Z1059,Z2230,Z3652,Z4139⟩⟩,⟨⟨Z255,(R u32 Z1413 32),(R u34 (R u18 Z2561 18) 34),Z3906⟩,⟨Z565,Z1824,Z2805,(R Z3981 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2054,(R (R (R Z3199 u30 30) u61 61) u64 64),(R Z4062 u29 29)⟩,⟨(R u82 Z1115 82),Z2274,Z3724,Z4166⟩⟩,⟨⟨Z343,(R (R Z1496 u95 95) u125 125),Z2647,Z3927⟩,⟨Z646,Z1874,(R (R Z2935 u59 59) u61 61),Z4006⟩,⟨Z949,Z2112,Z3328,Z4097⟩,⟨Z1218,Z2331,Z3773,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1286,(R u127 (R u111 Z2416 111) 127),Z3835⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1694 65) 98),(R (R Z2722 u55 55) u61 61),Z3948⟩,⟨Z720,(R u98 Z1944 98),Z2994,(R Z4032 u23 23)⟩,⟨(R u82 Z1007 82),(R u111 Z2197 111),Z3613,Z4124⟩⟩,⟨⟨(R u1 Z205 1),Z1375,Z2474,Z3875⟩,⟨Z543,Z1752,Z2781,(R Z3969 u15 15)⟩,⟨Z810,Z2014,Z3111,(R Z4049 u27 27)⟩,⟨Z1069,Z2252,Z3680,Z4146⟩⟩,⟨⟨Z300,Z1428,(R u98 (R u82 Z2587 82) 98),Z3914⟩,⟨Z598,(R u98 Z1829 98),(R (R (R Z2883 u24 24) u55 55) u64 64),(R Z3985 u29 29)⟩,⟨(R u82 Z902 82),Z2065,Z3221,Z4081⟩,⟨Z1156,(R (R Z2300 u47 47) u61 61),Z3738,Z1156⟩⟩,⟨⟨Z348,Z1533,Z2655,Z3931⟩,⟨Z652,Z1892,(R (R Z2959 u123 123) u125 125),Z4014⟩,⟨Z953,Z2140,Z3341,Z4103⟩,⟨(R Z1232 u96 96),Z2341,Z3789,(R Z1232 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1262,Z2363,Z3808⟩,⟨Z400,Z1546,Z2681,Z3936⟩,⟨Z659,Z1905,(R (R Z2964 u123 123) u125 125),(R Z4021 u23 23)⟩,⟨Z964,(R u98 Z2157 98),Z3449,Z4113⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1319 82),(R u127 (R u111 Z2425 111) 127),Z3847⟩,⟨Z460,(R u98 Z1731 98),(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨(R u111 Z757 111),(R (R Z1979 u47 47) u55 55),Z3003,(R Z4038 u27 27)⟩,⟨Z1021,(R u111 Z2207 111),Z3619,Z4130⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),Z2525,(R Z3897 u15 15)⟩,⟨Z551,Z1791,Z2789,(R Z3974 u15 15)⟩,⟨(R Z829 u96 96),Z2020,(R (R Z3119 u123 123) u128 128),(R Z4055 u29 29)⟩,⟨(R u18 Z1083 18),Z2265,Z3706,Z4153⟩⟩,⟨⟨Z331,(R Z1441 u96 96),(R (R Z2620 u55 55) u59 59),(R Z3919 u15 15)⟩,⟨Z615,(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z3994⟩,⟨(R u82 Z910 82),Z2089,(R Z3229 u128 128),Z4089⟩,⟨(R (R Z1179 u95 95) u119 119),Z2309,Z3759,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1268,Z2371,Z3827⟩,⟨(R u1 Z417 1),Z1659,Z2693,(R Z3940 u15 15)⟩,⟨Z666,(R u34 Z1917 34),Z2972,(R Z4025 u23 23)⟩,⟨(R u18 Z974 18),(R u98 Z2163 98),Z3489,Z4117⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1329 82),Z2435,Z3859⟩,⟨(R Z509 u66 66),(R u98 Z1737 98),Z2753,(R Z3961 u15 15)⟩,⟨(R u111 Z765 111),(R u111 Z1989 111),Z3016,(R Z4042 u27 27)⟩,⟨Z1053,Z2224,Z3637,Z4136⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1407 32),(R u34 (R u18 Z2551 18) 34),(R Z3902 u29 29)⟩,⟨Z558,Z1796,Z2799,(R Z3978 u15 15)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2031,Z3177,(R Z4059 u29 29)⟩,⟨(R u82 Z1109 82),Z2270,Z3719,Z4162⟩⟩,⟨⟨Z340,Z1490,(R Z2644 u123 123),(R Z3923 u27 27)⟩,⟨Z627,Z1866,Z2912,Z4000⟩,⟨Z917,Z2106,Z3323,Z4094⟩,⟨Z1212,(R Z2327 u125 125),Z3763,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1280,Z2377,Z3831⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1669 1) 34),Z2699,(R Z3944 u27 27)⟩,⟨Z706,(R u98 Z1937 98),Z2990,(R Z4029 u23 23)⟩,⟨(R u82 Z998 82),(R (R Z2193 u47 47) u59 59),Z3553,Z4121⟩⟩,⟨⟨(R Z190 u66 66),Z1337,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3868⟩,⟨Z521,(R u98 (R Z1745 u66 66) 98),Z2763,(R (R Z3965 u15 15) u29 29)⟩,⟨Z805,(R Z2007 u119 119),(R (R Z3093 u59 59) u64 64),(R Z4046 u27 27)⟩,⟨Z1063,Z2233,Z3661,Z4140⟩⟩,⟨⟨Z261,(R Z1418 u27 27),(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨Z569,(R u98 Z1826 98),Z2859,(R Z3982 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2057,(R (R (R Z3200 u30 30) u61 61) u64 64),(R Z4063 u29 29)⟩,⟨(R u82 Z1119 82),Z2276,Z3733,(R u82 Z1119 82)⟩⟩,⟨⟨Z344,(R (R Z1497 u95 95) u125 125),Z2652,Z3928⟩,⟨Z647,Z1877,(R (R Z2938 u59 59) u61 61),Z4008⟩,⟨Z950,Z2115,Z3331,Z4098⟩,⟨Z1224,Z2332,Z3774,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1288,(R u127 (R u111 Z2418 111) 127),Z3837⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1695 65) 98),(R (R Z2724 u55 55) u61 61),Z3950⟩,⟨Z721,(R u98 Z1948 98),Z2995,(R Z4033 u23 23)⟩,⟨(R u82 Z1008 82),Z2200,Z3614,Z4125⟩⟩,⟨⟨(R u1 Z206 1),Z1381,Z2488,Z3877⟩,⟨Z544,Z1763,Z2782,(R Z3970 u15 15)⟩,⟨Z812,Z2016,Z3112,(R Z4051 u29 29)⟩,⟨Z1070,Z2255,Z3682,Z4147⟩⟩,⟨⟨Z307,Z1429,Z2594,Z3915⟩,⟨Z603,(R u98 Z1836 98),(R (R (R Z2884 u24 24) u55 55) u64 64),(R Z3986 u29 29)⟩,⟨(R u82 Z903 82),Z2070,(R (R Z3224 u125 125) u128 128),Z4082⟩,⟨Z1158,(R (R Z2302 u47 47) u61 61),Z3739,Z1158⟩⟩,⟨⟨Z353,Z1534,Z2656,Z3932⟩,⟨Z654,Z1894,(R (R Z2960 u123 123) u125 125),Z4016⟩,⟨Z960,(R u98 Z2145 98),Z3384,Z4104⟩,⟨(R Z1233 u96 96),Z2342,Z3791,(R Z1233 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1264,Z2365,Z3809⟩,⟨Z403,(R Z1547 u96 96),Z2682,Z3937⟩,⟨Z660,(R u34 Z1906 34),Z2965,(R Z4022 u23 23)⟩,⟨Z966,(R u98 Z2158 98),Z3456,Z4114⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1322 82),(R u127 (R u111 Z2427 111) 127),Z3848⟩,⟨Z471,(R u98 Z1732 98),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u111 Z759 111),(R (R Z1982 u47 47) u55 55),Z3004,(R Z4039 u27 27)⟩,⟨Z1023,(R u111 Z2214 111),Z3620,Z4132⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),Z2537,Z3899⟩,⟨Z554,Z1793,Z2793,(R Z3975 u15 15)⟩,⟨Z830,Z2021,(R (R Z3120 u123 123) u128 128),(R Z4056 u29 29)⟩,⟨(R u82 Z1103 82),Z2266,Z3710,Z4155⟩⟩,⟨⟨Z332,(R Z1446 u96 96),(R (R Z2641 u119 119) u123 123),Z3920⟩,⟨Z616,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z3996⟩,⟨(R u82 Z912 82),Z2093,Z3317,Z4090⟩,⟨(R (R Z1180 u95 95) u119 119),Z2311,Z3760,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1273,Z2374,Z3828⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1663 1) 34),Z2695,Z3941⟩,⟨Z671,Z1929,Z2977,(R Z4026 u23 23)⟩,⟨(R u18 Z985 18),Z2170,Z3495,Z4118⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1331 82),(R (R Z2456 u47 47) u64 64),Z3860⟩,⟨(R Z510 u66 66),(R u98 Z1739 98),Z2755,(R Z3962 u15 15)⟩,⟨(R u111 Z768 111),(R u111 Z1993 111),Z3017,(R Z4043 u27 27)⟩,⟨Z1057,Z2228,Z3639,Z4137⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1411 32),(R u34 (R u18 Z2557 18) 34),Z3904⟩,⟨Z560,(R u34 Z1800 34),Z2802,(R Z3979 u15 15)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2040,Z3194,(R Z4060 u29 29)⟩,⟨(R u82 Z1113 82),Z2271,Z3721,Z4164⟩⟩,⟨⟨Z341,(R Z1494 u95 95),(R (R Z2645 u119 119) u123 123),(R Z3924 u29 29)⟩,⟨(R (R Z639 u15 15) u29 29),Z1867,(R (R Z2933 u59 59) u61 61),Z4003⟩,⟨(R (R Z938 u23 23) u27 27),Z2109,Z3325,Z4095⟩,⟨Z1214,Z2329,Z3764,Z1214⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1282,(R u127 (R u111 Z2411 111) 127),Z3832⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1689 65) 98),Z2700,(R Z3945 u29 29)⟩,⟨Z718,(R u98 Z1942 98),Z2991,(R Z4030 u23 23)⟩,⟨(R u82 Z999 82),(R (R Z2195 u47 47) u59 59),Z3559,Z4122⟩⟩,⟨⟨(R Z191 u66 66),Z1369,(R (R Z2461 u16 16) u64 64),Z3873⟩,⟨Z539,Z1746,Z2767,(R Z3967 u15 15)⟩,⟨Z807,Z2011,(R (R Z3094 u59 59) u64 64),(R Z4047 u27 27)⟩,⟨Z1064,Z2242,Z3670,Z4142⟩⟩,⟨⟨(R Z296 u66 66),Z1423,(R u98 (R u82 Z2583 82) 98),Z3909⟩,⟨(R Z588 u16 16),(R u98 Z1827 98),(R (R Z2880 u55 55) u64 64),(R Z3983 u27 27)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2059,(R (R (R Z3201 u30 30) u61 61) u64 64),(R Z4064 u29 29)⟩,⟨(R u82 Z1120 82),(R (R Z2297 u47 47) u61 61),Z3735,(R u82 Z1120 82)⟩⟩,⟨⟨Z345,(R (R Z1499 u95 95) u125 125),Z2653,Z3929⟩,⟨Z650,Z1881,Z2947,Z4010⟩,⟨Z951,Z2117,Z3335,Z4100⟩,⟨Z1227,Z2333,Z3784,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1297 18),(R u127 (R u111 Z2420 111) 127),Z3839⟩,⟨(R u65 Z450 65),(R u34 Z1723 34),(R (R Z2726 u55 55) u61 61),Z3951⟩,⟨Z722,(R u98 Z1950 98),Z2997,(R (R Z4034 u27 27) u29 29)⟩,⟨(R u82 Z1009 82),(R u111 Z2201 111),Z3616,Z4126⟩⟩,⟨⟨(R u1 Z207 1),(R Z1388 u95 95),Z2499,Z3878⟩,⟨Z546,Z1764,Z2783,(R Z3971 u15 15)⟩,⟨Z821,Z2017,Z3113,(R Z4052 u29 29)⟩,⟨Z1071,Z2257,Z3683,Z4148⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),Z1430,(R (R Z2615 u55 55) u59 59),Z3916⟩,⟨Z608,(R u98 Z1837 98),Z2897,Z3990⟩,⟨(R u82 Z906 82),Z2076,(R (R Z3225 u125 125) u128 128),Z4084⟩,⟨Z1167,(R u111 Z2303 111),Z3741,Z1167⟩⟩,⟨⟨Z384,Z1535,Z2678,Z3933⟩,⟨Z656,Z1898,(R (R Z2961 u123 123) u125 125),(R (R Z4017 u23 23) u27 27)⟩,⟨Z961,(R u98 Z2148 98),Z3390,Z4105⟩,⟨(R Z1234 u96 96),Z2345,Z3801,(R Z1234 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1265,Z2367,Z3823⟩,⟨Z404,(R Z1552 u96 96),Z2690,Z3938⟩,⟨Z663,(R u34 Z1910 34),Z2966,(R Z4023 u23 23)⟩,⟨Z967,(R u98 Z2160 98),Z3458,Z4115⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1323 82),(R u127 (R u111 Z2428 111) 127),Z3854⟩,⟨Z472,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3958⟩,⟨Z761,(R (R Z1983 u47 47) u55 55),Z3010,(R Z4040 u27 27)⟩,⟨Z1051,(R Z2220 u123 123),Z3632,Z4134⟩⟩,⟨⟨(R u65 Z233 65),Z1394,Z2538,(R Z3900 u23 23)⟩,⟨Z555,Z1794,Z2794,(R Z3976 u15 15)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2027,(R Z3121 u123 123),(R Z4057 u29 29)⟩,⟨(R u82 Z1107 82),Z2268,Z3716,Z4157⟩⟩,⟨⟨Z334,Z1478,(R (R Z2642 u119 119) u123 123),Z3921⟩,⟨Z618,Z1852,(R (R Z2909 u119 119) u128 128),Z3997⟩,⟨(R u82 Z914 82),Z2096,Z3319,Z4092⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 Z2315 111),Z3761,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1274,Z2375,Z3829⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1666 1) 34),Z2696,Z3942⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1932 98),Z2978,(R Z4027 u23 23)⟩,⟨(R u18 Z986 18),Z2185,Z3496,Z4119⟩⟩,⟨⟨Z139,(R u82 Z1332 82),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3861⟩,⟨Z512,(R u98 Z1740 98),Z2757,(R (R Z3963 u15 15) u23 23)⟩,⟨(R Z771 u95 95),(R u111 Z1999 111),Z3071,(R Z4044 u27 27)⟩,⟨Z1058,Z2229,Z3641,Z4138⟩⟩,⟨⟨Z249,(R u32 Z1412 32),(R u34 (R u18 Z2560 18) 34),Z3905⟩,⟨Z562,(R u34 Z1815 34),Z2804,(R Z3980 u15 15)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2051,(R (R Z3198 u61 61) u64 64),(R Z4061 u29 29)⟩,⟨(R u82 Z1114 82),Z2272,Z3722,Z4165⟩⟩,⟨⟨Z342,(R (R Z1495 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3926⟩,⟨Z645,Z1868,(R (R Z2934 u59 59) u61 61),Z4004⟩,⟨Z948,Z2111,Z3327,Z4096⟩,⟨Z1215,Z2330,Z3765,Z1215⟩⟩⟩,⟨⟨⟨Z88,Z1285,(R u127 (R u111 Z2414 111) 127),Z3833⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1692 65) 98),(R (R Z2721 u55 55) u61 61),Z3947⟩,⟨Z719,(R u98 Z1943 98),Z2992,(R Z4031 u23 23)⟩,⟨(R u82 Z1000 82),(R (R Z2196 u47 47) u59 59),Z3582,Z4123⟩⟩,⟨⟨Z194,Z1370,(R u111 Z2462 111),Z3874⟩,⟨Z541,Z1751,Z2768,(R Z3968 u15 15)⟩,⟨Z808,Z2013,(R (R Z3096 u59 59) u64 64),(R Z4048 u27 27)⟩,⟨Z1065,Z2243,Z3674,Z4144⟩⟩,⟨⟨(R Z298 u66 66),Z1424,(R u98 (R u82 Z2586 82) 98),Z3911⟩,⟨(R Z590 u16 16),(R u98 Z1828 98),(R (R (R Z2881 u24 24) u55 55) u64 64),(R Z3984 u27 27)⟩,⟨(R u82 Z901 82),Z2064,Z3220,Z4080⟩,⟨Z1126,(R (R Z2299 u47 47) u61 61),Z3737,Z1126⟩⟩,⟨⟨Z346,Z1532,Z2654,Z3930⟩,⟨Z651,Z1888,Z2958,Z4012⟩,⟨Z952,(R u34 Z2125 34),Z3339,Z4102⟩,⟨(R Z1229 u96 96),Z2339,Z3786,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1303 18),(R u127 (R u111 Z2422 111) 127),Z3840⟩,⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),Z2732,Z3952⟩,⟨Z723,Z1958,Z2998,(R Z4036 u27 27)⟩,⟨(R u82 Z1011 82),(R u111 Z2203 111),Z3617,Z4127⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1389 u95 95) u123 123),Z2512,Z3879⟩,⟨Z548,Z1765,Z2787,(R Z3972 u15 15)⟩,⟨(R Z827 u96 96),Z2018,Z3117,(R Z4053 u29 29)⟩,⟨Z1072,Z2259,Z3684,Z4150⟩⟩,⟨⟨Z328,Z1436,(R (R Z2616 u55 55) u59 59),Z3917⟩,⟨Z612,(R u98 Z1838 98),Z2898,Z3991⟩,⟨(R u82 Z907 82),Z2077,(R (R Z3226 u125 125) u128 128),Z4085⟩,⟨(R Z1176 u95 95),(R u111 Z2304 111),Z3756,(R Z1176 u95 95)⟩⟩,⟨⟨Z396,Z1536,Z2679,Z3934⟩,⟨Z657,Z1900,(R Z2962 u123 123),(R (R Z4018 u23 23) u29 29)⟩,⟨Z962,(R u98 Z2151 98),Z3439,Z4107⟩,⟨Z1235,Z2358,Z3803,Z1235⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
