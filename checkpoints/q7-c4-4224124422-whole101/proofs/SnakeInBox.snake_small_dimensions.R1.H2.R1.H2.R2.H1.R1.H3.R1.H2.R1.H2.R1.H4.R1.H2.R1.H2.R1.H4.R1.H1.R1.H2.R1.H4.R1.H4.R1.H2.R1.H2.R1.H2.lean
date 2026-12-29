import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2575404 : Store4 := (node (node (node (node (node (lf 90119) (lf 68723570860061) (lf 66528306159669) (lf 133051511095326)) (node (lf 50029859659787) (lf 614471) (lf 3187075) (lf 136354475212896)) (node (lf 56628540203047) (lf 14765744282) (lf 3162439) (lf 56628540203047)) (node (lf 132504104607913) (lf 136905372803303) (lf 3506553) (lf 132504104607913))) (node (node (lf 253969) (lf 1581243) (lf 13872528070710125199416) (lf 133053121708086)) (node (lf 2214846491) (lf 63227757748243) (lf 3359007) (lf 2214846491)) (node (lf 8560118009301034123400) (lf 139103322218715) (lf 3440987) (lf 8560118009301034123400)) (node (lf 7852171315) (lf 68727060930637) (lf 83572547584016) (lf 7852171315))) (node (node (lf 5570256915) (lf 11806492703664571351072) (lf 8255332411) (lf 119859653066816)) (node (lf 53328528793617) (lf 12617996332616565440534) (lf 3457327) (lf 53328528793617)) (node (lf 7315234859) (lf 106390194929471084095537232) (lf 3260771) (lf 7315234859)) (node (lf 12282388631) (lf 7449927727) (lf 100065759117336) (lf 12282388631))) (node (node (lf 118209782161559) (lf 7047159881) (lf 1139544861982818492) (lf 2064508)) (node (lf 106113677893777) (lf 66526963769369) (lf 3522875) (lf 106113677893777)) (node (lf 35737416622125) (lf 13208364209916567371814) (lf 3285391) (lf 35737416622125)) (node (lf 33539064487979) (lf 132506990739664) (lf 119857237147676) (lf 33539064487979)))) (node (node (node (lf 581639) (lf 68723839311917) (lf 13724936101522781667380) (lf 126455514972206)) (node (lf 85232590831888008332066826) (lf 6510223437) (lf 3293443) (lf 136354877866086)) (node (lf 10847144907794660253702) (lf 53332555817037) (lf 3408207) (lf 10847144907794660253702)) (node (lf 63225610018867) (lf 136355549880488) (lf 3391869) (lf 63225610018867))) (node (node (lf 385035) (lf 1532087) (lf 136905641238713) (lf 1523770)) (node (lf 88521357615255) (lf 6241820755) (lf 3178789) (lf 88521357615255)) (node (lf 58827831877675) (lf 138553499295962) (lf 3244381) (lf 58827831877675)) (node (lf 12685058227) (lf 13429788193594314162220) (lf 102264245534736) (lf 12685058227))) (node (node (lf 17044108140551) (lf 869298094524989600) (lf 2072701) (lf 131954281152576)) (node (lf 35736342732817) (lf 14497276054) (lf 3326259) (lf 35736342732817)) (node (lf 15906218155) (lf 123709890961617) (lf 3424615) (lf 15906218155)) (node (lf 35737953558553) (lf 62129856913489) (lf 119856968712216) (lf 35737953558553))) (node (node (lf 119307280507029) (lf 6107521035) (lf 1720445434587889758) (lf 138552827412566)) (node (lf 7084274890716363292816) (lf 136904298930329) (lf 3375425) (lf 7084274890716363292816)) (node (lf 62126769446957) (lf 15571148966) (lf 3506545) (lf 62126769446957)) (node (lf 11585104750433446215706) (lf 1085497268139327664) (lf 131951865233436) (lf 11585104750433446215706)))) (node (node (node (lf 221195) (lf 106115557187741) (lf 136355885498548) (lf 102266795671606)) (node (lf 119859250970779) (lf 62128917192777) (lf 3482023) (lf 136355146301546)) (node (lf 3825541159) (lf 68725718605901) (lf 3277139) (lf 3825541159)) (node (lf 63225878470707) (lf 109412288176133265261609002) (lf 3539325) (lf 63225878470707))) (node (node (lf 385055) (lf 1499295) (lf 1121530463204868280) (lf 126456320278586)) (node (lf 1318945) (lf 7852499029) (lf 3309861) (lf 1318945)) (node (lf 10994520702001000833034) (lf 6376087639) (lf 3408225) (lf 10994520702001000833034)) (node (lf 1499191) (lf 7584211051) (lf 123154966773776) (lf 1499191))) (node (node (lf 47830836371475) (lf 6912925767) (lf 114852675792889672658288700) (lf 1753174)) (node (lf 53330676293657) (lf 66526426882133) (lf 3473719) (lf 53330676293657)) (node (lf 26941189349415) (lf 123709823778976) (lf 3342697) (lf 26941189349415)) (node (lf 66524816023593) (lf 62129722499121) (lf 131951596797976) (lf 66524816023593))) (node (node (lf 17044376608787) (lf 6241755211) (lf 8658067521) (lf 131956025983066)) (node (lf 1482921) (lf 51133398212635) (lf 3506497) (lf 1482921)) (node (lf 132503030849709) (lf 62129454243913) (lf 3178869) (lf 132503030849709)) (node (lf 1548349) (lf 13651140117479000129618) (lf 102265185058846) (lf 1548349)))) (node (node (node (lf 10470162573) (lf 106115557073053) (lf 66528306077785) (lf 123157516910646)) (node (lf 8117414157133615939732) (lf 63228026200147) (lf 3162391) (lf 138554706460786)) (node (lf 7046897705) (lf 53332555702301) (lf 3473751) (lf 7046897705)) (node (lf 11289920813158069854226) (lf 1925290) (lf 3441023) (lf 11289920813158069854226))) (node (node (lf 1812127763) (lf 35738222010417) (lf 8389615707) (lf 136351925076026)) (node (lf 53328528793629) (lf 47834326425623) (lf 3309863) (lf 53328528793629)) (node (lf 102266259734699) (lf 6376054815) (lf 3514795) (lf 102266259734699)) (node (lf 1396146674501828646) (lf 7449960551) (lf 136349106503696) (lf 1396146674501828646))) (node (node (lf 47832447049751) (lf 5973286983) (lf 139104597410012) (lf 1917034)) (node (lf 123705863954577) (lf 66526963769429) (lf 3359035) (lf 123705863954577)) (node (lf 11142328842871013457958) (lf 194621209395299) (lf 3178861) (lf 11142328842871013457958)) (node (lf 136902151184565) (lf 111225898279995991998988336) (lf 100066027552796) (lf 136902151184565))) (node (node (lf 50031738724379) (lf 7315628109) (lf 8657969249) (lf 126458870415456)) (node (lf 30239724216359) (lf 104576584825607806998102042) (lf 3227973) (lf 30239724216359)) (node (lf 106114751766673) (lf 66528037642281) (lf 3252619) (lf 106114751766673)) (node (lf 68723839311931) (lf 1999091) (lf 123155906297886) (lf 68723839311931))))) (node (node (node (node (lf 141838208024582) (lf 35738221977629) (lf 68727329415253) (lf 136350046027806)) (node (lf 50031738740763) (lf 909387) (lf 3195139) (lf 138553498501216)) (node (lf 56628003266567) (lf 1794202) (lf 3211591) (lf 56628003266567)) (node (lf 132504104607889) (lf 136905372803241) (lf 3187075) (lf 132504104607889))) (node (node (lf 385041) (lf 1581239) (lf 13872528070710125068344) (lf 136351656640566)) (node (lf 2214846487) (lf 63228026183699) (lf 3440927) (lf 2214846487)) (node (lf 1400875) (lf 123709890977949) (lf 3473755) (lf 1400875)) (node (lf 4094107701) (lf 68727060930605) (lf 85771570872336) (lf 4094107701))) (node (node (lf 5570453523) (lf 11806492703664571285536) (lf 8255266907) (lf 123158187999296)) (node (lf 53330676293663) (lf 1769687) (lf 3522863) (lf 53330676293663)) (node (lf 4094042157) (lf 106390194929471084095537184) (lf 3309923) (lf 4094042157)) (node (lf 1515577) (lf 909359) (lf 102264782405656) (lf 1515577))) (node (node (lf 118209782210711) (lf 6107537483) (lf 1056891) (lf 119861129461846)) (node (lf 123705863938193) (lf 136904298930391) (lf 3178813) (lf 123705863938193)) (node (lf 35737416622121) (lf 13208364209916567142438) (lf 3375473) (lf 35737416622121)) (node (lf 33539064487963) (lf 132506990739632) (lf 123155772080156) (lf 33539064487963)))) (node (node (node (lf 2617434119) (lf 68723839311901) (lf 13724936103172250435636) (lf 128654538260526)) (node (lf 85232590957988797898440714) (lf 7583965261) (lf 3326211) (lf 138553901154406)) (node (lf 100067236446375) (lf 68725987057755) (lf 3440975) (lf 100067236446375)) (node (lf 63225878454323) (lf 1925227) (lf 3416479) (lf 63225878454323))) (node (node (lf 3154370567) (lf 1532079) (lf 136905574121688) (lf 117660227125306)) (node (lf 10805829787) (lf 7852433491) (lf 3195173) (lf 10805829787)) (node (lf 58827831894059) (lf 6510338139) (lf 3342685) (lf 58827831894059)) (node (lf 16443154611) (lf 139104396091627) (lf 105562780467216) (lf 16443154611))) (node (node (lf 30238650343447) (lf 630857) (lf 68727329366077) (lf 133053792796736)) (node (lf 53328528777233) (lf 1761430) (lf 3359031) (lf 53328528777233)) (node (lf 15906349229) (lf 123709890896033) (lf 3457383) (lf 15906349229)) (node (lf 66524816023607) (lf 62129856913457) (lf 123155503644696) (lf 66524816023607))) (node (node (lf 119309428007063) (lf 7181262859) (lf 8658067577) (lf 123159932829786)) (node (lf 368681) (lf 136354476007576) (lf 3408193) (lf 368681)) (node (lf 62126769446953) (lf 1892518) (lf 3359091) (lf 62126769446953)) (node (lf 11585104749883086422042) (lf 1990771) (lf 136349911810076) (lf 11585104749883086422042)))) (node (node (node (lf 352267) (lf 139100906021037) (lf 138554908754100) (lf 105565330604086)) (node (lf 1286173) (lf 132506252353681) (lf 3514795) (lf 138554169589866)) (node (lf 7046766631) (lf 68725987057749) (lf 3293523) (lf 7046766631)) (node (lf 63225610002451) (lf 109412288176133265261412394) (lf 3359103) (lf 63225610002451))) (node (node (lf 1187857) (lf 1433759) (lf 136904768684216) (lf 128655343566906)) (node (lf 18144022470681) (lf 1761367) (lf 3326245) (lf 18144022470681)) (node (lf 10994736874783114616842) (lf 778331) (lf 3440993) (lf 10994736874783114616842)) (node (lf 31339772796967) (lf 7584211047) (lf 126453501706256) (lf 31339772796967))) (node (node (lf 47832446984211) (lf 56630687883271) (lf 114852675792889672121417788) (lf 1785946)) (node (lf 53330676293649) (lf 53332287348809) (lf 3506487) (lf 53330676293649)) (node (lf 3288719403) (lf 123709555343520) (lf 3391851) (lf 3288719403)) (node (lf 66524816023577) (lf 62129454063665) (lf 136349643374616) (lf 66524816023577))) (node (node (lf 17044376608779) (lf 7315497035) (lf 8658034801) (lf 133055537627226)) (node (lf 1482925) (lf 104576584825608357357961290) (lf 3522881) (lf 1482925)) (node (lf 132503030849705) (lf 62129454243881) (lf 3277173) (lf 132503030849705)) (node (lf 35738222026805) (lf 13651140117479000129586) (lf 105563719991326) (lf 35738222026805)))) (node (node (node (lf 11543904397) (lf 139101174472877) (lf 66528305946681) (lf 126456051843126)) (node (lf 8117414157133615939724) (lf 63227623530515) (lf 3244315) (lf 138555109113976)) (node (lf 15637749927) (lf 68725987057693) (lf 3490135) (lf 15637749927)) (node (lf 133603213631667) (lf 1941613) (lf 3473791) (lf 133603213631667))) (node (node (lf 3422740499) (lf 35738222010401) (lf 8389615675) (lf 138550948364346)) (node (lf 35736342749209) (lf 12617996333166656897094) (lf 3162411) (lf 35736342749209)) (node (lf 128655344124075) (lf 778271) (lf 3539297) (lf 128655344124075)) (node (lf 1396146674501828630) (lf 909419) (lf 138548129792016) (lf 1396146674501828630))) (node (node (lf 47832446984199) (lf 7047028807) (lf 139104597409980) (lf 1966192)) (node (lf 88521223381137) (lf 53332287332377) (lf 3391803) (lf 88521223381137)) (node (lf 11745452199) (lf 1892455) (lf 3244397) (lf 11745452199)) (node (lf 106115288604825) (lf 111225898279995991730552880) (lf 102265050841116) (lf 106115288604825))) (node (node (lf 32437673615379) (lf 663627) (lf 8657969217) (lf 128657893703776)) (node (lf 56628003282983) (lf 1802459) (lf 3260741) (lf 56628003282983)) (node (lf 132504104607917) (lf 13282160193960348811304) (lf 3375481) (lf 132504104607917)) (node (lf 33539064504349) (lf 1990834) (lf 126454441230366) (lf 33539064504349))))) (node (node (node (node (lf 188423) (lf 68723839311925) (lf 68727329415221) (lf 138549069316126)) (node (lf 50031738707987) (lf 12322920488879407054918) (lf 3227907) (lf 128658296356966)) (node (lf 56628540137479) (lf 1810525) (lf 3162443) (lf 56628540137479)) (node (lf 1466419) (lf 131957033582760) (lf 3219847) (lf 1466419))) (node (node (lf 3154370571) (lf 1581231) (lf 13872528070709319761976) (lf 138550679928886)) (node (lf 2080595991) (lf 12470404365078758055954) (lf 3490079) (lf 2080595991)) (node (lf 32438747504683) (lf 139103053766813) (lf 3490139) (lf 32438747504683)) (node (lf 7852204085) (lf 13429734148749316948012) (lf 86871082516496) (lf 7852204085))) (node (node (lf 1237015) (lf 11806492703664302850080) (lf 8255266875) (lf 126456722931776)) (node (lf 35736342732825) (lf 14497276054) (lf 3211569) (lf 35736342732825)) (node (lf 7315267629) (lf 106390194929471084095471648) (lf 3342691) (lf 7315267629)) (node (lf 35737953558581) (lf 1974385) (lf 105563317338136) (lf 35737953558581))) (node (node (lf 100066162573463) (lf 7181279307) (lf 1056879) (lf 123159664394326)) (node (lf 106113677861009) (lf 123709622509721) (lf 3277117) (lf 106113677861009)) (node (lf 35737416622097) (lf 13208364209366475784230) (lf 3457393) (lf 35737416622097)) (node (lf 11585104750433446281258) (lf 132506990543024) (lf 126454307012636) (lf 11585104750433446281258)))) (node (node (node (lf 4765048839) (lf 95509714816837451367415836) (lf 139104933028083) (lf 131953073193006)) (node (lf 120407194837147) (lf 6510223433) (lf 3350935) (lf 131957099724906)) (node (lf 126456052433063) (lf 53332555816989) (lf 3457359) (lf 126456052433063)) (node (lf 63225475784723) (lf 58830516477995) (lf 3441021) (lf 63225475784723))) (node (node (lf 253959) (lf 1532063) (lf 136905574121656) (lf 119859250413626)) (node (lf 10805829783) (lf 6241853525) (lf 3227941) (lf 10805829783)) (node (lf 58827026554891) (lf 794719) (lf 3318163) (lf 58827026554891)) (node (lf 16443187381) (lf 139104396091565) (lf 1179664) (lf 16443187381))) (node (node (lf 47830836387863) (lf 178126521466952) (lf 114852675792889672658419804) (lf 136352327729216)) (node (lf 53330676293661) (lf 1777753) (lf 3408183) (lf 53330676293661)) (node (lf 8707709976289488486540) (lf 123709823844560) (lf 3211625) (lf 8707709976289488486540)) (node (lf 66524279136281) (lf 62129856716849) (lf 126454038577176) (lf 66524279136281))) (node (node (lf 119307817394313) (lf 12175328519691929477130) (lf 8658067569) (lf 126458467762266)) (node (lf 160532187676712) (lf 1794139) (lf 3440961) (lf 160532187676712)) (node (lf 62126769446929) (lf 1908841) (lf 3391859) (lf 62126769446929)) (node (lf 103916399648939) (lf 64329148555315) (lf 138548935098396) (lf 103916399648939)))) (node (node (node (lf 614411) (lf 106115557138589) (lf 138555110105268) (lf 1490998)) (node (lf 121508719730843) (lf 50033618231379) (lf 3547567) (lf 136355548954736)) (node (lf 3825606697) (lf 53332555767837) (lf 3342675) (lf 3825606697)) (node (lf 63225878437907) (lf 109412288176132714901618730) (lf 3383707) (lf 63225878437907))) (node (node (lf 114909770817677) (lf 864793395251757214) (lf 8389615731) (lf 131953878499386)) (node (lf 18144022470673) (lf 48934106587207) (lf 3162407) (lf 18144022470673)) (node (lf 10994736881380184383498) (lf 6376087583) (lf 3473761) (lf 10994736881380184383498)) (node (lf 31339772796951) (lf 925807) (lf 128652524994576) (lf 31339772796951))) (node (node (lf 30238650327047) (lf 12027736550504451858438) (lf 139104664527069) (lf 1835104)) (node (lf 123705863954589) (lf 66526963769431) (lf 3522871) (lf 123705863954589)) (node (lf 3288719399) (lf 63229100089443) (lf 3441003) (lf 3288719399)) (node (lf 94300641436780481642561560) (lf 111225898279995991999184976) (lf 138548666662936) (lf 94300641436780481642561560))) (node (node (lf 32437673631771) (lf 6241787981) (lf 8658034785) (lf 136354072559706)) (node (lf 12081004712) (lf 104576584825608357357961242) (lf 3547567) (lf 12081004712)) (node (lf 106114751783057) (lf 66527500755017) (lf 3309941) (lf 106114751783057)) (node (lf 35738222026797) (lf 13651140117478999998514) (lf 1294366) (lf 35738222026797)))) (node (node (node (lf 2080514059) (lf 139101174472861) (lf 66527500640313) (lf 128655075131446)) (node (lf 1302559) (lf 63228026216531) (lf 3277083) (lf 1302559)) (node (lf 15637815465) (lf 105180088500219139439820828) (lf 3359067) (lf 15637815465)) (node (lf 102266796671155) (lf 68727060930667) (lf 3506559) (lf 102266796671155))) (node (node (lf 5570224147) (lf 35737953509409) (lf 8255332459) (lf 1572928)) (node (lf 53328528793625) (lf 12617996333166656897046) (lf 3244331) (lf 53328528793625)) (node (lf 3288703019) (lf 1843297) (lf 3162467) (lf 3288703019)) (node (lf 1396146674501730326) (lf 7449960495) (lf 85772107743256) (lf 1396146674501730326))) (node (node (lf 84023517438318590189256710) (lf 5973352521) (lf 139104597278908) (lf 1982578)) (node (lf 106113677893785) (lf 66526963769417) (lf 3440955) (lf 106113677893785)) (node (lf 96768768688294) (lf 57731273482279) (lf 3309933) (lf 96768768688294)) (node (lf 136902151184553) (lf 132507057856721) (lf 105563585773596) (lf 136902151184553))) (node (node (lf 50029859659795) (lf 663623) (lf 8657838145) (lf 131956428636256)) (node (lf 56628540153895) (lf 14765744282) (lf 3293509) (lf 56628540153895)) (node (lf 132503030833297) (lf 13282196222757367775272) (lf 3424633) (lf 132503030833297)) (node (lf 68723570860085) (lf 2007157) (lf 128653464518686) (lf 68723570860085))))) (node (node (node (node (lf 319495) (lf 35738221912093) (lf 13724918087124272185396) (lf 1425454)) (node (lf 50031738707979) (lf 1712209) (lf 3260675) (lf 131956831289446)) (node (lf 10846928735012546469894) (lf 53332555817045) (lf 3359055) (lf 10846928735012546469894)) (node (lf 32439284441139) (lf 136355080093864) (lf 3375485) (lf 32439284441139))) (node (node (lf 253963) (lf 1581215) (lf 136905641238745) (lf 105565599039546)) (node (lf 10551960966121102983190) (lf 12470512453668838203410) (lf 3522847) (lf 10551960966121102983190)) (node (lf 58827026571307) (lf 139103322218653) (lf 3539291) (lf 58827026571307)) (node (lf 7852236853) (lf 13429788191944845393964) (lf 100065222246416) (lf 7852236853))) (node (node (lf 17044108140563) (lf 12953526449) (lf 8255135803) (lf 128655746220096)) (node (lf 53328528777241) (lf 14497276054) (lf 3277107) (lf 53328528777241)) (node (lf 7315365933) (lf 106390194929471083827036192) (lf 3408231) (lf 7315365933)) (node (lf 35737953558569) (lf 62129856946281) (lf 1245208) (lf 35737953558569))) (node (node (lf 1253401) (lf 7181393995) (lf 1007727) (lf 131955757547606)) (node (lf 123705863905425) (lf 136903762043033) (lf 3350935) (lf 123705863905425)) (node (lf 62126769446959) (lf 1900775) (lf 3482023) (lf 62126769446959)) (node (lf 11585104750433446281242) (lf 132506722107568) (lf 128653330300956) (lf 11585104750433446281242)))) (node (node (node (lf 10201727113) (lf 95509714830349899516968988) (lf 139104933028021) (lf 136351119769646)) (node (lf 102265185861787) (lf 7584096337) (lf 3449251) (lf 133056611369066)) (node (lf 3288670247) (lf 68725718605909) (lf 3490127) (lf 3288670247)) (node (lf 32439284424723) (lf 109412288176133265261609034) (lf 3506557) (lf 32439284424723))) (node (node (lf 385031) (lf 1499311) (lf 136905573990584) (lf 123157785346106)) (node (lf 87971601793174) (lf 7852466261) (lf 3260709) (lf 87971601793174)) (node (lf 58827831861259) (lf 6510338079) (lf 3375457) (lf 58827831861259)) (node (lf 16443220149) (lf 131957302050988) (lf 119856431841296) (lf 16443220149))) (node (node (lf 30238650327059) (lf 56630687899719) (lf 114852675792889672658419772) (lf 138551351017536)) (node (lf 35736342700049) (lf 53332287348821) (lf 3424567) (lf 35736342700049)) (node (lf 1433647) (lf 123709823844512) (lf 3309929) (lf 1433647)) (node (lf 66524816023605) (lf 62129722695729) (lf 128653061865496) (lf 66524816023605))) (node (node (lf 1269787) (lf 5436448843) (lf 8658067553) (lf 128657491050586)) (node (lf 1417385) (lf 51133398278219) (lf 3473729) (lf 1417385)) (node (lf 91882494582086001678942224) (lf 66528037642343) (lf 3424627) (lf 91882494582086001678942224)) (node (lf 102816351084699) (lf 64329148424243) (lf 100066161770526) (lf 102816351084699)))) (node (node (node (lf 2885902347) (lf 139101174472885) (lf 2039929) (lf 119858981978166)) (node (lf 121506840682637) (lf 63227757764691) (lf 3383707) (lf 138554572243056)) (node (lf 7046832169) (lf 68725987057741) (lf 3424599) (lf 7046832169)) (node (lf 11289668611578937106450) (lf 1933547) (lf 3408255) (lf 11289668611578937106450))) (node (node (lf 114909770817673) (lf 1581121) (lf 8389615723) (lf 133053390143546)) (node (lf 35736342749213) (lf 48934106587159) (lf 3211559) (lf 35736342749213)) (node (lf 129205167055019) (lf 778327) (lf 3490145) (lf 129205167055019)) (node (lf 30239992635415) (lf 7584210991) (lf 131951059927056) (lf 30239992635415))) (node (node (lf 47830836371463) (lf 5436416071) (lf 139104664527037) (lf 1884262)) (node (lf 123705863954585) (lf 66526426882121) (lf 3211577) (lf 123705863954585)) (node (lf 3154468903) (lf 194620672491619) (lf 3457387) (lf 3154468903)) (node (lf 106115288703129) (lf 111225898279995991999184944) (lf 86871887822876) (lf 106115288703129))) (node (node (lf 50029859676187) (lf 7315529805) (lf 8658034753) (lf 138553095848026)) (node (lf 1368103) (lf 104576584825608357357895706) (lf 3178821) (lf 1368103)) (node (lf 132503030849681) (lf 66527500754985) (lf 3342709) (lf 132503030849681)) (node (lf 35738222026781) (lf 13651140116928103333938) (lf 119857371365406) (lf 35738222026781)))) (node (node (node (lf 2080514055) (lf 139100905906333) (lf 13872528070710125199448) (lf 131953610063926)) (node (lf 18144022454295) (lf 50033618214931) (lf 3293467) (lf 18144022454295)) (node (lf 15637881001) (lf 105181121517887267174711324) (lf 3391835) (lf 15637881001)) (node (lf 4094074931) (lf 68726792478765) (lf 3539327) (lf 4094074931))) (node (node (lf 3422773267) (lf 11806492703664571351088) (lf 8255332443) (lf 117660629778496)) (node (lf 35736342749201) (lf 12617996333166656798742) (lf 3309867) (lf 35736342749201)) (node (lf 4094009387) (lf 53332555800657) (lf 3228003) (lf 4094009387)) (node (lf 1396146124410372118) (lf 909415) (lf 86871619387416) (lf 1396146124410372118))) (node (node (lf 118208171548823) (lf 7047094345) (lf 139104060407996) (lf 2031736)) (node (lf 123705863938201) (lf 53332287234073) (lf 3506491) (lf 123705863938201)) (node (lf 1450033) (lf 13208364209916567371846) (lf 3342701) (lf 1450033)) (node (lf 1531963) (lf 132507057856689) (lf 1277980) (lf 1531963))) (node (node (lf 32437673615371) (lf 909393) (lf 3162371) (lf 133055940280416)) (node (lf 30239724199943) (lf 14765744282) (lf 3342661) (lf 30239724199943)) (node (lf 106114751733905) (lf 13282196226605859799080) (lf 3449251) (lf 106114751733905)) (node (lf 68723570860077) (lf 68727597867123) (lf 131951999451166) (lf 68723570860077))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x182634383b70c11 0x18241d983c10c19 0x12862ca84a08c13 0x29a34ec59509d1) (w 0x1254279469f8106 0x1a862bf857c89e7 0x20c31746a389da 0x15f42bf85328d4b)) (q (w 0x30c19783468afb 0x1aa61b7841e8d4f 0x11a2250c4a10a5d 0x164a24bc4970b26) (w 0x11a429786ab8b2a 0x1362357c3470d5b 0x14b425844d98b2a 0x1ac612680ed09fa))) (q (q (w 0xd942a5c4910a95 0x1aae355857a8d67 0x1aa41d986b588d2 0x1ade08d83888d53) (w 0x156a35cc495094d 0xe9c25686bb8af2 0x1aec27c46bd81da 0x5621d3c24d074e)) (q (w 0x59c12246bb8202 0x1b062ce84688d7f 0x129c23484950b3d 0x1b0e0fb85e8894f) (w 0x1b1622184450c59 0x1b1e1d883b90d0d 0x6e2364c41d07b5 0x7e411f46cb8396)))) (q (q (q (w 0x1b3e26c84e88d9b 0x30c0fc824103ca 0x15e427c46d188de 0x1b4e18e824d0a52) (w 0x14da36ac3ab072d 0x1b6627886d78a72 0x143a286c5670a19 0x123c267450f8a72)) (q (w 0x133e2508344891f 0x1b6e2c4858b09d5 0x136a28ec5950a39 0x166423444db8b16) (w 0x1b6636c82428b33 0x198e19983370cc5 0x132a260c4910981 0x1a8c21144cb8b2a))) (q (q (w 0x132e26584e88dbb 0x128a28bc57f0a2d 0x125426144a3891e 0x1b7e2c585888987) (w 0x1a02249c4930949 0x129630c86430396 0x3b426b85850955 0x1b8621a845089af)) (q (w 0x17fa371c4f70499 0x123425946e5876a 0x1654283448d81da 0x141e2c5851e8967) (w 0x1b1431984470cdd 0x195c1d9865a8a3f 0x17fc1d885fc8cdf 0x7e40fb85ec8d8b))))) (q (q (q (q (w 0x90c34e85928bdb 0x7dc2f2459388d2 0xdbc1b1469d8c62 0x1b9e1aa85fc86c7) (w 0xf8a374c3550cf5 0xecc3464387870e 0x14e42ce46eb8772 0x124624885648b3b)) (q (w 0x1bb634683bd0c19 0x1bb41db83b10c15 0x1bb60b282448c17 0x15aa377c57f0add) (w 0x1b6c120456b8b2a 0x185c080866c8b2b 0x15b42c584cc8de3 0x1bd62c1847e8de7))) (q (q (w 0x1bde07680030952 0x180a096c127025a 0x162c2b646f987fe 0x15b42c585468df7) (w 0x1be637c86048adb 0x11fe240847f0005 0x174a240c3ff07e9 0x183a2e9c1c90396)) (q (w 0x1382307c6390256 0x4041b24495892a 0x1bf626c858689c3 0x117237fc1cb0489) (w 0x17ca380c3fd03e2 0x72c32f47038396 0xcb432a47058c7a 0x1c262b385568e0f)))) (q (q (q (w 0x154a385c19103cd 0x1c3626685538b16 0x1552387c39b08bd 0xfc41c7856f0afe) (w 0x15be24a81e48aab 0x16da282c5830a09 0x53c0b3860d02ca 0x1c461ce84528c1b)) (q (w 0x1522389c1cd0c99 0x8042ee45498afe 0x1c5606a83508aff 0x10ac21981ad0825) (w 0x19141aa8646835b 0x1c661fe842a8e2f 0x10ac217811f0709 0x1c6e3848392823f))) (q (q (w 0x93400186f509ed 0x61c0c786f689ef 0x1c7619986528deb 0xd0a38fc3370ca1) (w 0x14e42b446d98db2 0x1c8619182fe8ad3 0x13619c804d014d 0x108a0cdc19b07f5)) (q (w 0xffc355c4690d56 0x1c9635683428e47 0x13da393c5070b2d 0x902394c26304d2) (w 0xe3a36ec4770dba 0x1cae21b83b1073a 0x1cb614f829509ed 0x159c2cdc59b08d1)))))) (q (q (q (q (q (w 0x57c1b683e68e5f 0x99c03b82f68e63 0x159c29147338886 0x12841a345238aae) (w 0x155e03a80a68943 0xf5229bc5690a6d 0x29a2b3c3710522 0xa3c1ea44a18942)) (q (w 0x1cd614683468ad3 0x1676234859d0a35 0x1c9239bc59708d1 0xc2c39247398636) (w 0x16242c585968e77 0x162e226858988d2 0x113a27fc4ff0499 0x10e439d45978b0e))) (q (q (w 0x1b6e36d84528e77 0x167a28dc5390a35 0x11a40f5873d892a 0x135627a84d48e7f) (w 0x13d623481bb0b3e 0x15923a0c4d5037d 0x1cbe1ea85658e5e 0xd7a3a1c059014d)) (q (w 0x13e4126474586de 0xd9c35b836a89f3 0x1d1e04181ea8d6f 0xbda3a4c3fd08a1) (w 0x184175474b8106 0x932175c2c30596 0x6ac20a44fd89fa 0x109220ac3f907f6)))) (q (q (q (w 0x5141d346b58d6a 0x1d3e2be841e8e9b 0x11a2292c5390a49 0x1640dd45398e7a) (w 0x14e629c81e68e7b 0x1c9e234872705e9 0x9123a8c2510509 0x11f435347538392)) (q (w 0x1a7e19a869e8d4f 0x1cea36cc47d0db1 0xcbc250473b8656 0x122624480028943) (w 0xa245c48b0005 0x121400144838906 0xe2438002890b 0x3b2243c4a901d9))) (q (q (w 0x12b407644a98956 0x12b625780ec8957 0x932076c4b101d9 0x167c234424d89f6) (w 0x12be2c1853c88d3 0x1262258c5830a01 0x160c25a44998b06 0x12ee2c184ba896b)) (q (w 0x12a2241c5850905 0x15e429f44a98b0a 0x12162bc848489f7 0x13e2255c5790955) (w 0x15842a044f98af2 0xe2b080028a03 0x932256c5610959 0x14b424f424d8ac2))))) (q (q (q (q (w 0x144e2968512893f 0x13f2244c52d0911 0x139c26444fd8a5a 0x122e273848a8993) (w 0x1d0a273c4710d99 0x10ec368452d8672 0x14fe237873a8a7b 0x150616b82d109f9)) (q (w 0x15861dc82670ea1 0x113c2bcc2390841 0x124436f857b07ae 0x160e2cd8737092e) (w 0x1ac22c2c1f70481 0xddc358459f84ba 0x125c27446cd86ea 0x15962b283d88da3))) (q (q (w 0x7dc39dc07503cd 0x11740a583ae8e87 0xebe05582fe8297 0x9123a8c2090919) (w 0x38c1a847558da2 0x91435184248eaf 0x129e25380a68eb3 0x1323adc1290d61)) (q (w 0xe742b2404d80ee 0xfc4377850a8acb 0xa8e15187288ebb 0x9023afc58908a1) (w 0x1b44120476189e6 0xfbe1f784508da3 0x15723b1c4fd0a9d 0xdea2aec3a509fa)))) (q (q (q (w 0x14622a6c4a90a9a 0xd5415d838f0e12 0xa7421f826704a2 0xe8c1d086b08ecb) (w 0x52e0a584588ecf 0xf820d7c1af0821 0x6bc22f476986da 0x5041d441af88b2)) (q (w 0x2412a476b871e 0x1dbe08c837a8edb 0x157a3b8c05f0589 0x156c1d24773891a) (w 0x2b605682c48eeb 0xa12030c0610591 0x694204476d8eda 0xa12204c41f084a))) (q (q (w 0xa9a3bbc27504e2 0xa9e15d82bf007a 0x1dbe20f876f0845 0xc7e27c8529063d) (w 0xfcc1f880430549 0xa1400a826c8ef3 0x1df618282fa8ef7 0xf6c3a6c2790e99)) (q (w 0xe3a3bfc36f07aa 0x1542138c27904e2 0x1da41af4781891a 0x133e26780a68ed3) (w 0x164a3c1c4e90489 0x15c394478583f2 0x1e2612882ba8f0f 0xf523c5c41b08a1))))))) (q (q (q (q (q (q (w 0xb12145c28b0742 0x110424b478d808a 0x1aac38082408f1f 0x12ac25e81328e03) (w 0x1ab63568344897b 0x1dee3bd85050dc5 0xb023c8c2cd085d 0x9023c9c2a100a2)) (q (w 0x7e4121479583f2 0x1e661c083668f2f 0x1e6e2cc86ef07e1 0x3c61c280f10825) (w 0xf9a151c2990545 0xa743c44385850e 0x10fc1df859d0827 0x16562ca84508b3b))) (q (q (w 0x4e23c4c3ad08b5 0x12a426241398292 0x70c218414982de 0xf2c122443187fa) (w 0xffc37043cb884a 0x15f62be83428f3b 0x1e7e0b4816b0919 0x1e861bb80fd06c1)) (q (w 0x1e8e27e8575080d 0x16434f47a5855e 0x1e9e29b83468d3f 0xd1a3d4c12f0729) (w 0xf4c122474f8e9e 0x1a842748347084a 0x1b042cc84970dae 0x1eb614e82bc8f57)))) (q (q (q (w 0x10aa3d7c3ff0db9 0x12540f447b188aa 0x47608e83888f67 0x4d203cc07905e9) (w 0xb221c4c4870976 0x74c31142c985ca 0x1b6e36d87968f6b 0x5ba388c4370e21)) (q (w 0x5be25484c50042 0x131603d807f0915 0x1ede0e782050481 0x81412081a508a1) (w 0x5840b184868f73 0x1d2e223874a8f77 0x20603e80810911 0x1ef60b0816301d9))) (q (q (w 0x1e123dfc1f90f5d 0x32c2eb47858876 0x1da62a587688f83 0x47a3e1c19107e5) (w 0xfc2078c1ad01e2 0x5c41c3411f8ada 0x6ac0ce40ef81de 0x113a0d6c3fb07f2)) (q (w 0x4fc37b4387873e 0xdac08d810a87e3 0x4e41cb411b86ce 0x89c31e41398732) (w 0x40c07d86f68adb 0x40e0c883f481f7 0x5623e2c6fb07e9 0x6440dc47c78986))))) (q (q (q (q (w 0x1d4e0b387528f93 0x151a3e5c15103c9 0xc9418045478aa6 0xe4a3e6c08d0603) (w 0x40433c43938e1e 0x61c0fe81e48e1f 0x1f3e20683f883fb 0x1f4601180310b49)) (q (w 0x18623e9c0310bf1 0x16415e470f8e1e 0x1f5e3e886068fab 0x11a22b4c4790ad1) (w 0x10ec0fc856f8ade 0x1f6e24484be8fb3 0x18fa2bec57d0845 0x3ba3eec64504a2))) (q (q (w 0x99c14240ef875a 0x1f861aa861a8fbf 0xd3a3f1c1370731 0x9d42cf47e5859a) (w 0xf540a181150346 0x11b41eb844f089a 0x167e1db83da889b 0xf5a3f3c28f0689)) (q (w 0x111c03c47e986de 0x1fae207845880f3 0xd7a3f6c26705ed 0xe74397411f823e) (w 0x4ac1c8472f88da 0x1fc618585f68fdf 0x166a3f9c43b0b35 0x1ace21e83550d66)))) (q (q (q (w 0x187a3e8c2930fa1 0x842d347f5851e 0x1e5e23887968b4f 0x15a219ac3350e95) (w 0x10ec0fe4569876a 0x1d2e235879c83fb 0x1f52388c46d0e21 0xcc43d6479d8672)) (q (w 0x1cce19987328f5b 0x15822b3c3b30acd 0xed414545618666 0x104e19984128517) (w 0x13219cc3390f25 0x11ac3db404d8166 0x1ede23c87e68f27 0x16723eac4450fdd))) (q (q (w 0x11cc354459d8666 0x1c8e23587228d53 0x1ee22cac4710b29 0xec439747b988e2) (w 0x1ace1dc86b28e5f 0x160a3a7c4750e9d 0xecc3bf458388d6 0x159e23c85668eff)) (q (w 0x1eda145c46d0515 0xef43ea47b7865a 0x1d4e23d87528fab 0x1e12391c4350e45) (w 0x11c43ec478588e2 0x1cbe21b872e8fb3 0x1dfa19bc3370ec9 0x7dc2c9476588e6)))))) (q (q (q (q (q (w 0x1f9e18282fe8eff 0x1a2a3f7c35506c1 0x31c2ee47f784a2 0x1a2c1b7869a8ff3) (w 0x41e25b81068ff7 0x1cb23c0c78106f9 0x1eb4332424f849e 0xe52332c67f0cd6)) (q (w 0x10443c447fd84ce 0x139625684e48f13 0x10823ffc3ff0c45 0x1d24217480186de) (w 0x1046208845a8e93 0x11ac21a85890e95 0x1d7e21c875e8b13 0xf8a401c1910375))) (q (q (w 0x3a22bc42d08ae 0x434090806d006e 0x88c21983e70236 0x8940c083830492) (w 0xde1d680f4801f 0x1b621683e3081e 0x53404b80350031 0xeb409d83e508be)) (q (w 0x6620780f50272 0x4041b085470fa9 0x185432e83bd06aa 0x196432b83f90c52) (w 0x116c1cd83ab0c0e 0x1b41b683810032 0x89412482210446 0xf7c2164019801e)))) (q (q (q (w 0xef4342403588b6 0xd400c406d8782 0xd420780f4806b 0x3e00c817b001e) (w 0x181a00cc0230b59 0x86c07a4035844a 0x4360078217012f 0xcda090c2670cd5)) (q (w 0xe0c22b414d8772 0x3e007810d0302 0x3c0ee81d9012d 0x436214845a812f) (w 0x25c086824707c5 0x7740ec8037001e 0x1c340dc400f801e 0x6441aa81010faa))) (q (q (w 0x9cc1558762806f 0xfcc12d811706fe 0xd841b2839507ee 0xd54095803702b2) (w 0x152c26083c1087a 0x133437d84d10e12 0xde08081910372 0x25e220843d0c65)) (q (w 0x1aba086c4750d59 0xeec3ef417b88ea 0x7663e384688303 0x6f20eec46d0fe5) (w 0x4c1f8421780b2 0x59c121424782b2 0x63e0c781be866f 0xe0e08881a501d9))))) (q (q (q (q (w 0xf7e33d83b10cf9 0x40a1f3c51b0cc9 0xff43c84103853a 0x103e0e5875487e3) (w 0x1d42214c31309f9 0xc4c27f442d840a 0xb7439a4433862e 0x10a618b842888af)) (q (w 0xe9a260c00b0211 0x1c241c843a784f2 0x10dc1d88564899b 0xb6416e876689a3) (w 0x159603f847e8a8f 0x11a2255c4ab0ee9 0x30c36846658f66 0xa941fb46d1865e))) (q (q (w 0x1cd602a847e8e1b 0x3dc0aec12302b9 0x1e618680788ea3 0x121a205c2ab0815) (w 0x6ac22e44b5896a 0x110438541a98352 0x1c2e1dc878e8357 0x1d5627484d90355)) (q (w 0xdfa3b1c4731001 0xd961b0836504b6 0x121c1bfc07b0ac9 0x1cd602787348acb) (w 0x15be1de812b0add 0xfda3bac5130549 0xd5c205c3f30816 0x121c24684af0aee)))) (q (q (q (w 0xd5c20083f2895f 0x12223c8c54301da 0x5623d9c02b004a 0x97c1be47c7824a) (w 0x50c0a383d907ae 0x1f7e1d583e486fb 0x36606c829306a1 0x1e123abc2930ead)) (q (w 0x4ac0f247f382ce 0x20161aa83f69003 0xea23b9c7730751 0x157c1d4480784e6) (w 0x1f541ca848d04e6 0x12342a883649013 0x1fce1db87f29017 0x1fa2406c7b30f79))) (q (q (w 0x15e623b836f0af2 0x203e36386eb0d09 0x19d2408c1cb0bb1 0x22a409c69b0616) (w 0x832045c4850936 0x12160cf820d89ca 0x126e185843908a1 0x121a272c25109c1)) (q (w 0xb40454815838a 0xc2c3af408b804e 0x174c3da85c08ebf 0x174c38985c48f6b) (w 0x1c4e01886008ba7 0xbd240bc1670b25 0x16d240cc525056e 0x129a2dbc5b70756)))))))) (q (q (q (q (q (q (q (w 0x206639286c11032 0xe1240dc43f08d1 0xc42fa438586da 0x1edc29b8568903b) (w 0x1fc63f886048a6f 0xc5618c831509fd 0x206604184471031 0x207e0418447094d)) (q (w 0xbda153c257054d 0x1ab4283882184de 0x10ca411c3090e6e 0x20c3084825885a) (w 0x183e3078690904f 0x103a3d1c25f0f45 0x20a623b83b702ce 0x1ecc0408051094d))) (q (q (w 0x11ec40b47b38056 0x20ae0c88538902f 0x34e06680d30b45 0xa8e17b82a305e9) (w 0x11f40e582d50849 0x204640885ea905b 0xfda417c32508bd 0x1dfa418c191053a)) (q (w 0x12223bfc47d019a 0x752042c085010e 0xa5c27b408789ae 0xaf412782be83ab) (w 0x13fc1ba8408849f 0x1ecc24583070aea 0x28c028853f0e4a 0xb540158025049e)))) (q (q (q (w 0x166428b84970af6 0x28441040258782 0x9418487250682 0x125c39b852f0a0e) (w 0x1772012c2d50782 0x4ac3a3402b8172 0xa5e1868732849f 0xa743d6809f05e9)) (q (w 0x135e22086268683 0x15d631982970bb5 0x1a3a399c1010fdd 0x1a3e04b8637088a) (w 0x17ea10dc21b0f11 0xb5435547478062 0x18e422286908f67 0x2e406085a29043))) (q (q (w 0x20ce21d86328b47 0x20d622284370c75 0x20de31a812b0d19 0x1692163c2cd058d) (w 0x20aa2d1c5a30f82 0x110430045a58882 0x110421d86988c03 0x18ec21a86368f83)) (q (w 0x8430247c18f82 0x2d42f145bb8b76 0x10fc2238636816b 0x30c05e85c48c6f) (w 0x18b422086729057 0x3442df46378c6e 0x111c2e146738186 0x2e42de48398b92))))) (q (q (q (q (w 0x31c2eb483b817a 0x1fb2063c83b0b7e 0x5e412445bf8886 0x20d441940e181c2) (w 0x86e079821a82f3 0x5e641a81790d25 0x3823f6c28f0d5d 0x20c33b40e18432)) (q (w 0xdbc35a42198c76 0x16e601085b89067 0x37610880dd0491 0x602108c05f0b8d) (w 0xcac03c41818666 0x86e007821a80f3 0x115a35fc47b0d7d 0x11cc3f4432d865a))) (q (q (w 0x1fa6222880088af 0x40a3c4c0f30f11 0x11142b74103887e 0x200621f88308adf) (w 0x133a127c443049d 0x11f4368432f865e 0x15e61d98578899f 0x1d7a075c0eb06f9)) (q (w 0xcc41a0437d88de 0xa8e21f82a28663 0xcb21a0c3b30e89 0xecc22b432d88ea) (w 0x126e237849a88af 0x103a2dfc3330b7d 0x11b4268440f88ee 0xcae195837c89a3)))) (q (q (q (w 0xa8a198c43f0661 0x9442fd42a38666 0x18ac16a862e8667 0x1a4c1dc868a86fb) (w 0x1b461df86788c57 0x1d1601083bf0b65 0x168c2d880b50bf1 0x168e1d98832816b)) (q (w 0x19a634182d50cd1 0x1d7e31983b90c61 0x178a418c22f0c0d 0xc2c33648338166) (w 0x20ee1ae81d8906b 0x1cea226c7670899 0xefc345473b8402 0x18d41d986308ecf))) (q (q (w 0x180630085f0907b 0x19fe31784410cfd 0x1a5433382d50cf9 0xdf61be86388ccf) (w 0xbea2d4c0210b51 0xecc344483f8642 0x74c2e348418d2a 0x19cc2f948438c7a)) (q (w 0x3442e146739056 0x1e4c3cf48458c4e 0x10b43de8592908f 0x212639284330852) (w 0x167a030c0610ca1 0x88c31e459f8f4e 0x212e22386528f4f 0xa3c2cf484d8c52)))))) (q (q (q (q (q (w 0x167e303836f02ce 0x213e16a82eb0ca1 0x1e9c32b833d0b3e 0x30c11885f48b3f) (w 0x167e3d3859f10a3 0x17ca3d3c2c50ca1 0x167c32d402b8056 0x13cc35083ca8b3f)) (q (w 0x1d621e5c53b0a66 0xf2c1a383cd0792 0x191c21e864a8793 0x189c22386408797) (w 0xf261e487aa879b 0x175a299c22f0b3d 0xae01580cd0186 0x167e32280c30bf5))) (q (q (w 0x1ca22ebc8510c79 0x14cc32f4759805a 0x19141dc86468a67 0x201614e88048f57) (w 0x214632b83b90cb1 0xe4a012c0250c09 0x15bc39f81f105e2 0xe4e0c283050256)) (q (w 0x9630382310049 0x19443a384130e25 0x146c19e823105d6 0x213c303806d0d82) (w 0x943454713867a 0x19641c983fa804b 0x154c1f58651004a 0x14bc1a186290e6e)))) (q (q (q (w 0x181c03684970a7e 0xcf417582290e26 0x8a409c833d109e 0x5143664025845e) (w 0x1e143c9841f089e 0x13a418983ff03f2 0x9d424b85870af6 0x194a1c9c6af0e4a)) (q (w 0x144c1534025804a 0x1e4c0b187bd1092 0x1abc39287850626 0x146c24b84e905aa) (w 0x8e441d42a78d82 0xe6c3d9841f0faa 0x7c422e845f07fa 0x154c24b857b05aa))) (q (q (w 0x1c4e09583c10e6e 0x1c0624b84e90e01 0x9411484470c51 0xefc31840258ca6) (w 0x1ece1dd86848e8f 0x20c23dec3030049 0xefc1c9483b80da 0x1974330863d0cae)) (q (w 0x8a442787c10c52 0x19921c9c33d0446 0x18f432b812b0e26 0x1944389c6590c52) (w 0x1a3c392830500de 0x88c1c987bd1062 0xbaa347c83b0452 0xcf4427868f067a))))) (q (q (q (q (w 0xe4e29983930daa 0x198431482a70c79 0xa9e03682ed02f2 0x111632c84450c51) (w 0x1bc39283050e25 0x194415382d500da 0xfac01282290c0e 0x111411187bd0726)) (q (w 0x8bc19e82eb0452 0x941148138804b 0x88c2eb4025845e 0x3342ef4025804a) (w 0x177406585aa80db 0xa840ea40cb81a6 0x34e2f687e8819b 0xb2a0eac33b0be9))) (q (q (w 0x7520e0c3fb0382 0xb8c16142a78462 0xcee171865e85d7 0xbf2055c0ab03a9) (w 0xd440ea82cb0152 0x2ac18140a98e0e 0x2a6054871c8157 0x1b72153c2a70c29)) (q (w 0x177c1ff820b018a 0xc84166865d0cc2 0x105217ec7070646 0xbf42b643938642) (w 0x171c0e681d50726 0x1c74383833b05ca 0x1b2a054c0a9054e 0x2c41a942a78312)))) (q (q (q (w 0x1c7c05482c285fb 0x75405686628153 0x2a4383866305c6 0xb8c38f40ab8156) (w 0x1c1c05480ab06a6 0x2ae07b87c88153 0xbea056c0d7069d 0x2a438382c30692)) (q (w 0x1dc2054c71f0e3a 0x174c30940d785ca 0x1a4c2df867683ab 0xeec1da868c8727) (w 0x11ac23686948a67 0x2a404182f48adb 0x19ec061864685eb 0x17dc06186408b57))) (q (q (w 0x16ae2d585fc8ba7 0x18f22ebc0a90e49 0x2a43c246638176 0x133c36f878a8d1f) (w 0x1b7605487370e4a 0x1d222e9c5d30cd5 0xefc32247078386 0x1c7601880348e27)) (q (w 0x181a38fc0311061 0xa3c33847258062 0x178c05b85f88e93 0x17fa015c02b0c86) (w 0x111c17a4771851e 0x8fe0b3823e85eb 0xca2361c6c30c91 0x6b2194c41505d6))))))) (q (q (q (q (q (q (w 0x164a0e0c1df0382 0x76c06e41df8152 0x1a1c080861e81bb 0x13ee27d855a8b27) (w 0x1e1634080c30c05 0xb1a393c0a90e4d 0x13d4355878b808a 0x1ef605483bb0886)) (q (w 0x1ef43f4c3970cb1 0x185431e870508ee 0xff41fd81850336 0x1034110865f07f2) (w 0x18a419483f908aa 0x1d2a0e0c1c10ca6 0xd12194c1e70dfa 0xbdc28e852f04fe))) (q (q (w 0x15f21fcc0a90506 0x2a4053440d8152 0xaee05482ba814f 0xd0a1a3c0a9068d) (w 0x2a417b43438152 0xbce05482f285ef 0xafa1a2c0a90689 0x2a416042bf8152)) (q (w 0xaf605482bc8583 0xa1217cc0a905f1 0x2a436c42858152 0x1476054872288ab) (w 0x13d22abc0a90aad 0x2a424b44f58152 0x15f605486aa892f 0x11a22c1c0a90b05)))) (q (q (q (w 0x2a42cc44698152 0x1aae05487368b33 0x166a360c0a90d81 0x2a43b6459b8152) (w 0x1bf6054873e8db3 0x1dda253c0a9094d 0x2a43bd47238152 0x1cfe054878e8e6f)) (q (w 0x1f62357c0a90d5d 0x2a4397476d8152 0x1ace05486b28e5f 0x1d3a3bbc0a90f35) (w 0x2a4356474f8152 0x1aa605486a88d5b 0x16222c5c0a90b15 0x2a429c45898152))) (q (q (w 0x103e054840e8a73 0x4320bdc0a902f5 0x2a40ee410d8152 0x15be054856e83bb) (w 0x1342385c0a90e15 0x2a43f944d18152 0x76605481d88ef7 0x20623c7c0a91035)) (q (w 0x2a4411479b8152 0x199605486648f7b 0x20a23bfc0a90efd 0x2a440b47d98152) (w 0x169605485a48fe7 0x1ad22d1c0a90b45 0x2a439c46b58152 0x9605480248e73))))) (q (q (q (q (w 0xf223f6c0a90fd9 0x2a440f43c98152 0x2a60548700902f 0x18f2380c51b057d) (w 0x6b240cc66108e2 0x1f3c40c82210446 0x207e11986069037 0xc0a40dc81b0cb9)) (q (w 0xbec1918823811e 0x20ee11586069053 0xb6e16d82df09fd 0xd12011c023103d) (w 0x13da16fc2890612 0x1e02424c2a90082 0x1b7c355484f8232 0x215609586fc90a7))) (q (q (w 0x193a3f9c3b70fe5 0xa74393485787fe 0xa7417c4859887e 0x148e291838e90b7) (w 0x155623284630aa9 0x217632a847d0c79 0x18f242fc1910c69 0x18f2430c65f08ee)) (q (w 0x1462431c65b08f6 0x534209839b0ed2 0x104e1aa846504a2 0x18f421384770cbd) (w 0x21741a4881908b2 0x1fac07a43e387c6 0xf8c0b8817310c2 0x5c642e83491032)))) (q (q (q (w 0x194c0a683670cad 0x206c171865105f6 0xf741cd8349059a 0x5c440c83ab0cb2) (w 0x620a6c86110ba 0x21740a686070526 0x51c0a081e88033 0x5c63da81d4829b)) (q (w 0x1e6432984130cad 0x6416686590ca2 0x217443082e30cba 0x1b5442e8819107e) (w 0x206c43040199032 0x218c00c83eb02e7 0xc9c071834e8033 0xa8e01682a283ab))) (q (q (w 0x1d721f1c191037d 0xa74231856106aa 0xc9c06a834e8827 0x109e161865081ab) (w 0x5ce0b9829d0032 0x194a1d7c321075d 0x21740b98819107e 0xd5438c855482e7)) (q (w 0x148c179445984ce 0x194c32b826706aa 0xd3418283210cb2 0xf761d5839b07ba) (w 0x1e6406c80230b65 0xf741cd84590f62 0x5cc42e881b0f32 0x119440c801910c6)))))) (q (q (q (q (q (w 0xeac32c865308c6 0x206441f881910c6 0x104c3f4402390ba 0x195c21383af0ca6) (w 0xd3c143842b07fa 0x109a06cc81b069a 0x196432b86530826 0x206c1f086d5050e)) (q (w 0x8c06c83fd0642 0x206400c886310ba 0x3661b380190856 0x94408f83550fd1) (w 0xdb41fe8657084e 0xdc314411f8702 0x181c30a822d0cb2 0xf141198231072e))) (q (q (w 0x10bc0e18657082e 0x8c06c811f0702 0x6443181731036 0x8e430846308ca) (w 0x177c073804d0b8d 0xbcc29386b90b5a 0x206c231829d04ce 0x2064193830510c2)) (q (w 0x8c2fa80210ca6 0xbe405282c0806f 0x142428585070a2e 0x99c23182510ac2) (w 0x1343cc85b2809b 0x17d401085af053a 0xdc1a682870526 0x218440d80230032)))) (q (q (q (w 0x16dc1cb403790c6 0x17d4010804d8b6a 0x3661e2834d0526 0x1962026c3c50099) (w 0x181c02681770fbe 0x17d41a580310042 0x6440c803701b2 0x16b201bc8630046)) (q (w 0xd4c14985f50042 0x8c4318019006e 0x6600c842710ba 0x206400c883f10b9) (w 0x8e24b87828033 0x178a01bc29d0581 0x64321862f0b0a 0x3661dc867a809b))) (q (q (w 0x47e1f986ef0b31 0x166c01184910d91 0x5de28d82c082e7 0xb021a5c7c50d55) (w 0x11a2160c2f90502 0x1c6c2cd43678ec2 0xeae384859a8703 0xe7423684970b2d)) (q (w 0xa3c1a343af886e 0x104e08b854c87bb 0x1b020d9c1b306c9 0x99c1c043658a1e) (w 0x1aea1c0c3bb0886 0x99c17c442b8782 0x185c30e829d085f 0x106c08144598c42))))) (q (q (q (q (w 0x135402c879d1006 0x148437785170a4e 0x214c2294103853a 0xb3c16984fe88c7) (w 0x110c1b2856088db 0x11bc18d86ac8a13 0x146638086c08a17 0x1fb2290c3bf04a2)) (q (w 0x10ec2314523876a 0xffc2c5446383f2 0x2dc2c24527886a 0x155600c86aa8a9b) (w 0xe522b0c3b10d81 0x72c31343958756 0x20c31a43ab8c72 0x20ac321458b8ce2))) (q (q (w 0x16be13c84aa8b2f 0x1bf22dbc74108d1 0x59c0ac46218322 0x200c265879482b3) (w 0x113c15884068997 0x125c2c381f908c6 0x79c0f98486880f 0x205235dc0a50e6a)) (q (w 0x1aec25384f506fe 0x6423484950dea 0x5142d746bb846e 0x9c01686ba8b5f) (w 0x9140fa81c70d93 0x6424b84e90486 0x78412046f5846e 0x6408781150372)))) (q (q (q (w 0x12c40b4701846e 0x1c6e19282fa8e33 0x37c1a846378c6e 0x10fc3294741864e) (w 0x47a3aec65d087f 0x2ec2cb411f86aa 0x165e33985cb0bf2 0xda339c6e90cf1)) (q (w 0x64360403784a2 0x1a5c0b3864e8dd3 0x1da63f885f88ec3 0x1e6a223c4470cd5) (w 0x97c42747838616 0x1e763cc865a8f37 0xf523d8c22f0c45 0x19023dac25704b6))) (q (q (w 0x191431f864b100a 0x47a31fc75d0c8e 0x191c322864b0796 0x10f432c411f8032) (w 0x181a21ec65d0797 0x10f2325c22f0d7e 0x76c12447c587f6 0x110c32941db82fe)) (q (w 0x3940ed47df8cb2 0x76e21d873a81cb 0xcda39dc4710f29 0xc9c38a433788f6) (w 0xf7623c83dc88f7 0x921b1c3b306c5 0x110c3fe402588ea 0xca622083288e2b))))))))) (q (q (q (q (q (q (q (q (w 0x1cca206c4750819 0x11c426547338772 0x110e22188048997 0x1162237c46f0e71) (w 0xeec28444598eba 0xf2623e83c88a13 0x1b721fcc46507f1 0x11dc054446588fa)) (q (w 0x8dc00c82428153 0x9620b802488ef 0x1c5223ec4350901 0xedc0ac44818776) (w 0x11ce23985a282b3 0x118a235c46b0a4d 0xec41d7446388e2 0x11c623c8522875f))) (q (q (w 0x17ba08fc7ab023d 0x7fc1c344798e06 0xc0c04a82fa83ff 0x211431740959046) (w 0x31c41985ca870f 0x148e1dd8658818f 0xe4e30282190725 0x149e2e181d30c71)) (q (w 0x1932217c083085d 0x11e430145a38f0a 0xeae1d586108bdf 0x187c32481cb0d29) (w 0x1c0e0e2879e8dbb 0x18ea38ac1cb0e75 0x82e2f685db0416 0x1a222f6c1f908c9)))) (q (q (q (w 0x94415d4739877e 0x1b6e0fc86da8577 0x1a623c2c3bd10a9 0x7a40f581f90322) (w 0x186c02c85fa83d7 0x1e5622086288d33 0x18dc3e047ab8cba 0x1eae3e787aa8c6f)) (q (w 0x178c32180c90b61 0xb9c16240cb8196 0x198421d8628858b 0x18d23d5c7ab0b63) (w 0x111c1c347eb851e 0xf361e6883901a2 0xd0c1a3828d0865 0x1ee40a28486888f))) (q (q (w 0x90c120811508a6 0x5c09e84bc8487 0x1b4a3f6c1e703ca 0xf0441846d384f2) (w 0x2dc112863c8783 0x1ff619385de8fe3 0x1f5e3eb85f50fe2 0x191c30e86ff0d21)) (q (w 0x177c05b863c8dff 0x201609586648fe3 0x177240ac8270c2d 0x7340e985d90446) (w 0x1a9c1698314839b 0x7342de46a7868a 0x1eec3e38486839b 0x63a2dec1c5038e))))) (q (q (q (q (w 0x9dc1c7418f80a6 0x4441b047c784de 0x8ac08d41198232 0x206606285e286c3) (w 0x206e31983550c61 0x1aba3f0c7e10c39 0x4ac215482785aa 0x18f405f85ac9057)) (q (w 0xa7408182f49067 0xa7404182f885eb 0x17dc22185fc9073 0x1abc1f345f78bf6) (w 0x1a0a1f3c75d0d82 0x1d76317867d0ef6 0x8a2b0c4370ac1 0x5ea422c167076e))) (q (q (w 0xcaa0bdc16702e6 0x10e41b385d70836 0x74420e844c8657 0x15dc203444d839e) (w 0x1db43cf83ed080f 0x1c241ce81fd0722 0xec4234849503ba 0x101a429c1f9075e)) (q (w 0x27c0dd44078f3e 0x7140c3873b0a72 0x7e423484d509e6 0x76c041831c813f) (w 0x13fc0c881ab0522 0x12543cf84070a56 0x118c13a81f908d2 0x1e8c1eb4187813e)))) (q (q (q (w 0xe443b6885307da 0x774384849103fa 0xebc1588469092a 0xe74231827503f2) (w 0x97c3ad41db8762 0xf5c0e3827503b6 0x77424884e709a2 0xebc158846909e6)) (q (w 0xec41ce846303f2 0x143c1c6828483b7 0x122400282be8523 0x1cac1778041054a) (w 0x96c130829107ee 0x1c242b0851b09fe 0x15b435586fb03ba 0x7e41d782b1078a))) (q (q (w 0x4bc1d8839d08c6 0x1e02148c5150c72 0xa44125827106aa 0x118c0ee870907a6) (w 0x15b41ce84070f3e 0x3b41d88639078a 0x180a125c16b02d2 0x1cbc0c382918466)) (q (w 0x181c0c881ab0496 0x76c0b38853080e 0xf142b68469092a 0x7e41d782b11042) (w 0x1a441d8839d08c6 0xa4430741878c72 0x61c0fe809f0497 0xf142b68469092a)))))) (q (q (q (q (q (w 0x18e434883b11042 0x29c00f837e813f 0xf442a3874e803f 0xa3427f4187879e) (w 0xb6c2eb86af060e 0x7f636086d705be 0x1f4253803d05f1 0x1af2148c6c10a4a)) (q (w 0xa3c28542b184ee 0x14416042bf876a 0xc14054429f853e 0xebc0d283668583) (w 0xd9a16dc79f085a 0x9b21c6c42d0396 0x141412a86d90002 0x1d9437187370962))) (q (q (w 0xd1419682d90632 0x12cc24886d7068e 0xa3c27484ef09e2 0xd9c0f184f48003) (w 0x78e11b8019094e 0x17d2136c323069d 0xa6c1fb43198466 0x156c23f84f9031a)) (q (w 0xf3c1d487730ab2 0x540048145022e 0x152c3f781d904b6 0x9cc35586fb0b36) (w 0x6361de8355072a 0xeba12dc43d08d1 0xd940c0427387fe 0xc9c1a741818776)))) (q (q (q (w 0x7e4383873a8537 0xea60b3883086cb 0xf4618383090dc5 0x1f221e9c7cf0cb9) (w 0x2ba1f6c1910f96 0xfec32e44078422 0xd1e23a834687f7 0x1f1419081a90339)) (q (w 0x12c2e3419d8a3e 0x10b611385f48353 0x10f600c82271039 0x7ee0fd818b03cd) (w 0x6600c843d0069 0x14e4393858707dd 0xd600c843b092e 0x17d21f7c2b3084d))) (q (q (w 0x1b431e443d8fe2 0x8fe00c823e80db 0x1dda231c1450955 0x11d600c829d07fe) (w 0x1fb214fc07d053d 0x12c608a8191038a 0x18840c881570b6d 0x6412244b38032)) (q (w 0xd0e00c8342848b 0x1092211c0190845 0x6420f44258032 0x108600c8420883f) (w 0xf521ecc01907b1 0x6422943d58032 0xf5e00c83d688a7 0xd12227c019089d))))) (q (q (q (q (w 0x6422843458032 0x90600c824088a3 0x1b821edc01907b5 0x642eb44d18032) (w 0x13d600c84f489df 0x6ba250c0190941 0x6424b41af87d6 0x141600c857c892f)) (q (w 0x11a2285c0190edd 0x642cc44698032 0x14ae00c86aa8a3f 0x166a2a3c0190d81) (w 0x64204455b8032 0x158600c86fc8813 0x1672253c019094d 0x6439f456d8032))) (q (q (w 0x6b60d6865c8afb 0x3c22ccc0190d5d 0x6435940f187d6 0x167600c87768b37) (w 0xcba2dbc0190d59 0xfac3c4432f8032 0x105620a865c8baf 0x14e2208c3eb0821)) (q (w 0x642b745398032 0x1aae00c870a8adf 0x3aa0efc01903bd 0x640ec40eb8032) (w 0x1ab600c878e83b3 0x1ef2357c0190dd9 0x6433246b38032 0x169600c85a48ccb)))) (q (q (q (w 0x86a35ec3eb0f81 0x6435a421b87d6 0x19fe1f5867e8d6b 0x1802360c019102d) (w 0x70432e460187d6 0x1b6600c87268383 0x216216fc01905bd 0x6401146e18032)) (q (w 0x153600c854c8047 0x188222cc3eb08b1 0x6438c46218032 0x161600c85848ddb) (w 0x14820b9c01902e5 0x641ca45218032 0xe0600c8380872b 0x1462284c0190a11))) (q (q (w 0x643c145198032 0x18fe1f5863e8dfb 0x1ed208fc3eb023d 0x66c32e47078032) (w 0xd2e00c834a8337 0xd9a0ffc01903fd 0x6436d43678032 0x1b6e00c87848cbb)) (q (w 0x111a0f5c3eb03d5 0xfac31b44478032 0x1a9e00c86a68c6f 0x1bfa121c0190485) (w 0x6440246ff8032 0x1c6600c88448e17 0x5ea0edc01903b5 0x64195417b8032))))))) (q (q (q (q (q (q (w 0x7f600c81fc8657 0xf9e00c83eb07cd 0xb6a148c0190521 0x641c642db8032) (w 0x600c8000871b 0x632393c019104d 0x6412d418d8032 0x640c0425b87d6)) (q (w 0x6600c83648303 0x190a1b2c6c30c69 0xd5424043eb8eba 0x156c1aa84cc8d87) (w 0x19ac16a8674899b 0xef61de86068e6f 0x1cfe319859b0c61 0x1fba048c0910135))) (q (q (w 0x1e6c1eb409b86de 0x1ccc30843d787b2 0x171a3a7c6330c62 0x64408f475b81a2) (w 0x1ccc30947658c26 0x1cce2b9840a8c27 0x184e32286130c8d 0x1dbe31a84710c5d)) (q (w 0x1b6a3b9c19109e9 0x9c06647778322 0x1d2c369844e8f03 0x147a369c3ff086a) (w 0x1e163d687838a2e 0x1e2627586df089d 0x10e618584390b6d 0x1042125c24b03c9)))) (q (q (q (w 0x181a079c0f30426 0x15bc3f884118632 0xeb43f481f1043e 0x86c31481910bae) (w 0x1962079c3ad01e6 0x8840d6421b877a 0x6c411681ac843f 0x18f40618654877b)) (q (w 0xef43c7c5f50baf 0xef60d880f3043e 0x18f43fe80c90b59 0x1e6a3d1c2930f37) (w 0xef43d183e502fa 0xeb40d8845f043e 0x84c0d6417d81e6 0x3ce0d880f302fa))) (q (q (w 0x171a0bec05f0595 0x84e31e85df018a 0x1942036c06d0ca9 0x1f242f8421f8ada) (w 0x6cc2054217842e 0x12b424685730aa2 0x202a0d9c1c5038e 0xefc32b43ad82c6)) (q (w 0x1546252804c877b 0x1e6e21086a30481 0x1e6a3d1c6d50a45 0x6c40d6479b8396) (w 0x6ec26081b88f5b 0x195405c85de8983 0x75c07a40b98bea 0x75e0c180e50492))))) (q (q (q (q (w 0x30632a80c10b59 0x2e410e80b103ae 0x88c30a800f01e6 0x195405e85c6801f) (w 0x3e2fa878f001e 0x89430383b70965 0x19fc317867d0106 0xc9400785970cd6)) (q (w 0x171a079c09d064e 0x27406387fd0166 0x2f411080f28167 0x165c11186150096) (w 0x31e04e80b3064e 0x64412781390b9d 0x8842e185c9092a 0xc9421f861508d2))) (q (q (w 0x181c00785d1076e 0xc9c2cb8223044a 0x3e06380b3013a 0x34432a40b3885a) (w 0xc9c05985c70c7a 0x31e06888188167 0x171c06387f90c85 0x89c0598212818f)) (q (w 0x2d2007c00f0bea 0x177a059c0cb044e 0x89c31e85ad0192 0x2d43eb80b2816b) (w 0xed437084268167 0xc1414983490cb6 0x1ff4190865300ee 0x88417a862880ef)))) (q (q (q (w 0xba4172865f0ca2 0x1854329807706a6 0x17d405b863d0446 0xc1405883210ffa) (w 0x6fa007c0b3001e 0x3c05c407781fe 0x1ffc2a7850a801f 0x1ca2059c6230852)) (q (w 0x7d425740b585a6 0x32e13e85988193 0x902079c8130d01 0x13ec1d241d78396) (w 0x15fc327427d86ae 0x1b7c29543498416 0x1e121d2c3b10e22 0xe7426644b3887e))) (q (q (w 0x142e1bb842089f7 0x107a1eac28707a9 0x1dec418457f859a 0x23c19182fa8b87) (w 0x9b6071826c811f 0x189a06cc0d90cf1 0x151a2e4c6350e32 0x30c324417782ee)) (q (w 0x19a6334869a8cff 0x82e1a4820b0c4d 0x19a21a4c6370ee5 0x19a6210842507fe) (w 0x10de1dc84370a8d 0xe22370c5490a3d 0x8ac0d64389827e 0x6616680188ee7)))))) (q (q (q (q (q (w 0x172c2fc804b094d 0x108c20084128b97 0xa241a24423884a 0xaf642482bc884b) (w 0x198e2fa86630b8d 0x13a419b86dd06cd 0x1c1430a4785892e 0x11fa3dac2370e32)) (q (w 0x67c3dd802f0052 0x6f40dc840f0076 0x187c2c986950dba 0x1e1428f848f0f6a) (w 0xa60a78609046e 0xdd41af8259083d 0x4439184f6805f 0xb4439482f305f2))) (q (q (w 0xd1a11bc29d05ae 0x1cd41e842d185aa 0xa341a3c02705e7 0x6021bac59909de) (w 0x60619f83d104b2 0xcfe0dd84a3014d 0x1222065c0cb0a31 0x1cf40df8383020a)) (q (w 0x20340ec44a380b2 0x5560aa80228b27 0xa2412887230b6d 0x122c25c846d0212) (w 0x1fc01680cb0912 0x151c2878031094e 0x2be05880ae8e53 0x12023dac2ef0575)))) (q (q (q (w 0x1cd2240c2670ed6 0xee4266476b804e 0x12ce17684b2899b 0x26a27dc3b309f5) (w 0xec416d409b8762 0xec603a866485b7 0x191c31987150d21 0x122a3ddc6930c3a)) (q (w 0x10fc24b47bd804e 0x1b8637087ee8f83 0xdc12883390115 0x9ae13587a88f8b) (w 0x5e0f2801703cd 0x6d629c81b5094d 0x6ca0f3c75508ed 0xd540fa854b0dde))) (q (q (w 0x77c2ad851f0046 0x1bac346840f0d1e 0x12f600984bc8dd7 0x64429c862103ea) (w 0x1aea3aac1c5038e 0x13a426a812f0e02 0x1bac35584690c42 0x1bae3468687101e)) (q (w 0x17fa380c3c3103d 0x30c2f8467f8cfe 0x30c32747a98c4e 0x8ec0f247cb8c0a) (w 0x11a424784951006 0xdaa3e7c1910a3e 0x4e409d415b82b6 0x8a40adc15b0277))))) (q (q (q (q (w 0x8a41b0815a8453 0xb0c172806482b7 0xd8632882298596 0x20723ebc18d0999) (w 0x4ee09d8607045a 0x18843f4c22f0c29 0x196409b86290106 0x10fc2ad87090d86)) (q (w 0x195c1df813b0246 0xd8209bc65302b6 0xd8604e81b100b2 0x9dc12e872d02ed) (w 0xe0428482510a42 0x1f8c11486590ca2 0x29404186290336 0x195c1df813b0246))) (q (q (w 0x9c016809d02b6 0x15840c283fa84bb 0xd8430a819b0c52 0xefc091825d094e) (w 0x1f7a0c2c15b0cae 0x194a12ec84d0fc6 0x4dc09d825d030a 0x7b40348098830b)) (q (w 0xfec16182cb03de 0x11b429040698382 0x36c034865100b2 0x177c24581fd0b8e) (w 0x196413382970522 0x14940cd87e30c2a 0x9742a386d705be 0x56c32b83bf0276)))) (q (q (q (w 0xb1c32840698ca6 0x131c0cc869f06ea 0x11401d819f0006 0x20c36085610cca) (w 0x151c24980690c52 0x56c32b83bf0246 0x195409d825d0ca6 0x9c2d68137030a)) (q (w 0x4ec18c8021005a 0x266119813a80d3 0x185431486210359 0x17d4050822f0456) (w 0x48c12e80690132 0x56c32b83bf0276 0xc0c047878e80d3 0x4ea047c22b044a))) (q (q (w 0x14b43f440998456 0x17d4047830300de 0x151c249813b00d2 0x36e0ad8657077e) (w 0xc14253878b09dd 0x194418182fb00de 0x1a42fa808f01b6 0x56c09d8657077e)) (q (w 0x36c414865481b7 0x14da06dc0690132 0xe6c32d836f0efa 0xe5c36a865f0caa) (w 0x11142d887ab1052 0x4ec047809901b6 0x8cc034815b0cae 0xc9441140698276)))))))) (q (q (q (q (q (q (q (w 0x217c30f408f85f6 0x68c130884e8133 0x14bc23b824507ba 0xefc41a40db89d2) (w 0x1b3c0eb41238ece 0xcb417941378356 0x13da09dc6d7004e 0x9bc00a829905ba)) (q (w 0xcd403c8343068a 0x5618685250dae 0x1e636b827f0689 0x9140adc4130841) (w 0x1e603c84f10b02 0xf6c1ec814701b5 0x666016847e830b 0x66e32080830c4d))) (q (q (w 0x7b625383470545 0x2412c847f07a1 0x9c03e82f1050a 0x7f6185846a83df) (w 0x1cd41ba82d90dc5 0xa340f64225804e 0x5220f6c5470a4a 0x1b2c0f981f5021e)) (q (w 0x17d2115c1d7081e 0x11416540bd817a 0x171c11380bc8467 0x89c11182290caa) (w 0x8a617282c2817b 0x1b8432c4259817a 0x8840d681390f2a 0x195c1b781010446)))) (q (q (q (w 0x181c08583b706d2 0x60c0ba811d0cb6 0x88c07a82150492 0x1ac07082e70cbe) (w 0x1ae16582b3084e 0x194c18580830651 0x2540d686610322 0x3740f8821d0c52)) (q (w 0x197c035817f01ca 0x17d432a842705ce 0x2f412c82230566 0x2e405882230c2a) (w 0x3042fa406b84b2 0x1ae113825900d6 0x18ba04ac59f0cf1 0x1ac3c740b98f52))) (q (q (w 0x3063e58682817b 0x16b42e382e504d9 0x18f42fa80bf0176 0x1ac21e80bd00d6) (w 0x17c3908212817b 0x171a05fc06b0596 0x18f42ef80c501ae 0x2fe03580bf011a)) (q (w 0x195431e80d1080d 0x2f405f80b100d6 0x344046806c81a3 0x1b603580bd017e) (w 0x1ac02f875b0c79 0x171a02fc6550596 0x18f42d680d7019e 0x162205ec05f00d6))))) (q (q (q (q (w 0x7041a840cf83f2 0x11ec33040d18162 0x5c4062851d0bbe 0x8c431e865f0e02) (w 0xbf416682e301a2 0x31606b85c700d6 0x210c23986b70cad 0xb34171833b0cb6)) (q (w 0x35c06282930586 0x2f402f806d00d6 0x176c05b85f080bf 0x27e04f869a80db) (w 0x17c03582290cc5 0x31633f867c817b 0x1ac02f80bd0f1d 0x2f6035866280bf))) (q (q (w 0x7f422781f90c85 0xb943c740d187fe 0x6b206bc06b07de 0x2fc21f82cb00c6) (w 0x1982031c0bd00be 0x23421d82ff064a 0x18c1e680c7070e 0x17e02f806b017a)) (q (w 0x8a402f406382fa 0x110403684d680bf 0x17c3c7406d8c6e 0x198a02fc06b00c6) (w 0x17c116806b01ae 0x7241a481ac80bf 0x1c0416580450422 0x18a4113863d0c2a)))) (q (q (q (w 0x1e92031c22d0462 0xd419587b9051a 0xc2c21c853f0936 0x14ac36f86b303f2) (w 0x129a01ac49709d2 0x892035c2cd0f1a 0x125c29786c105be 0x2f601684c4811b)) (q (w 0x2fe2cc83850d69 0x1de43e4835d06ad 0x151418a8309041a 0x3b4246851309fa) (w 0x35e1e58546818f 0x37600380090b35 0x178a070c2c109dd 0x9d415e40e5864a))) (q (q (w 0x146c12b80090022 0x151c28c84a709de 0x12cc21f83e70cd6 0xa343c082ba8013) (w 0x15c28b850d0e46 0x147c2ad84ef0b32 0x3d612883bf0a42 0x42e08484890971)) (q (w 0x12c208ec6a50cd5 0x5d640181398472 0xf8a034c0690731 0x5d437a417d80b2) (w 0x190c317861900b2 0x11a426a852b09b6 0x17bc1e485fe82eb 0x1a420bfc5f30c06)))))) (q (q (q (q (q (w 0x18720c1c6890772 0x11c434341c18772 0x4e439d41fd81ea 0x136c24b84e90d1e) (w 0x1a7c31d42118a56 0x842109c6770c4a 0x14b422c42158ef6 0x187c1d9861a843b)) (q (w 0x1da40fc83a48443 0x186a111c5f30182 0x12d42604227877e 0x16dc13d82f68453) (w 0xb6401684f68493 0x8c196815f017e 0x1f416f83ab0c72 0x1b5c08e819b0106))) (q (q (w 0x89212bc547004e 0xb7c31c8611065a 0x60212cc5470dae 0x1a4412ec3750e6a) (w 0x1852136c0270c46 0x924136832d044a 0x129c2a386d705be 0x18640c8822a844b)) (q (w 0x894321862f0d02 0xf1412b80210daa 0x135427985550a0e 0x8bc0a7843f08d2) (w 0xcb4104815a844b 0x75c1ff87930046 0x205410c83ab0c72 0x1b5c08e819b0106)))) (q (q (q (w 0x15ec23484f30a8e 0x18920adc43f092e 0x924079830b0276 0x1a0a10cc547094e) (w 0x18bc34086190e2a 0x8940ad82190c86 0x155428383c506b6 0x8bc21f846909e6)) (q (w 0x866010822a82b7 0x190433a86170322 0xf14117815b0c5a 0x10fc23484d509e6) (w 0x53413e415b829e 0x1b5406080d108ea 0x10bc17c85ab04c6 0x2e42d1829d0106))) (q (q (w 0x56c02f86510ba6 0x141c26d83c506b6 0x10fc04e85550dbe 0x96431740d18e4a) (w 0x99c148847e82b7 0x234013861d0dc6 0x9241368307065a 0xb425386d705be)) (q (w 0x8bc0d642258a8e 0x34639280d10457 0x87412bc2cb0ca1 0x11411780830daa) (w 0xc428384930c0e 0x10fc36085550a8e 0x7e40d5421d8c52 0x96632686230d36))))) (q (q (q (q (w 0x13a430a87150cc1 0x8bc12c863d0afa 0x155401884db0c0e 0x10fc3148083043a) (w 0xc141668330843b 0xd441a985070a36 0x20cc14985550a8e 0x874058805f0ca2)) (q (w 0x181a068c0d1087e 0x8ae018821d8456 0x20c2068c65301a2 0x3cc1fc426d8786) (w 0x18ca079c4670d02 0x1e2137c3bb0daa 0x1034102820905ba 0x18ec1ff830b0b2a))) (q (q (w 0x189c31c83ab04de 0x119c1e2835b0c5e 0x9be3d180d080f3 0x1f2413ac10f0451) (w 0x4ec27884d3048a 0x4dc19f81f503e6 0xc2c31281910396 0x20c1e1846707f2)) (q (w 0x9de0fc81368277 0x20c09d86830c32 0x193c18583f88277 0x9bc079813b0c86) (w 0xd6c13680790106 0xbe203cc0d108ce 0x8bc30a81030506 0x2e42d1829d0106)))) (q (q (q (w 0x27403c805f0ca2 0x3441e1860708ce 0x3ce13680d080f3 0x185409b81f90cc1) (w 0x9bc31e865f0106 0x1852079c0f30c52 0x18a432f822f05ea 0x20cc1498351060a)) (q (w 0x3cc058805f0ca2 0x3441e1860700f2 0x11402c825680f3 0xf0c03c821c81e7) (w 0x18ea03cc65301a2 0x34631c83ab0a3a 0xdb43cb86a3083d 0xffc1f283e102be))) (q (q (w 0x1e5c398841e8207 0x16442c684f30d42 0x7e4081839b089e 0x97c211410387fe) (w 0x19ac39b882d05a2 0x5ea09bc6750396 0x1cd4243413b8786 0x7d40f9801302d6)) (q (w 0x14e42b086f50d82 0x188c34a8191076a 0xb741ba417b8106 0x1e432d408d811a) (w 0x87602287a680f3 0x185438280ab06d5 0x1e41da86ad09aa 0x1e6329871f0c52))))))) (q (q (q (q (q (q (w 0x18e41d583c90c5d 0x169411d84f48157 0x23436042578322 0x1e603c822a811b) (w 0x36e14780db07b5 0xd12137c0f30d81 0x162213dc289062e 0x18ec2ed820b0636)) (q (w 0x9f61ab87788417 0xa0e1bd84290a9d 0xa16347840f0c49 0x4ca148c735003d) (w 0xa6602a82978fb6 0x12e43c886f30981 0x9dc05284ca853b 0x2742d385bb0396))) (q (q (w 0x1c7c2d486d50b72 0x98436f86d28567 0xa0a15ec4eb055a 0x16543cd82dd022e) (w 0xd12141c3ff0f5e 0x27404742c18866 0x504146855c85c7 0x134432e8345055e)) (q (w 0x79413d87e708aa 0x1bc26c86df0dae 0x79c27484eb09e2 0x644220838b0f2e) (w 0x1f9c22941e783f2 0x13640a48587028a 0xe2c08a8139038a 0xabe03781f90882)))) (q (q (q (w 0x14f4265813d0531 0xe2c03f807b055e 0x1c3214cc1e70322 0x151428a831306ae) (w 0x9fc027848b068a 0x29c2968027005a 0x137424986d70dde 0x84414c825909be)) (q (w 0x1a6c220838b05da 0x29e01886230322 0xb542a1851104f9 0xc4c0598429049a) (w 0x1b5c3a5827b065a 0x13c42b586df0d42 0xffc27484eb09da 0x9fc26282c08167))) (q (q (w 0x1b5c0f4832d005a 0x161c2c784950afa 0x51409e844f0b22 0x1e5c39d81150292) (w 0x7e41ff80b30f26 0xe2c176835b0c4a 0x122c21940b38882 0x1fc03d805505ba)) (q (w 0x9dc26587af0b2a 0x19840fc83ff03d3 0x110401880b30396 0xcc31482e3014e) (w 0x1e41e2871f0566 0x1d415e403386b6 0x1c543d7879b0b2a 0x12940fc83ff04ee))))) (q (q (q (q (w 0xcc34086830c32 0x1c7c314844105c6 0xb42019c07905da 0x627880010dae) (w 0x6ec14e803d0ee9 0x1064063819f07ea 0x5a40b583a70ad2 0xb642b184d50df6)) (q (w 0x1c9c207836705ba 0x125c2348555021a 0x18e41da87d90156 0xeac308862f051e) (w 0xa3c1da8000807b 0x1cc03881988003 0x128416e831480e3 0x121c038876b065e))) (q (q (w 0x81c101816b0f3e 0x176c00081d7048a 0x18441d5803d0c6e 0xbb41ad84490e3e) (w 0xa3c31c838b00f2 0x601986350c5e 0x5cc27488470865 0x11c424b810d05ba)) (q (w 0xa3c00086bd0c76 0x18e431a862f076a 0x7cc1b340018066 0x125437d8139095e) (w 0x15540b3816902d6 0x6441da86f508d2 0xf622086230d2a 0xb412a84a90a05)))) (q (q (q (w 0x15340f9831f0e46 0xe9c2b4841d06ce 0x158c287816902d6 0xb7416c817309d2) (w 0x16dc2be85470e4e 0x196c14783b508e2 0xbb41ad871f007a 0x110401980790716)) (q (w 0x85201ec4490002 0x188c34a869b076a 0x7e414140718882 0x187c36e869703ce) (w 0x1ce1c580710882 0x72c20d844d0c49 0x6440f98228814f 0x5ac053861506ce))) (q (q (w 0x158c2c384d502d2 0x11a414282dd05b2 0xed4238813b0afa 0x1c7c0388073051e) (w 0xcc03c838b06b6 0xf601e80010882 0x7d40f9816b0451 0x1f640eb86f500e3)) (q (w 0x1c7c30c84a50322 0x15f423484e909aa 0xf433e8681076a 0xd6c01980010882) (w 0x181c11787728003 0x11b2000c0010062 0xb429784c504f6 0x10ec0658497094e)))))) (q (q (q (q (q (w 0xf604784148067 0x5ac3644073813a 0xed4053c6f502d2 0x20a4000863c8157) (w 0x20a42eb8079013a 0x432000c079013a 0x18e43178635051e 0x1e404e88228167)) (q (w 0x19841dd85ec818f 0x18a432f86550cb2 0xf2c03c80c7064a 0x1a0a063c3050002) (w 0x30c19283bb019e 0x2e42d1802b0b56 0x1e404e8305018e 0x6443a140018002))) (q (q (w 0x31e31c86230bd6 0x600082fb00f1 0x75a067c1d10291 0xb64223407180e2) (w 0x43613d832d09fe 0x792000c0010c79 0x6d42a641398252 0x125c274807503ee)) (q (w 0x66620986b48277 0x18640dac0ab0cf9 0x401e41bb8c5e 0x129a000c09d00f2) (w 0x13c245403d817a 0x20c201ec03d00aa 0x27441440bd8fa2 0x6a2000c00100f2)))) (q (q (q (w 0x1e632880450592 0x81e36e81cb013d 0x8a631685750c5d 0x10fc335812110b5) (w 0x18bc01286108243 0x2054112424d8c72 0x93438f86170c32 0x1b5442885470a4a)) (q (w 0xec2126c001087e 0x1c7c308425583ee 0x4f401080ce84ef 0x1d42a681fb04aa) (w 0x13a42ec80310efe 0x21442348495092e 0x188c30c83cb0002 0x1b5413b871f0e36))) (q (q (w 0x1782010c3c5049a 0x1544063813b011a 0x125c27481b10452 0x11a424a85470a4a) (w 0x2361e5800110a2 0x1e8427a813d0909 0x56c20781d70d86 0x18cc1d586311036)) (q (w 0x13a40d8862d0c72 0x154c28f8549092e 0x41e588510aaa 0x892046c08d0126) (w 0x33e2a385250106 0x6c406782190ce9 0x147c247849709d2 0x33e01881910796))))) (q (q (q (q (w 0x33c34087d30431 0x125c274808d0322 0x274428851f091e 0x1092067c0010796) (w 0x3b424684fd062a 0x67c1f9415b8406 0xb640ad820d0802 0xcb407087a10286)) (q (w 0x18c440d840f03ae 0x112431c862f0756 0x125c29784e90362 0x214428f86ef0a92) (w 0x13c37b419f8796 0x7d407e810504d6 0x1b2c1aa81e303e6 0x17942f3881103ae))) (q (q (w 0x125c27481b1018e 0x11a424a851f091e 0xc941e5813b0322 0x154c067819f05f6) (w 0x1b5442883cb0aaa 0xf1422480010042 0x18840ae86068043 0x12540c88083049e)) (q (w 0x70430d40c788d2 0xc1c3a68172819f 0xf742b4832d051e 0x18d431786390166) (w 0xdbc24b85630a5e 0x18d4318883d0c5a 0x8422480010c72 0x188a059c43f0716)))) (q (q (q (w 0x1fa430341739062 0x5ec33a419f8062 0x574310417b887e 0x3dc005810f0aca) (w 0x57c0f181f303ea 0x103c0e581d70d96 0x644014860702f6 0x13a4010819f0362)) (q (w 0x10fc28f848f092e 0x19bc059815d8002 0x862059c0210002 0x1c7c014861f0132) (w 0x147c247857d09d2 0x2ca014c0010882 0x234308409985c6 0x1c7c0ae80990892))) (q (q (w 0x40108099101e 0x72c3ec80708043 0x1a1c30d8191081e 0x147c247849709d2) (w 0x274047802080e3 0xeac285838c8043 0xffc086871f0c22 0x14bc31c863b0c62)) (q (w 0x8435e84970af6 0xc4108408d8002 0x26634d8623011f 0x7d4087810102dd) (w 0x6440eb86cb03e6 0x118a059c68b0c4a 0x1e4c0aec44f03a2 0xffc13d81f90e76)))))))))) (q (q (q (q (q (w 0x1c7c04c82850166 0x14bc27483c5011a 0x147c24784970b0e 0x41c580210d7a) (w 0x113c0e885ae811b 0x1cec347879308a2 0x1a0434183ff03f2 0x13a42c3808d0c5e)) (q (w 0xe2c01086bd092e 0x8bc113408d878a 0x181c35e85950396 0x7e439c83ff0786) (w 0xa0a04cc7470ece 0xefc30d81e70396 0x264091826d03f2 0x1d1c3b387390da2))) (q (q (w 0x8435e8001011a 0x8443d8408d878a 0x2ce11786188133 0xb6416e844d0841) (w 0x1aa42b1857b0b0e 0x20f41b783ff092e 0x18e431a863b0c62 0x8540b941238d7a)) (q (w 0x5be34a88410ef6 0x5bc33785c30051 0x23400081230cc2 0xa601086bd0716) (w 0x1b7435482dd0899 0x1c42b185870626 0x7e424b846506ce 0x5bc014866f07fe)))) (q (q (q (w 0x1af400081230cc2 0xa6046838b0042 0x7e4303879b0165 0x1a0c3ae83ff06de) (w 0x18bc34086790cfa 0x84000808d0052 0x236264810c8053 0xb6436687c70b6d)) (q (w 0x3442108209104a 0x6c40e581d70f42 0xfcc021808d032e 0x1bbc2a98793005e) (w 0x13cc36b857b0a92 0x167424b851f0aaa 0x1d7c12d83ff086e 0x18cc31d86311036))) (q (q (w 0xa92021c6bd0c72 0xaac24680c70a2a 0x7cc0fa80f7009e 0x13d439e83f707e6) (w 0x75c3e487a102be 0x189414281910396 0x13542a486ef0e3e 0x96c1aa851f09e6)) (q (w 0x1a2c34d86930c56 0x8401480430d7a 0xe7c1c8408d8002 0x3ec2c940b38252) (w 0x15bc03f807b0316 0x1a44303860f0e16 0x121c1488148818f 0x188c12c81c500fe))))) (q (q (w 0x2cc063814f045e 0x124c24a8553022a 0x11a42aa868f06ce 0x1a440c180d706aa) (w 0x7e41e286bd0d12 0x840148043011a 0x73c0ae40c78002 0x11941b38587062e)) (q (w 0x35e0fc84970d1e 0x1f8430d802f0d61 0x72c0e781d103fe 0x161c2a483170626) (w 0x11941b380d70af6 0xffc0fc84970a3e 0x1af 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1117019714067316767),(1,220453289410566),(4,37222805977144337995595757248441475094),(7,9335047883686570516513),(10,583944648542483942448531215127709223108614),(11,11585104750433446281227),(12,63144820787388595494868766628679999520),(15,117578587760862821385158673),(16,5132063715690288451751299764191263),(17,4501500985682027741216),(18,126456119107681),(20,5030619481231008679744416130531359),(21,1008911880251736097),(23,931039112868096019909816631369),(25,309518258860444666932060479510),(26,2535603291075083553396387932799002),(27,12618090917005437362198),(30,1012671828431488749890145869834),(33,343045836670828661271005824705109609103392),(38,792349332072929274772731658272),(47,1761313),(48,118759537975382),(49,14429708445),(52,235),(53,64984264305285192696979482),(54,7084387480704832659489),(56,326709291240680383064624547464479861334048),(57,1117013116594307103),(59,11437229051170372370439),(60,1013357198849597463),(64,1824007878944710662),(66,1824007880823758854),(67,36270136028414079079350296),(69,3320675159090416279570),(70,41210611604508804745701586438658981919),(71,20771662172870414424593082452128563231),(72,544759510679549847462653173900),(74,8486511185786645037089),(75,128655343706227),(76,2765530623046304111726179550513606025279815712),(77,108203325485551235583762470),(79,623996741834561727563032961079),(83,302091525798613362980736466975),(84,5131994360217860290335979614961696),(85,36876406755173263250554911),(86,1013430876934234265),(87,87421510402081),(89,896306371875979284963266093101),(90,240187873967672310616557764614),(92,8265006138415519318049),(94,1085491219281666206),(95,4888496506250583131789370822426656),(96,9298167925029865488417),(98,8855446067260836151329),(99,337600155522679152758876947374985303031839),(100,33798608175557174692189309417594665587418964836392),(101,36876296218839954135187478),(102,34759827421229969580310534),(103,1053968768856612918),(104,5111781296415008845467039111512122),(105,777502512753720606170252984367),(106,1139534415279677597),(107,175120599280915423076524817561096713913671549704208415),(108,1053968771675185248),(109,560846487607681654054097487066364522102816),(110,63229100089351),(112,5131751723667523013982025326985248),(114,9335061429124296605724),(117,911232676665532743879649370157),(118,222104838832168),(119,9335169526511208620205),(120,9298280541413661409395),(121,3691241495),(122,302092130003412884396532039711),(129,40047212423740036742148711811555745824),(131,14462490573459618586630),(133,30829305680793252013359110),(140,13208364209366475677737),(141,15503638702),(142,8265123232001669980187),(143,70730646814484620961644594),(144,856722215074679958388804870170),(150,32340684347767820887670790),(155,2305136713789156526455048811058514265880364059068893331488),(156,94905178327220524782338093),(157,302090617444014661576664801309),(164,33851841631294956146851856),(165,1139544862251368668),(166,11585104777371481120794),(170,36876296074707171188989984),(172,11142342363015744405542),(173,58487999416263542282847056395359223837),(184,1116998272919207993),(186,20463164047372023195494229843752016781860812357663),(187,4501500997778400657430),(188,138554170097787),(190,93695994163116321102151711),(191,41210936123061255501018877176689459230),(192,117270305990111507761553497),(194,4594454426482128110011166614115221506466644000),(195,20771641892937597656682705808196436000),(198,20605508673396997746089834442092003366),(199,11437373171306787553299),(204,166077901902756470271189701071039401173036),(205,8043645209524696244251),(206,9335106467317379678331),(207,442399),(212,83566574952471),(213,11585073225236054728730),(214,12483739762),(215,1139547061006073971),(217,276899572657913807822009606113265437879921182104805420),(218,4868332938889780317985252242096159),(221,4868332958235766528525517476593695),(230,702645112874147868),(234,1139534415279661201),(235,11806461178467179749408),(236,4501500976335574876198),(237,20771662185250721548705084320420102192),(238,1909594969066029115),(239,4501500985682296176672),(241,2474726338101368112152282130538518),(244,11419342051820731144868303465662914137465311985695),(245,6369300574202904886927544151261210),(246,20273059685200515455463370062140006426),(247,6774597183748183335187826927198235),(254,4868347794170952862954485136490527),(255,114852565098911132379734061),(259,41875712499088503712552542970529128503),(261,5111642645316113074090306804916282),(262,37478951172067865624117276),(264,20771662172870414424593082452128677920),(265,5801393134317497750423480742182943),(266,20771662172871321266716396897211703328),(267,767579045237236939775961128998),(269,15704899695),(270,14496219159),(271,963833549088841816),(272,1080990366620835894),(273,343041848662228659143744038632395506982942),(277,12483182623),(281,1761303),(283,3858483556861185569314333096933205814076915718),(287,11806425149670160793647),(288,1441187618913452064),(289,7870515857365382818178954634428448),(290,1441187618644951072),(291,50180588056981378485435856691575013382),(292,856691383481701992383620841498),(293,52177229451551811563455633873460150302),(298,36876296074708820120821789),(299,2474738731102397811059292801024022),(302,166076074112818028832612196086585281929226),(309,109412288176132714901495819),(311,4058693556221476339743),(312,109412288176132714901774413),(313,4612231017211802509372),(314,51509653781110971594074648733632790567),(317,1585335794821341216),(325,1657393389933232205),(328,963203790937091816129009164298),(331,32038231518424478720802822),(333,1139534415279685789),(335,104584701519101029102379027),(337,104576326562183575138197530),(339,93696215650149293718151206),(344,37480722275687667310362664),(349,1540287703315832914),(351,4612235519710843895837),(354,136903627317398),(355,14429634649),(365,8295815049779761492790896289447968),(367,1585320401255899168),(369,139102919278623),(373,16711950551),(379,12765696388745191309338),(380,12765696388194831515674),(384,139102919041178),(407,29319845686869884500394006),(409,1035914781552861214),(411,11806425149670160719904),(412,12618090908207934595091),(416,13208413754460270772294),(418,1585320401323032608),(421,4501528034771206815794),(433,13208413754460270542886),(434,8855301948774091194429),(435,4501500985682296242208),(442,2474726347773955404805221015347223),(446,9150593984536695742522),(447,1751932692720738310),(449,1819518574713471015),(452,32038784983802034270830602),(457,856730678146176985348222976092),(458,4501501008774590709802),(466,4612235519711515476028),(468,100612897775665),(469,9150449853955188408377),(470,3991996744684526853887849068695395747932504102),(471,563013732679901244),(478,1884271),(480,12281831527),(484,302093943761077187813008932896),(485,15704481907),(489,16980582514),(490,13577744952702140252264),(491,61146921975066266677517461295383052332),(493,13577312605488242360368),(495,1080992568462663776),(501,623994323614014674710999457824),(502,52178486683627208446127590441239322671),(504,136901546647641),(516,931043344219167655751412547668),(517,7545972485668694533214476156960818),(519,36876702105743724370067488),(520,376862),(528,1693419988130267192),(531,1769558),(533,11142297321521979711530),(534,1581086),(536,1121523865060548665),(537,1837537373954220104),(540,4612181467718820167712),(542,105563720744993),(545,111829881547431942942285874),(551,14020088513050675347516),(552,14020088513050675216444),(555,13577348635934797389872),(562,20771662187725694564097852912955555871),(564,28992028782),(566,1837521980254511180),(567,37783433363960438070706205),(568,549501283456450592),(569,4501550551669362327608),(572,7084369466306188484638),(574,13651153631026661179442),(575,213856219643910),(576,60487216347536200234655371812932378700),(577,216055242899462),(579,213308745809960),(580,222652312666118),(581,224851335921670),(582,224853617901608),(583,3449143),(584,3481969),(585,3514655),(586,3547451),(587,27716960366),(588,3186967),(591,3318043),(593,51509958133631061579194132508788801546),(594,9150593972441799458873),(595,4501500967538407981078),(596,216057524879400),(597,33853944816841031007174696),(598,220455571390504),(599,503638508551674704137285194055959592665128),(605,3186987),(606,3910943956098768789544),(609,3547439),(614,4501523527323087593514),(615,36876296218827307939725343),(618,3547447),(620,3383611),(621,3416379),(624,108202919603130169624551471),(626,108202919603130170765402159),(627,11806479192865622130736),(633,3547457),(634,4501500980734158323734),(636,218258695880776),(637,37783433386487233576230954),(639,224306009833544),(640,3285347),(642,4501550553319099531320),(647,3514703),(649,3318099),(653,3514711),(655,28186722414),(656,549495785294323734),(657,1917039),(658,3514715),(659,9150422813657874776121),(661,27918286958),(662,10551929453568162258970),(665,16108044399),(668,4501500982933450014746),(671,4612181467718820233248),(672,1824024375511933004),(675,28723593326),(676,3449191),(677,3481959),(681,3416427),(682,228711304478830),(683,10551803340134145040406),(686,33853944816845430664527916),(690,17833574498879822037737478),(691,13577312604388663763017),(694,517970588104065111),(695,481918149437308975),(700,7627097171416228316220263823319101),(703,1693472765024043112),(705,2535603294400330632715353228902465),(706,11806208973589243494429),(708,4612231017211601059900),(709,8855419042361449373723),(714,309521886338902306919098548256),(715,1008911880251703329),(716,4501501003276361531424),(717,517972787932479526),(718,4501528034771206946898),(719,8486367051903113371681),(722,4243246565901516333082),(725,8634085138376321482785),(727,33853944816850376856051752),(731,4501501003276629966880),(734,7870322675248434876053174903758886),(735,1558304301117038618),(737,6752071343057886732320),(740,594269254159062300616053612576),(741,4543650986214071001489685440888858),(745,8265123235304366096417),(747,123158187483167),(759,9150449851754554531870),(763,7505070978810781734718419558088734),(768,837756400364838942),(772,131956831797359),(773,131957100232815),(774,1080943079768596527),(777,7261682063566002567025611843829807),(784,36876480744811541320515610),(799,7505070978810781986962331767668786),(805,11806740428032691339296),(817,105563720712225),(819,9150666047630171045977),(820,7626810007714493832351594782195768),(823,16108011631),(825,8634112177563386011744),(839,4612181450124486377504),(844,8486322015906839584791),(846,8486340029205837258813),(848,3449209),(851,8276094657397199660131296922034205),(852,4501550553319300980824),(853,1860049875204104251),(855,11806208971939372072977),(856,3099395317540793450536),(858,4501550550020161994808),(860,3547423),(861,166076073260862730549727001544008126251014),(862,138550948356211),(863,11806425149669892284448),(864,4058693556219932827670),(866,1080992564033478686),(867,131956831281259),(869,11437526296992653131814),(873,63140865400600210088290008187105935388),(874,16980517099),(875,3514721),(876,4501501000527783804954),(877,4501487471584208085018),(879,3416445),(880,36876480744837932888416294),(882,131951999442974),(883,8633787858466026315806),(884,235308374245486),(885,179610698221419089780050830615446513615955921777934342),(886,33248817612566334175174681),(887,3449203),(888,8486484158686758821927),(890,302090617444014661577738551327),(891,1918659564040838266886),(892,9298275992726473170974),(893,3416435),(894,309518258860462696725544697887),(895,792356587177400500631468638240),(897,15089945594790259646513),(899,13577312605488510738503),(900,3481963),(903,8486511180284925698087),(904,14020088508102268911676),(905,126456723005504),(907,8634112159971199967296),(908,4501514496480909844512),(910,1581087),(911,1499167),(912,123709756252314),(913,1504262754923028550),(914,1425439),(915,36876702105761318703857696),(916,166076073909969163717558677564154389381138),(917,13356005721448725102666),(918,27506272503542194532073478),(919,563012083009781840),(921,8113879954570941305084999192969266),(922,1751930493697449994),(925,11806479192865622130720),(926,11437373169657520209951),(927,70730646787462470421659686),(928,1139534414742790297),(929,94905178138068790072827933),(930,126453501779999),(931,126456320352314),(932,1080983763846643793),(935,7261682063565781206096727329161263),(936,96768767647783),(937,96718234826095207838384153),(938,20273059685203234579227733054139514906),(939,1085491220019650705),(940,3357685765020355649554),(943,1053968769125048378),(944,9298239982621621100591),(945,13872496542763753201720),(946,579425458704555253046377447483),(948,9298167939323516395550),(950,4612181450124486393898),(951,72543814155959379167756320),(952,1080950778497736734),(955,36876480731300742438445082),(957,4612194960923368480800),(961,23019339886),(962,41210936123061254172799243080008327200),(963,225331384385906642155947089938),(964,11843372712352948256828),(965,14429134871),(966,14497275927),(967,123158188507169),(969,11806479223652350337056),(970,12483256435),(972,16712081639),(974,16711999600),(979,14496743510),(981,16711630971),(982,12483182647),(985,128658296397926),(986,103366958025214777635823691),(987,1585329197751697440),(988,940931148534693687421135396896),(989,6490995069910369124448569723273248),(990,224852208402438),(991,309521584070535900715809177632),(992,227063781810286),(993,111830139842387969061642295),(994,6936868841790956772224536146042902),(996,11437499272096421175334),(998,139102919057565),(999,2474738731102397811059293405061142),(1002,13355929156955920621615),(1003,2515320882982958146418694599032870),(1004,36876702119254523252170784),(1005,164378196393990),(1006,1035945574924869696),(1010,123709823385689),(1012,1433654),(1013,1080966171660525626),(1017,4501514496481178279968),(1018,1080963972637270070),(1019,1135033558256771143),(1021,9298276032309361516649),(1024,111829881506892948957519927),(1025,11437499272096421175318),(1027,13429788193594314154028),(1028,33067857356890393903682108738036617828836317675560),(1029,59485386977859241573331484035313369126),(1031,131957100691567),(1034,8043618185727237677083),(1037,8634112156672665083962),(1038,1294383),(1039,1302574),(1044,123709756489886),(1045,91277847448039477437923375),(1047,1139540462795194525),(1048,1499182),(1049,105562780213279),(1051,8855491099955487432747),(1052,856691383666142408773032435743),(1053,1531950),(1054,1080990366889271354),(1055,16980386011),(1056,1117024664419237999),(1060,28110587807869520008265734),(1061,14630740027),(1062,14631256187),(1064,15705358447),(1067,9298023770806375309376),(1069,104576584920183399508426778)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575404,get4 s2575404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x35c06781cb03d1 0x7e406383ff004a 0x10c35e83c5011a 0x23600080210052) (w 0x19a2012c0250d35 0x72c27a83c90f16 0x1fec01286250322 0x125c2bd869b0d2e)) (q (w 0x159c2194025901e 0x1c4416d839d018f 0x158c34486910d2a 0x33e40784970b0e) (w 0xba06bc1870d19 0x9cc34386b106aa 0xc5c189814501ae 0xffc3c98465089e))) (q (q (w 0x1a3c39d8115019e 0x161c2a4802503f2 0x125c28f84e90af6 0x4021808d101e) (w 0x9601480210d7a 0x9c4021c2a90d61 0x1e4c01781ff022a 0x15242a983670b12)) (q (w 0x1674274857b0b0e 0x147c2aa81f90d1e 0x36434183ff0d56 0x19ec31786810cf2) (w 0x1af401480250ce6 0xe52010c0010042 0x102c0f08391100e 0x7d4246855f0aee)))) (q (q (q (w 0x9628f86ef03e6 0x9408b810f0dc1 0xa61aa83670046 0x124023801d0911) (w 0x3b42438149003e 0x7e0d48802803b 0x1702023c6d50cc1 0xa4c00d4049845e)) (q (w 0x37c3a0883f0122 0x12400dc5df064e 0x1c94000809d01de 0x7c401081cb03a6) (w 0x7c3f4404983ee 0x3bc00d851f091e 0x4ac404401b813a 0x179c2f2808d86aa))) (q (q (w 0x16d404685b28123 0x58c04883270eae 0x8c00d860702ca 0x7dc0f981f50092) (w 0xf1432f802103e2 0x42aa8553008e 0x65437b401b8c52 0x1d0c09e8013000a)) (q (w 0x124c2ef82550aae 0x77c23484950a8e 0x1261b381d1039e 0x1fa430381650b59) (w 0x75c02483270eae 0x13a4314801b03be 0x214432f8021092e 0x6e33080470002))))) (q (q (q (q (w 0x115c1ed81470561 0xdbc0e781d10472 0x15e432d404786ca 0x117422f83fd0736) (w 0xe2c32b8047064e 0x192c2ec404783e2 0x183400e404986ca 0x10840ea85d106ee)) (q (w 0x2a41fe82cd0ec6 0x195c024832708ba 0x125c2bd84e9003e 0x147c24785470926) (w 0x7d40f981f703e2 0x1f94054401d8046 0x742ef832701be 0x15ec2b181f7008e))) (q (q (w 0x12f412a401d892e 0x1261cd83d4808f 0xc9c07181af06a2 0x5a42d08047039a) (w 0x17341b7816d02ce 0x73c24b85630ba2 0xa5a023c1d103a6 0x4f40098005032a)) (q (w 0x9542ab874302a6 0x11a424a85470926 0xb9410f8652811b 0x37c1a7883f059a) (w 0x23432b85df064e 0x741b381df008e 0x400d865f0716 0xf6a00ec6290042)))) (q (q (q (w 0xa1c32b865b06de 0x8e42e385df0e82 0x7dc24b856303a6 0xd7c0068106808f) (w 0x5ac04d83550952 0x1a742f3836f0d7e 0x124230400d86ca 0x1d8c16683fd069a)) (q (w 0x196c32b836f08e6 0x13a400f800d064e 0x123c24b857b0ac6 0x7dc0f8851f0a92) (w 0x11c01181f503e6 0xb34239865a801b 0xc9c06f834f0cae 0x7dc023800d0bbe))) (q (q (w 0x18541d4865a801b 0x7400681df03ae 0x6c32f80210c52 0x1984000849709d2) (w 0x1e54000801b0cde 0x113c08a85ae801b 0x7e4347873b0b12 0x197c1ff87930c52)) (q (w 0x10d424b84e90b0e 0x6e1c583c5001a 0x173200ec7890481 0x7e0e981710782) (w 0x24c0a680830da5 0xa4c13080e90aba 0x1b7c350834d0842 0xab413c834f09b2)))))) (q (q (q (q (q (w 0x13a427584ed060a 0x1cec2ca801d059a 0xcf404e801f0f7e 0xffc1c583c5086a) (w 0x39c3a2401f83f2 0x10d408182cd06a6 0x11c1498744808f 0x3400d8629003e)) (q (w 0x6e32f80010042 0xfa41a6836d0afd 0x11e1728650803f 0xe6c00f80bd0c29) (w 0x57c0e58305089e 0xd9c2c4857b0b0e 0xffc21a84970d1e 0x8432f862903f2))) (q (q (w 0x6c428800d013a 0xe2c04c401b8002 0x18e421a877b0c0e 0x1c1c1af401f8d2a) (w 0x9c420184ff06e2 0xd541d283af05b6 0x45400f8691073a 0xd9c248854b0e12)) (q (w 0x21040fc81dd0d1e 0x10d434486390d2a 0x3b42a08060803f 0x149c0e883a10746) (w 0x10842c187930756 0xdbc16684e90af6 0x20f431a86a9092e 0x1261ff84350c62)))) (q (q (q (w 0x45430a85c30955 0x9e41b381cf0396 0x161c22781450b12 0xffc21a81f9092e) (w 0x10a030c68f003e 0x1a1c1aa859d005e 0x9e40a28061073a 0x152408a81cf089e)) (q (w 0xd9c2c4857b0b0e 0x10d424b851f0d1e 0x7c02481f907fe 0xbe00680010036) (w 0x7c0e5822f0441 0x1d418e40438c12 0x13e40a685290106 0x10841e382610aba))) (q (q (w 0x13b413c84d90d42 0x165400e82ad09d2 0x1b1c02187bf0e76 0xffc02481f9005e) (w 0x3421a801b003e 0x18f40008021067a 0x1d418085dc801b 0x6e313806f0336)) (q (w 0x7614781ef0f6d 0x7e31480830ca5 0x7a010c32101c9 0x1aea00fc06f0606) (w 0x1bd4013816b02d2 0x10e11984a6805f 0x10c328852d0c29 0x10e38f85470926))))) (q (q (q (q (w 0x10a024c2cd0151 0x7e314884b003e 0x3600f800d00e5 0x22a00fc06b0a7d) (w 0xef201fc4f5007e 0x922006c00d0002 0x10e38985470a4a 0xa7c01b8057046d)) (q (w 0x146c287856d04a2 0xda030c5470a4a 0x194434486750146 0x1ae02f85470a36) (w 0x194a039c0010cad 0x17c328807300c2 0x3404e806d00d6 0x28400640618002))) (q (q (w 0x41de806080d7 0x148416b872c80c3 0xbe4051802d004e 0x1e1a036c05f0ca2) (w 0xbbc15d817705ae 0xa7c188830f00da 0x9442a385250a36 0x1022045c05f0ca2)) (q (w 0xbdc14a82630a82 0x149424b857b0db2 0x14042b985430a8e 0x1b42a087b4811b) (w 0x143c2a1808d0e46 0x9442a385250a36 0x1b2046c05f0ca2 0x9442df82670e46)))) (q (q (q (w 0xd8a036c05f0ca2 0xb5c15a872d000e 0x2662eb800c8123 0x17c32880a30a41) (w 0xa4c1a982cd0137 0xf6a051c0b11066 0xb341438473047a 0x2c4193829b06a2)) (q (w 0x2341ac40a986de 0x151c292850f00da 0xdbc05487f70682 0x10f402f86510cb6) (w 0x152424b8563013a 0x28c32d406d8a3e 0x236006809900e6 0xa2c13480910135))) (q (q (w 0x125c2b1805f0ca2 0x1b6428f854906de 0x1b42a3852505ee 0x1cc32f806b0146) (w 0x400680610132 0x28c036808b011a 0x197c030809900d6 0x194c000800d00e6)) (q (w 0x36000884d077a 0x3404e88290131 0x1863cc800d8c7a 0x1664035c11d0b95) (w 0x162c0f6406d8c2a 0x1fd4039c28f0e92 0x1eac0188607045e 0xc438f81748117))))))) (q (q (q (q (q (q (w 0x1494045811d0242 0x1eac16186510a8e 0x1aa045c061001a 0xb9c38f861500e6) (w 0x18400687ab013a 0x1640cf406b8116 0xb3403586510012 0x2ac40a40098116)) (q (w 0xb34173806c80d7 0x1c7c3d5809d0586 0x14b2036c00d0012 0x18b431a8611003a) (w 0xa7c3ac883880e7 0x151c292851b0c2e 0x14b4035858a8117 0x125c29780730116))) (q (q (w 0xb3c2a3850f0926 0x19440dd859905a6 0x1eac004871f00da 0x912004c061001a) (w 0x2ac338406b82d6 0xd434b406d8c2e 0x1d243f58083051e 0x1ae0e3806a80e7)) (q (w 0x153c07680eb0485 0x1f43dc808108fe 0x1f4079832e80fb 0x1b7c013806b005a) (w 0x14d429884f30922 0x184418583450a76 0x1f61ad863b0c6a 0x10e434b87ab0155)))) (q (q (q (w 0x1cc20b807d0c2a 0x18b2039c7ab07a6 0x243d5807300da 0x2638f800d00c2) (w 0x18bc335826f0c31 0x4c2004c71f0012 0x5042ac84bb0062 0xb7c013838f0902)) (q (w 0x155429783950aa6 0x206c31987c104ce 0x109a036c00d0f56 0xb342a3851b006e) (w 0xa3415180a50a7e 0xc2c2a384390a4a 0x1ce3d586310c76 0xebc39d836d0861))) (q (q (w 0x18b203ec1f90e5e 0x57c3a8407380e6 0x1d5437a81eb0372 0xc431286070322) (w 0x147c2478083003e 0x19da040c469092a 0x1942045c617011e 0x20c01a82130102)) (q (w 0xe2c36a80730116 0xd63d585470926 0x14b4166821d094d 0x18d4308876f003a) (w 0x124c24b852f0c5a 0x763d585470a1e 0xd432d82c708e1 0x1b04022800d0f56))))) (q (q (q (q (w 0x185c05386708103 0xb3c02880b48117 0x14328885b03fa 0x22c36080830102) (w 0x151c2928035003a 0x1c7c004800d0f56 0x112403940358456 0xf14006862d00da)) (q (w 0x4cc0c0837480a3 0x1cd424481f5097e 0x92431081ab009e 0x1430a8031004e) (w 0x151c29280830d82 0x343d58469092a 0x1baa018c65300a2 0x18540d581f5005e))) (q (q (w 0x140418469092a 0x7404587ab0d82 0x2400687ab0062 0x972004c0350e3e) (w 0x1a4c3128393004e 0x151c360801f0a4a 0x20c3d5809d07a6 0xf4c109401d8c52)) (q (w 0x194437e85470926 0x194c3d58629003a 0x1c7c00680350012 0xfc25340098caa) (w 0x33414486a6803b 0x5dc01387c50916 0x14b401682d30672 0x184407a825100b2)))) (q (q (q (w 0x124c24b852f0c62 0x1ca200fc5470a36 0x5f439e807b0222 0x124c0c880590a5a) (w 0xbe28f848f0a8e 0x1a4a018c2e30011 0xb9c03240358422 0x1a2a01fc2cb0586)) (q (w 0x27401f40518eda 0xce402b87bc80cb 0x94413d803308da 0xbc30d862501ea) (w 0x151c28d84970a5e 0xc40328651003e 0x1c7c00687ab00c2 0x158c0c281de803f))) (q (q (w 0xff40a54033892e 0x1c7c01f405787e6 0x1bda030c09d001a 0x71c0e2813d00f6) (w 0x1cec3b685a5002e 0x13a434b86f503f2 0xb42348495092e 0x11b2016c0a70322)) (q (w 0x9ec019801d0e06 0x18ec31a87eb057e 0xbc02c84970a5e 0x194430a80590196) (w 0x1eac20b835b00c2 0x1c7c00482ed001a 0x3c200ec031003e 0xbe3d5876f059a)))))) (q (q (q (q (q (w 0x125c274807d0429 0x1eac016802e8067 0x7c018801d0c2a 0x42a00ec71f001a) (w 0x6740bc402d8222 0x9e013803c805f 0x200c03d802d037d 0xc94007402d8322)) (q (w 0xf61fe834a801f 0xfdc1f982ab0549 0x1444205820f002a 0xc0d384e30ae2) (w 0x4fc09783f30e6a 0x16940c8862106aa 0x124c296851f0dde 0x129c02a804f0a8e))) (q (q (w 0x4c09f8296802b 0x142d28621009e 0x18627d87d6809f 0x62403082530259) (w 0x6fc39f83730326 0x184431881010e9e 0x147c2a4848f0c66 0xdc31640618ebe)) (q (w 0xde3a387830c62 0x11e0d48059008d 0x1d432987210bbd 0x1e9a032c06f0106) (w 0x14b403c4047808e 0x1942a38493094e 0x634270406d8c52 0x1dc43b485b680e7)))) (q (q (q (w 0x37406640758dca 0xfdc161865105a6 0x1b9c166826b04e2 0x17fc0c884710f6e) (w 0x151c36b85f10bf6 0x14ac2a9851f0dde 0x1f5203cc3cb0a66 0xf2c02b407380e6)) (q (w 0x11bc1f8845080af 0x125c2c3831b0402 0x13543c6880280fb 0x1be43e1408188d2) (w 0x20e2f885fb0dce 0x182a045c14f0469 0x53c08d408d829e 0x2460a7821a811f))) (q (q (w 0x10b204cc05f0ca1 0x342fa409b8e3a 0x28e40f809d8136 0xdf2052c09b0c79) (w 0xa6c21e40a780c6 0xc9c02440a98162 0x16c123404981aa 0x2ae08081bf031e)) (q (w 0x26c04540b583c2 0x10ac00983888117 0x2ac25740bd8c62 0x68c05e819103ea) (w 0x59c3f9806b0e32 0x1354261849709d2 0x2ae28f86ef08d2 0x4fc09a803b0fb5))))) (q (q (q (q (w 0x6e40de8013000a 0x4e080842b0f92 0x1f240f980f9095d 0x4c318819103ea) (w 0x8fa01dc167047e 0x1592009c1670026 0x2f60be852d000e 0x2a4065c2e90cc5)) (q (w 0x6fc002847e819b 0x12bc2438101031e 0x71400b81e5024a 0x26401d823b038e) (w 0x1e340df40058322 0x171201dc46909aa 0x1944022804b058a 0x33e0c8873d1006))) (q (q (w 0x154243837f009d 0x8c0f1814303e6 0xb9c01d404f899e 0x15608086510077) (w 0x1d4c34580ab0baa 0x125c27484170ef6 0x2ba06ac7ab0322 0x1942fa40d7808a)) (q (w 0x11fa032c1f90b4a 0x6fc0c7805b002e 0x1d42fc40df8b7a 0x6429f40758012) (w 0x125c2c384e90616 0x68c0e380b48033 0x130c0ef80230856 0x7a05ac46909aa)))) (q (q (q (w 0x18bc31385f10e8e 0xc2c021401f8136 0x17cc320819b0c9e 0x1272021c09b0c86) (w 0x14c02d80890006 0x125427a8539002e 0x1394318400388d2 0xb540bf40e38786)) (q (w 0x17e2072c6030bf2 0x7cc13a40e782fe 0xd9c01187c903ea 0x11040c8846909aa) (w 0x12a40fa801681d3 0x85c08484b70906 0x16c02983790802 0x1ad428284db09aa))) (q (q (w 0x26c2aa846909ea 0x2a430240eb8322 0x1bec16682b708fa 0x2642aa84f501d6) (w 0x26c2f981b108f2 0x2a62f881910c02 0x2bc03781570c41 0x13d426a80450f92)) (q (w 0x2be220819108d2 0x135424a83ed09cd 0x1da075c1f909e6 0x7cc0cc407780b6) (w 0x103c1b3866702c2 0x1ad2077c1cb0e32 0x19f4333872704be 0x72c328871901de)))))))) (q (q (q (q (q (q (q (w 0x18bc00e85f081df 0x26c05c809b0c4e 0x3ce40f80b881e3 0x1fcc03581c50191) (w 0x26c07940c98e32 0x1944166808081e7 0x17c42f780e501ce 0x25c0d8809b001a)) (q (w 0x14b2040c069101e 0x1ae404d85f30036 0x396034809708d2 0x1a42fc80790bf9) (w 0x191c00d801480f3 0x25c04d86450c86 0x15a00ac44900d2 0x7409d80210ce6))) (q (q (w 0x1bbc04d8079002a 0x3c40c880970a3e 0x1eda00dc069101e 0x191c1ce8027018e) (w 0x190c32786490be6 0x125c2b1852f0c8a 0x740da4021901e 0x7603480970136)) (q (w 0x181423882cd0065 0x742fc85ff0ee2 0x26c078801b0042 0x2040348097101e) (w 0x1e400480148037 0x1a440780f10136 0x2403a80428013 0x203c04b809b0036)))) (q (q (q (w 0x1fc12b400980d2 0x1cf408884a3010e 0x11a426a805902fa 0xa00dc1910132) (w 0x17fc0fc81db047a 0x2cc202801b0be6 0x2004295855307fe 0xd541fb82a107e6)) (q (w 0x2640c8851f0dde 0x3040078056803b 0x19c40085d3003a 0x165c1aa81910126) (w 0x16ac04a80f30056 0x1bbc04d80090132 0x1a404b880f0a3e 0x1b42fa4009903e))) (q (q (w 0x203c007c069012e 0x8640f800900d2 0x125c27481d70495 0x1a404b8469092a) (w 0x64431f40278322 0xce034809b0c4e 0x94422181b70e7d 0x18c4319862d006e)) (q (w 0x17da01bc069012e 0x26404d800d103e 0x1a404b851f0dde 0x207c06640438322) (w 0x20fc01b804300af 0x203c28f86ef0136 0x2640048069012e 0x41437b40098042))))) (q (q (q (q (w 0x166c1af82a10226 0x2cc13583f7080a 0x191c38b87650fba 0x15240d886450c9e) (w 0x1bbc0c8852b0aa6 0x7433040378a3e 0x212200ec0b70176 0x1c44132810506e2)) (q (w 0x1cac2cd835f0b4a 0x1814199826b03f2 0x161c1aa83f7003a 0x14ac2a98549092e) (w 0x147c37781910132 0xdc32c86570cb6 0x207c407805f0132 0x25c01080090c52))) (q (q (w 0x1cca004c09b00d2 0x37409684ad0326 0xcdc0e28159027e 0x1724080836f06e6) (w 0x1d3c31986270c6a 0x6c404d86311036 0x11a4261849709d2 0x203c28f86ef0a92)) (q (w 0x760048069012e 0x184c41583cf0fa9 0x191432486470e2e 0x2ac02a40218362) (w 0x64434686850b9e 0x154c004801d0042 0x130c28f85490a56 0x1a404b880f08d2)))) (q (q (q (w 0x1d4c34884170136 0x125c274868d0fb2 0x154c004801d0042 0x130c28f85490a56) (w 0x1a404b880f08d2 0x8e43e440438136 0x6442b781011056 0x21441786f080ab)) (q (w 0xf5c07680ff0736 0x59c38c806b02b2 0x15434380710d3a 0x15bc0f881f303ea) (w 0x84021812b0eee 0x6c404d801d0322 0x130c24b856309d2 0x147c2a4846909aa))) (q (q (w 0x25c407852b0aa6 0x76224800900d2 0x130c04d80210c4d 0x154c28f854908d2) (w 0x1a404b880f0a56 0x6842ce40218012 0x56415c812d07ee 0x13841b9805b00a6)) (q (w 0x18cc31a80610202 0x6c4318881b0e9e 0x1bbc2a484690986 0x1a404b880f0a3e) (w 0x4a021c0210012 0x1a3434280050396 0x1354261849709d2 0x147c3778469092a)))))) (q (q (q (q (q (w 0x240348097101e 0x26402184490042 0x35c34c4005803a 0x1ddc02a87cf00de) (w 0x26402180050256 0x135426181b1003a 0x1a404b880f08d2 0x1caa002c0210012)) (q (w 0x18d431d84e10502 0x1524318881b0c66 0x203c29585530a3e 0x140048069012e) (w 0x1a3406a87ba8027 0x125c27481b10136 0x240348097101e 0x7600980050042))) (q (q (w 0x644095805500a1 0x40406f80988087 0x1a1400e80eb03f2 0x4c0c880430d26) (w 0x12540048021000a 0x203c23484c309aa 0xb2002c069012e 0x164296807f000e)) (q (w 0x207c2f7400982fa 0x3a40d8809b0002 0x6c401f401386b6 0x1405286290026) (w 0x194400485f48027 0x11a426a86b90026 0x18a41ad8069012e 0x1a4299881f000a)))) (q (q (q (w 0x405486028013 0x26c3c740018cb6 0x33400040138012 0x141ad809b0026) (w 0xf7a009c81f0012 0x1b1400680c3019a 0x24009881f0136 0xdaa009c069014a)) (q (w 0x26c2f9817d01ee 0x25c23484d50132 0x9cc04f401d80d2 0x7e403486590cb6) (w 0x26c00480c10c52 0xbb411140218026 0x76c11e873d0006 0x135404c83af080a))) (q (q (w 0x7e4015809308d2 0x105c06281910182 0x26c32c801d0042 0x4c0028069012e) (w 0x200ec0090c52 0x24002835b0136 0x32c1a74001803a 0x19840fc8711060a)) (q (w 0x29400086590cb6 0x4c04d8629003a 0x125c2c380090162 0x14cc40f8069012e) (w 0x6c4045800180d2 0x1a340b386fe8013 0x1f6406d84a48027 0x13a41ad81670d7e))))) (q (q (q (q (w 0x1e140fa84970ac6 0x18c077401d8362 0x7dc00e85e90d2a 0x2341ad81b10f0a) (w 0x13a4064868c803b 0x147c3778191092e 0xf422d4021811a 0x441cd847f0082)) (q (w 0x56424383d701fe 0x13a40b3806b0d7e 0x11a426184970ac6 0x7cc0f887770256) (w 0x1f640c8856f03ea 0x6c4009802d8cb6 0x4e046849709d2 0x4c20b802d0041))) (q (q (w 0xd6c04d8449014a 0x25c000808d000a 0x1a4a009c62900d2 0x36a010c68d042a) (w 0xd6c1f5801d082e 0x1a5c0048563000a 0x1d842b781f5092e 0x26c0c8812b0eda)) (q (w 0x18a400980a50042 0x40348097011a 0xc8c17480ac800b 0x19dc00282070baa) (w 0x56407680ff010a 0x1a5c03586bf0ea6 0x34c3b681f303ea 0x8409587770ade)))) (q (q (q (w 0x18a40c88013014a 0x13a40d8809b0012 0x11a424a84c3092e 0x1a404b8001011a) (w 0x14c07c86f6800b 0x1f3c0ac81f303ea 0x4ac3bb856f0022 0x64403b84c30cb2)) (q (w 0x1a404b846909aa 0x35c2ff40098132 0x1ddc3e7806f0142 0x18a4004868d106e) (w 0x25c000808d014a 0x63d6800500d2 0x172002c09b00ad 0x121c05f849905aa))) (q (q (w 0x9c20781f502be 0x1b2c005809b001a 0x64427a846909aa 0x2603480970002) (w 0xa9a005c3270ead 0x46318820d0202 0x18c32882d501c1 0x6c400887c90e1e)) (q (w 0x72c1b3809d0892 0x58c0b0846909aa 0x24c05280a3081e 0x18bc05380be8023) (w 0x19443e681368027 0x3b431080850596 0x1f2402280ff02a2 0xd6c00981f31006))))))) (q (q (q (q (q (q (w 0x1b5c04e83c50022 0x125c2bd809b0dd2 0x5840af846909aa 0xd9c051840f02c6) (w 0x4605281cb0002 0x22009c15b0bb5 0x7cc40187770072 0xb8416c82dd0026)) (q (w 0x4402680bf0cb2 0x1b5c0e5836700d2 0x125c274809b0dd2 0x57c000846909aa) (w 0x28c207816302c2 0x1eb2004c7ad014a 0x197c0048069012e 0x38a004c0a30786))) (q (q (w 0x26405780119036 0x6b2009c0690122 0x72c314801d815e 0x24404e80a50362) (w 0x197c05180690012 0x161402485de8013 0x13a40e5809d0c52 0x1a4004802f092e)) (q (w 0x28c1e180a50362 0x7405140098cbe 0x27400486290362 0xf0c32f80a50396) (w 0x58421540098146 0x104044401d824e 0x18a400a84108043 0xa4027867a802b)))) (q (q (q (w 0x13543e480e901fa 0x9e295855308d2 0xb62fa809b0061 0x52017c1390365) (w 0x940174015805a 0x1524234849506aa 0x1bbc0c8852b0aa6 0x52012c1c70a3e)) (q (w 0x1e640d881ad103e 0x1ca00ac0090002 0x191438b812b0202 0x14ac2a985490c8e) (w 0x5543e4402d8a3e 0x54016846909aa 0x112400487ab0c52 0x5a017c09b00d2))) (q (q (w 0x63c05a847f0472 0x16f401d865100b6 0x40402a81bf0b9e 0x11a424a84d50986) (w 0x19b2018c1c90322 0x76400380850602 0x7d411c869d01da 0x4ac36d856f00de)) (q (w 0x7140e380310d0a 0x26c0c8802d005e 0x1eac314844900d2 0x6c40d680150012) (w 0x2400083c50f3a 0x41e2879d077a 0x11c2fa40078012 0x114003881f01ca))))) (q (q (q (q (w 0x1eac23484d51006 0x196200ac6290012 0x1a400a80e90052 0x105c2248001078a) (w 0x243d5852b0aa6 0x2c34e40158c52 0x1abc08083670b66 0x26c3e48015005a)) (q (w 0x1c224800100d2 0x11a426a849709d2 0x2e31480090f56 0x4a4266814703c9) (w 0x102c08c8573095a 0x47c3228717034a 0x152423484950c8e 0x3a00ac51f0dde))) (q (q (w 0x195a003c007103e 0x2c00a80070062 0x1a404d86290322 0x243d584170892) (w 0x241e9806910a2 0x2400083c50f3a 0x4c00e81b2800f 0x3cc05c881b0c62)) (q (w 0x41e2809b0c4e 0x1a432c84170892 0x1bbc2a484690986 0x1c00487ab0a3e) (w 0x17d4009881e8017 0x152423484d50e7a 0x26400487ab0a3e 0x3e0058191000e)))) (q (q (q (w 0x15bc40f80250129 0x64400780150476 0x41e2809b0016 0x243d584170892) (w 0x2e00380690cb2 0x196400583b90f65 0x2bc40f400b80d2 0x2404d80cd0c52)) (q (w 0x2a007c0070016 0x55c0048007000a 0x79403780d7037e 0x644007823b0b4a) (w 0x125437780330c52 0x1eac234851f09aa 0x2404d80cd00be 0x148c003800b107e))) (q (q (w 0x1e7400483d300d2 0x1600083c50012 0x1e3268857023d 0x26c006881f0105) (w 0x140bc851f0dde 0x18c105400980d2 0x18e4068862f06fa 0x2e00281b10136)) (q (w 0x2c0c88043000d 0x343dd80830012 0x125c27481b10136 0x1bbc23484d50986) (w 0x1a400281790a3e 0x207c00f80008013 0x129c03d82a48017 0x3b402586ed0a26)))))) (q (q (q (q (q (w 0x33c08c8087017a 0x100c20280b307ee 0x191438b864f0be6 0x135435c8647023e) (w 0x14ac2a9854908d2 0x147c3778191082e 0x1cec0138604801b 0x1a2a007c49709d2)) (q (w 0x841fb4013804a 0x17ec373801900fa 0x52424f82910bf2 0x5c09e80ed090e) (w 0x7e4347876d0b4a 0x70c0e281c70026 0xf140068035001e 0x105c23484950d72))) (q (q (w 0x207c28f86ef0322 0x5e4000809b0016 0x2e0048069000a 0x90401182050759) (w 0x147c2a4849709d2 0x7140e3880a801b 0x18ec080801d001a 0x18cc313881b0c62)) (q (w 0x130c00083c50136 0x5e428f854908d2 0x1f52006c069000a 0x1c5c016856f0896) (w 0x14ac2a98647023e 0xc4075400f8322 0x10c34980138d0a 0x105c005800d001e)))) (q (q (q (w 0x11a426184d50012 0x1a400281790136 0x440794009877a 0x147c2a480090132) (w 0x2e034800502f2 0x16941c1849f0111 0x7e400d80030b36 0x1014150826b04a2)) (q (w 0xfcc1fb803707fe 0x110c04980670166 0x254015859706aa 0x17c04d881f0182) (w 0x1bbc00486590132 0x5e429585530a3e 0x2c0c88069000a 0xc021800e8007))) (q (q (w 0x11a426184d50016 0x196400281790136 0x207c2cf400380d2 0xc04880d90772) (w 0x1a404d80090cb2 0xbac01b86508007 0x26c3138191000e 0x1a400281790006)) (q (w 0xc0328660800f 0x207c3148007000a 0x1a4c00987ba8007 0x26c314800f0086) (w 0x130c24b84e90362 0x140bc846909aa 0x42003c00300d2 0x140bc851f0a92))))) (q (q (q (w 0x1c04c800300d2 0x5c0c7847e8013 0x3ac0fc81010b7a 0x1dc02186930d0a) (w 0x2640048191001e 0x135424a8003000e 0x5e404d84690986 0x1a44288069000a)) (q (w 0x23a001c1b1035a 0x1e7400180a30362 0x18540008003078a 0x8c440e88310003) (w 0xe41d80018002 0xa000c22d0001 0x1103a 0x0))) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h95 h97
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u101 := (R u98 (R u97 (R u65 Z1692 65) 97) 98)
  have u105 := (R u98 (R u97 (R u65 Z1694 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u103 := (R (R (R (R (R Z2010 u71 71) u99 99) u101 101) u111 111) u119 119)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have good : Claims4 f s2575404 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1510,Z2969,Z3978⟩,⟨Z633,(R u39 (R u7 Z1971 7) 39),Z3318,Z4139⟩,⟨Z935,(R (R (R Z2326 u101 101) u111 111) u125 125),Z3642,Z935⟩,⟨Z1226,Z2678,Z3863,Z1226⟩⟩,⟨⟨(R u39 (R u7 Z309 7) 39),(R u127 (R u95 Z1583 95) 127),(R Z3093 u59 59),Z4047⟩,⟨(R u7 Z726 7),Z2080,Z3460,(R u7 Z726 7)⟩,⟨Z1021,Z2358,Z3737,Z1021⟩,⟨(R u18 Z1297 18),Z2767,Z3895,(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z424 1),(R Z1629 u31 31),(R u63 Z3137 63),Z4069⟩,⟨Z786,(R Z2196 u59 59),Z3540,Z786⟩,⟨(R u18 Z1083 18),Z2456,Z3771,(R u18 Z1083 18)⟩,⟨(R u95 Z1379 95),(R u63 Z2824 63),Z3923,(R u95 Z1379 95)⟩⟩,⟨⟨Z548,(R u34 Z1813 34),(R Z3229 u128 128),(R u97 Z4102 97)⟩,⟨Z817,Z2242,Z3596,Z817⟩,⟨Z1184,(R Z2616 u59 59),Z3823,Z1184⟩,⟨Z1452,(R (R Z2906 u119 119) u128 128),Z3951,Z1452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1515,(R Z2990 u50 50),Z4028⟩,⟨Z640,(R u39 Z2013 39),Z3325,Z4156⟩,⟨(R Z940 u17 17),Z2331,Z3682,(R Z940 u17 17)⟩,⟨Z1239,(R (R Z2699 u100 100) u114 114),Z3874,Z1239⟩⟩,⟨⟨(R u39 (R u7 Z316 7) 39),(R u127 (R u95 Z1592 95) 127),Z3112,(R u97 Z4052 97)⟩,⟨Z751,(R u34 Z2122 34),Z3488,Z751⟩,⟨Z1032,(R (R Z2376 u102 102) u106 106),Z3745,Z1032⟩,⟨(R u82 Z1319 82),(R Z2779 u50 50),Z3902,(R u82 Z1319 82)⟩⟩,⟨⟨Z517,(R Z1658 u128 128),Z3177,Z4075⟩,⟨Z791,(R (R (R Z2221 u99 99) u111 111) u123 123),Z3561,Z791⟩,⟨(R u82 Z1109 82),Z2472,Z3787,(R u82 Z1109 82)⟩,⟨Z1400,Z2865,Z3930,Z1400⟩⟩,⟨⟨Z595,(R u39 Z1867 39),(R u63 (R (R Z3247 u31 31) u59 59) 63),Z4123⟩,⟨Z824,Z2268,Z3614,Z824⟩,⟨Z1197,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3831,Z1197⟩,⟨(R Z1471 u31 31),(R Z2911 u128 128),Z3957,(R Z1471 u31 31)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z1529,(R (R Z3015 u106 106) u114 114),Z4034⟩,⟨(R (R Z670 u69 69) u73 73),Z2028,Z3335,Z4160⟩,⟨(R u18 Z972 18),Z2337,Z3703,(R u18 Z972 18)⟩,⟨Z1248,Z2722,Z3879,Z1248⟩⟩,⟨⟨(R u39 (R u7 Z320 7) 39),(R u127 (R u95 Z1598 95) 127),(R Z3121 u123 123),Z4059⟩,⟨Z777,(R u34 Z2134 34),Z3495,Z777⟩,⟨(R Z1044 u17 17),(R u63 Z2394 63),Z3759,(R Z1044 u17 17)⟩,⟨Z1341,(R u63 Z2808 63),Z3909,Z1341⟩⟩,⟨⟨Z525,(R u39 Z1763 39),Z3200,(R u97 Z4082 97)⟩,⟨Z796,Z2226,Z3577,Z796⟩,⟨Z1130,(R (R Z2485 u111 111) u128 128),Z3800,Z1130⟩,⟨Z1412,Z2875,Z3936,Z1412⟩⟩,⟨⟨Z619,(R u34 Z1910 34),(R u63 Z3268 63),Z4129⟩,⟨(R u82 Z907 82),Z2285,Z3618,(R u82 Z907 82)⟩,⟨Z1212,Z2653,Z3842,Z1212⟩,⟨Z1500,(R Z2933 u59 59),Z3965,Z1500⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z1540,Z3085,Z4041⟩,⟨Z720,Z2070,Z3422,Z4166⟩,⟨(R u18 Z985 18),Z2344,Z3721,(R u18 Z985 18)⟩,⟨(R Z1259 u17 17),(R (R (R (R Z2752 u101 101) u113 113) u119 119) u125 125),Z3883,(R Z1259 u17 17)⟩⟩,⟨⟨(R u1 Z417 1),Z1617,(R u63 Z3127 63),Z4063⟩,⟨Z781,Z2185,Z3505,Z781⟩,⟨(R (R Z1070 u69 69) u81 81),(R u63 Z2401 63),Z3763,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z2817 63),Z3916,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z531,(R u34 Z1801 34),(R (R Z3224 u125 125) u128 128),(R u97 Z4094 97)⟩,⟨Z812,Z2235,Z3589,Z812⟩,⟨(R Z1151 u31 31),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3810,(R Z1151 u31 31)⟩,⟨Z1433,Z2883,Z3944,Z1433⟩⟩,⟨⟨Z628,(R u34 Z1922 34),(R u63 Z3272 63),Z4135⟩,⟨Z922,Z2302,Z3635,Z922⟩,⟨Z1222,Z2665,Z3854,Z1222⟩,⟨Z1504,(R (R (R (R Z2959 u105 105) u113 113) u123 123) u125 125),Z3972,Z1504⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1512,Z2971,Z3979⟩,⟨Z634,(R u39 (R u7 Z1974 7) 39),Z3319,Z4140⟩,⟨Z936,(R (R (R (R Z2328 u101 101) u105 105) u111 111) u125 125),Z3644,Z936⟩,⟨Z1228,Z2691,Z3866,Z1228⟩⟩,⟨⟨(R u39 (R u7 Z310 7) 39),(R u127 (R u95 Z1586 95) 127),(R Z3094 u59 59),Z4048⟩,⟨(R u7 Z729 7),Z2083,Z3463,(R u7 Z729 7)⟩,⟨Z1023,Z2359,Z3738,Z1023⟩,⟨(R u18 Z1299 18),Z2768,Z3896,(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1630 u31 31),(R u63 Z3138 63),Z4070⟩,⟨Z787,(R (R (R (R Z2217 u99 99) u105 105) u111 111) u123 123),Z3543,Z787⟩,⟨(R u18 Z1087 18),Z2458,Z3773,(R u18 Z1087 18)⟩,⟨Z1394,(R u63 (R u39 Z2826 39) 63),Z3924,Z1394⟩⟩,⟨⟨Z557,(R u39 Z1854 39),(R u63 Z3232 63),Z4114⟩,⟨Z818,Z2255,Z3598,Z818⟩,⟨Z1187,(R Z2619 u59 59),Z3826,Z1187⟩,⟨Z1453,(R (R Z2907 u119 119) u128 128),Z3952,Z1453⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1516,(R Z2991 u50 50),Z4029⟩,⟨Z643,(R u39 Z2014 39),Z3327,Z4157⟩,⟨(R (R Z964 u67 67) u81 81),Z2332,Z3683,(R (R Z964 u67 67) u81 81)⟩,⟨Z1242,Z2700,Z3875,Z1242⟩⟩,⟨⟨(R u7 Z317 7),(R u127 (R u95 Z1594 95) 127),(R (R Z3118 u123 123) u128 128),Z4054⟩,⟨(R u95 Z753 95),(R u34 Z2125 34),Z3489,(R u95 Z753 95)⟩,⟨Z1038,(R u63 Z2385 63),Z3749,Z1038⟩,⟨(R u82 Z1323 82),Z2781,Z3903,(R u82 Z1323 82)⟩⟩,⟨⟨Z518,(R u34 Z1719 34),Z3195,Z4076⟩,⟨Z792,(R (R (R (R Z2222 u99 99) u105 105) u111 111) u123 123),Z3572,Z792⟩,⟨(R u82 Z1120 82),Z2476,Z3789,(R u82 Z1120 82)⟩,⟨Z1401,Z2866,Z3931,Z1401⟩⟩,⟨⟨Z601,(R u39 Z1868 39),(R u63 Z3265 63),Z4124⟩,⟨(R u18 Z890 18),(R (R Z2275 u100 100) u106 106),Z3615,(R u18 Z890 18)⟩,⟨Z1200,(R (R (R (R Z2646 u99 99) u113 113) u119 119) u123 123),Z3833,Z1200⟩,⟨(R Z1473 u31 31),Z2912,Z3959,(R Z1473 u31 31)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z1535,(R (R Z3016 u106 106) u114 114),Z4035⟩,⟨Z671,Z2057,Z3337,Z4161⟩,⟨(R u18 Z974 18),Z2341,Z3704,(R u18 Z974 18)⟩,⟨Z1251,Z2724,Z3880,Z1251⟩⟩,⟨⟨Z353,(R u127 (R u95 Z1599 95) 127),(R (R Z3122 u123 123) u128 128),Z4060⟩,⟨Z778,Z2170,Z3496,Z778⟩,⟨(R Z1046 u17 17),(R u63 (R u39 Z2396 39) 63),Z3760,(R Z1046 u17 17)⟩,⟨Z1343,(R u63 Z2811 63),Z3912,Z1343⟩⟩,⟨⟨Z528,Z1766,Z3201,(R u97 Z4084 97)⟩,⟨Z797,Z2228,Z3578,Z797⟩,⟨(R u7 Z1132 7),(R (R Z2486 u111 111) u128 128),Z3803,(R u7 Z1132 7)⟩,⟨Z1413,Z2878,Z3938,Z1413⟩⟩,⟨⟨Z620,(R u34 Z1911 34),(R u63 Z3269 63),Z4130⟩,⟨(R u82 Z910 82),Z2297,Z3619,(R u82 Z910 82)⟩,⟨Z1215,Z2654,Z3847,Z1215⟩,⟨Z1501,(R Z2934 u59 59),Z3966,Z1501⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z1541,Z3087,Z4044⟩,⟨Z721,Z2074,Z3445,Z4167⟩,⟨(R u82 Z1000 82),Z2345,Z3722,(R u82 Z1000 82)⟩,⟨Z1274,Z2753,Z3884,Z1274⟩⟩,⟨⟨(R u1 Z420 1),Z1618,(R u63 Z3128 63),Z4064⟩,⟨Z783,(R Z2191 u59 59),Z3517,Z783⟩,⟨(R (R Z1075 u69 69) u81 81),(R u63 (R u39 Z2402 39) 63),Z3764,(R (R Z1075 u69 69) u81 81)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u39 Z2820 39) 63),Z3917,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z532,(R u34 Z1802 34),(R (R Z3225 u125 125) u128 128),(R u97 Z4096 97)⟩,⟨Z814,Z2236,Z3591,Z814⟩,⟨(R u95 Z1166 95),Z2594,Z3813,(R u95 Z1166 95)⟩,⟨Z1437,Z2884,Z3945,Z1437⟩⟩,⟨⟨Z630,(R u39 (R u7 Z1962 7) 39),(R u63 Z3273 63),Z4136⟩,⟨Z924,(R (R (R (R Z2323 u101 101) u105 105) u111 111) u125 125),Z3637,Z924⟩,⟨Z1223,(R Z2670 u50 50),Z3858,Z1223⟩,⟨Z1506,(R (R (R (R Z2964 u105 105) u113 113) u123 123) u125 125),Z3975,Z1506⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1513,Z2972,Z3980⟩,⟨Z637,(R u39 Z1979 39),Z3321,Z4153⟩,⟨Z937,Z2329,Z3661,Z937⟩,⟨Z1235,(R (R Z2696 u100 100) u114 114),Z3868,Z1235⟩⟩,⟨⟨(R u7 Z314 7),(R u127 (R u95 Z1588 95) 127),(R Z3096 u59 59),Z4049⟩,⟨(R u7 Z735 7),(R Z2086 u33 33),Z3465,(R u7 Z735 7)⟩,⟨Z1025,Z2365,Z3739,Z1025⟩,⟨(R u18 Z1303 18),(R Z2776 u50 50),Z3897,(R u18 Z1303 18)⟩⟩,⟨⟨Z512,(R Z1631 u31 31),(R u63 Z3139 63),Z4073⟩,⟨Z789,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3546,Z789⟩,⟨(R u18 Z1089 18),Z2459,Z3774,(R u18 Z1089 18)⟩,⟨Z1395,Z2859,Z3925,Z1395⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u39 Z1855 39),(R u63 Z3234 63),Z4115⟩,⟨Z820,Z2256,Z3602,Z820⟩,⟨Z1190,(R Z2620 u59 59),Z3829,Z1190⟩,⟨(R Z1469 u31 31),(R (R Z2909 u119 119) u128 128),Z3955,(R Z1469 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1525,Z2992,Z4030⟩,⟨Z648,(R u39 Z2016 39),Z3328,Z4158⟩,⟨(R (R Z969 u67 67) u81 81),Z2333,Z3684,(R (R Z969 u67 67) u81 81)⟩,⟨Z1245,Z2719,Z3876,Z1245⟩⟩,⟨⟨(R u39 (R u7 Z318 7) 39),(R u127 (R u95 Z1595 95) 127),(R (R Z3119 u123 123) u128 128),Z4055⟩,⟨(R u95 Z756 95),(R u34 Z2128 34),Z3491,(R u95 Z756 95)⟩,⟨Z1039,(R u63 (R u39 Z2390 39) 63),Z3756,Z1039⟩,⟨(R u82 Z1329 82),Z2794,(R u97 Z3905 97),(R u82 Z1329 82)⟩⟩,⟨⟨Z519,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3198,Z4077⟩,⟨Z793,Z2223,Z3574,Z793⟩,⟨Z1126,(R (R Z2482 u111 111) u128 128),Z3794,Z1126⟩,⟨Z1404,Z2869,Z3934,Z1404⟩⟩,⟨⟨Z609,(R Z1877 u33 33),(R u63 Z3266 63),Z4127⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2276,Z3616,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1202,Z2647,Z3835,Z1202⟩,⟨Z1478,Z2921,Z3960,Z1478⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z1538,(R (R Z3017 u106 106) u114 114),(R u97 Z4037 97)⟩,⟨Z707,Z2065,Z3339,Z4163⟩,⟨(R u18 Z981 18),Z2342,Z3706,(R u18 Z981 18)⟩,⟨Z1254,Z2726,Z3881,Z1254⟩⟩,⟨⟨Z394,(R u95 Z1600 95),(R u63 Z3125 63),Z4061⟩,⟨Z779,Z2172,Z3498,Z779⟩,⟨(R Z1048 u17 17),(R u63 Z2398 63),Z3761,(R Z1048 u17 17)⟩,⟨Z1344,(R u63 (R u39 Z2814 39) 63),Z3913,Z1344⟩⟩,⟨⟨Z529,(R Z1770 u33 33),Z3220,(R u97 Z4086 97)⟩,⟨Z807,Z2229,Z3579,Z807⟩,⟨(R u7 Z1135 7),Z2499,Z3805,(R u7 Z1135 7)⟩,⟨Z1420,Z2880,Z3939,Z1420⟩⟩,⟨⟨Z621,(R u34 Z1916 34),(R u63 Z3270 63),Z4131⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2299,Z3620,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1216,Z2655,Z3848,Z1216⟩,⟨Z1502,(R Z2935 u59 59),(R u97 Z3968 97),Z1502⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z1542,Z3091,Z4045⟩,⟨Z724,Z2076,Z3446,Z724⟩,⟨(R u82 Z1009 82),Z2351,Z3733,(R u82 Z1009 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2755,Z3885,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u1 Z421 1),Z1623,(R u63 Z3135 63),(R u97 Z4066 97)⟩,⟨Z784,(R Z2193 u59 59),Z3521,Z784⟩,⟨(R u18 Z1077 18),Z2435,Z3765,(R u18 Z1077 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 Z2821 63),Z3918,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z534,(R u34 Z1810 34),(R (R Z3226 u125 125) u128 128),(R u97 Z4098 97)⟩,⟨Z815,Z2240,Z3593,Z815⟩,⟨(R (R Z1178 u71 71) u119 119),Z2598,Z3816,(R (R Z1178 u71 71) u119 119)⟩,⟨Z1438,Z2897,Z3946,Z1438⟩⟩,⟨⟨Z631,(R u39 (R u7 Z1965 7) 39),(R u63 Z3274 63),Z4137⟩,⟨Z926,(R (R (R Z2324 u101 101) u105 105) u111 111),Z3639,Z926⟩,⟨Z1224,(R Z2671 u50 50),Z3860,Z1224⟩,⟨Z1507,Z2965,Z3976,Z1507⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1514,(R Z2989 u50 50),(R u97 Z4021 97)⟩,⟨Z638,Z2011,Z3323,Z4154⟩,⟨(R Z938 u17 17),Z2330,Z3680,(R Z938 u17 17)⟩,⟨Z1236,(R (R Z2697 u100 100) u114 114),Z3873,Z1236⟩⟩,⟨⟨(R u39 (R u7 Z315 7) 39),(R u127 (R u95 Z1589 95) 127),Z3111,Z4050⟩,⟨(R Z747 u31 31),(R Z2089 u33 33),Z3467,(R Z747 u31 31)⟩,⟨Z1027,Z2371,Z3741,Z1027⟩,⟨(R u18 Z1306 18),(R Z2778 u50 50),Z3901,(R u18 Z1306 18)⟩⟩,⟨⟨Z513,(R u95 Z1637 95),(R u63 Z3140 63),Z4074⟩,⟨Z790,(R (R (R Z2220 u99 99) u105 105) u123 123),Z3559,Z790⟩,⟨(R u18 Z1094 18),Z2460,Z3786,(R u18 Z1094 18)⟩,⟨Z1399,Z2860,(R u97 Z3927 97),Z1399⟩⟩,⟨⟨Z565,(R u39 Z1866 39),(R u63 Z3238 63),Z4120⟩,⟨Z821,Z2259,Z3613,Z821⟩,⟨Z1191,(R (R (R (R Z2641 u99 99) u113 113) u119 119) u123 123),Z3830,Z1191⟩,⟨(R Z1470 u31 31),(R (R Z2910 u119 119) u128 128),Z3956,(R Z1470 u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1526,Z3004,Z4032⟩,⟨(R (R Z665 u69 69) u73 73),(R u39 Z2019 39),Z3333,Z4159⟩,⟨(R u18 Z971 18),Z2335,Z3686,(R u18 Z971 18)⟩,⟨Z1247,Z2721,Z3878,Z1247⟩⟩,⟨⟨(R u39 (R u7 Z319 7) 39),(R u127 (R u95 Z1597 95) 127),(R (R Z3120 u123 123) u128 128),Z4056⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z2131 34),Z3493,(R (R Z772 u71 71) u111 111)⟩,⟨Z1043,(R u63 Z2392 63),Z3758,Z1043⟩,⟨(R u82 Z1332 82),(R (R Z2802 u102 102) u114 114),Z3908,(R u82 Z1332 82)⟩⟩,⟨⟨Z524,Z1754,Z3199,Z4078⟩,⟨Z794,Z2224,Z3575,Z794⟩,⟨Z1129,(R (R Z2484 u111 111) u128 128),Z3799,Z1129⟩,⟨Z1407,Z2872,Z3935,Z1407⟩⟩,⟨⟨Z618,(R u34 Z1906 34),(R u63 Z3267 63),Z4128⟩,⟨(R u82 Z906 82),Z2281,Z3617,(R u82 Z906 82)⟩,⟨Z1205,Z2652,Z3837,Z1205⟩,⟨Z1490,Z2922,Z3964,Z1490⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1539,Z3071,Z4040⟩,⟨Z712,Z2067,Z3341,Z4164⟩,⟨(R u18 Z983 18),Z2343,Z3719,(R u18 Z983 18)⟩,⟨(R Z1256 u17 17),(R (R (R (R Z2747 u101 101) u113 113) u119 119) u125 125),Z3882,(R Z1256 u17 17)⟩⟩,⟨⟨Z397,Z1606,(R u63 Z3126 63),Z4062⟩,⟨Z780,Z2174,Z3500,Z780⟩,⟨Z1064,(R u63 (R u39 Z2399 39) 63),Z3762,Z1064⟩,⟨Z1355,(R u63 Z2815 63),Z3914,Z1355⟩⟩,⟨⟨Z530,(R u34 Z1800 34),Z3221,(R u97 Z4092 97)⟩,⟨Z810,Z2231,Z3582,Z810⟩,⟨(R u7 Z1141 7),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806,(R u7 Z1141 7)⟩,⟨Z1432,Z2881,Z3940,Z1432⟩⟩,⟨⟨Z622,(R u34 Z1917 34),(R u63 Z3271 63),Z4132⟩,⟨Z917,Z2300,Z3632,Z917⟩,⟨Z1218,Z2656,Z3849,Z1218⟩,⟨Z1503,(R Z2938 u59 59),Z3971,Z1503⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z1546,(R Z3092 u59 59),Z4046⟩,⟨Z725,Z2077,Z3447,Z725⟩,⟨(R u82 Z1011 82),Z2354,Z3735,(R u82 Z1011 82)⟩,⟨(R u18 Z1293 18),Z2762,Z3886,(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z423 1),(R Z1628 u31 31),(R u63 Z3136 63),Z4068⟩,⟨Z785,(R Z2195 u59 59),Z3524,Z785⟩,⟨(R u18 Z1081 18),Z2446,Z3769,(R u18 Z1081 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 (R u39 Z2823 39) 63),Z3919,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z545,(R u34 Z1811 34),(R (R Z3227 u125 125) u128 128),(R u97 Z4100 97)⟩,⟨Z816,Z2241,Z3595,Z816⟩,⟨Z1182,(R Z2615 u59 59),Z3817,Z1182⟩,⟨Z1447,Z2898,(R u97 Z3948 97),Z1447⟩⟩,⟨⟨Z632,(R u39 (R u7 Z1968 7) 39),Z3317,Z4138⟩,⟨Z934,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3641,Z934⟩,⟨Z1225,(R Z2673 u50 50),Z3861,Z1225⟩,⟨Z1509,Z2966,Z3977,Z1509⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
